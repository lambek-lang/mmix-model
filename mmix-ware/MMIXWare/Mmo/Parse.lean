import MMIXWare.Mmo.Format

namespace MMIXWare
open MMIX

namespace MmoParser

def words (b : Array UInt8) (a : Array UInt32) (i : Nat) : Nat → Array UInt32
  | 0 => a
  | n+1 =>
    let byte := fun j => (b.getD (i+j) 0).toUInt32
    let t := ((byte 0 * 256 + byte 1) * 256 + byte 2) * 256 + byte 3
    words b (a.push t) (i+4) n

def octa (w : Array UInt32) (i : Nat) : UInt64 :=
  (w.getD i 0).toUInt64 * 2^32 + (w.getD (i+1) 0).toUInt64

def postamble (w : Array UInt32) (i g : Nat) (rs : List MmoRecord) :
    Except MmoError MmoObject := do
  if g < 32 ∨ g > 255 then throw .badPostamble
  let j := i + 2*(256-g)
  if j+2 > w.size then throw .truncated
  let last := w.getD (w.size-1) 0
  if w.getD j 0 ≠ 0x980b0000 ∨ last.toNat / 65536 ≠ 0x980c ∨
      j+2+last.toUInt16.toNat ≠ w.size then throw .badSymbols
  let vs := (List.range (256-g)).map fun k => octa w (i+2*k)
  let rs := MmoRecord.lop_post g.toUInt8 vs.toArray :: rs
  let rs := MmoRecord.lop_stab (w.extract (j+1) (w.size-1)) :: rs
  return ⟨(.lop_end last.toUInt16 :: rs).reverse⟩

/-- At least one tetra is consumed per iteration. Keep quoted data
distinct even in a special block, where the resolver discards it. -/
def parseBody (w : Array UInt32) (i : Nat) (files : List UInt8)
    (rs : List MmoRecord) : Nat → Except MmoError MmoObject
  | 0 => .error .truncated
  | fuel+1 =>
    let t := w.getD i 0
    let j := i+1
    let yz := t.toUInt16
    let y := (t.toNat/256).toUInt8
    let z := t.toUInt8.toNat
    let bad := Except.error (ε := MmoError) (α := MmoObject) (.badDirective t)
    if i ≥ w.size then .error .truncated
    else if t.toNat / 2^24 ≠ 0x98 then parseBody w j files (.tetra t :: rs) fuel
    else match (t.toNat/65536).toUInt8.toNat with
    | 0 => if yz ≠ 1 then bad else parseBody w (j+1) files (.lop_quote (w.getD j 0) :: rs) fuel
    | 1 | 3 =>
      if z ≠ 1 ∧ z ≠ 2 then bad else
      let addr := y.toUInt64 * 2^56 + (if z = 2 then octa w j else (w.getD j 0).toUInt64)
      let recd := if t < 0x98020000 then MmoRecord.lop_loc addr else .lop_fixo addr
      parseBody w (j+z) files (recd :: rs) fuel
    | 2 => parseBody w j files (.lop_skip yz :: rs) fuel
    | 4 => parseBody w j files (.lop_fixr yz :: rs) fuel
    | 5 =>
      let raw := w.getD j 0
      if (yz ≠ 16 ∧ yz ≠ 24) ∨ raw ≥ 0x2000000 then bad
      else parseBody w (j+1) files (.lop_fixrx t.toUInt8 raw :: rs) fuel
    | 6 =>
      if files.any (fun b => decide (b = y)) != (z == 0) then .error (.badFile y)
      else
        let files := if z = 0 then files else y :: files
        parseBody w (j+z) files (.lop_file y (w.extract j (j+z)) :: rs) fuel
    | 7 => if files.isEmpty then .error .badLine else parseBody w j files (.lop_line yz :: rs) fuel
    | 8 => parseBody w j files (.lop_spec yz :: rs) fuel
    | 10 => postamble w j yz.toNat rs
    | _ => bad

end MmoParser
open MmoParser

def parseObject (bytes : ByteArray) : Except MmoError MmoObject := do
  if bytes.size % 4 ≠ 0 then throw .truncated
  let w := words bytes.data #[] 0 (bytes.size/4)
  let head := w.getD 0 0
  if head.toNat / 256 ≠ 0x980901 then throw .badPreamble
  let start := 1 + head.toUInt8.toNat
  parseBody w start [] [.lop_pre (w.extract 1 start)] (w.size-start)

namespace MmoParser

def patch (m : Mem) (p v : UInt64) : Mem :=
  let a := Sem.alignAddr .tetra p
  let old := m.readBE .tetra a
  m.writeBE .tetra a (if old = 0 then v else Arith.XOR old v)

private def symbolCount : MmoRecord → Option Nat
  | .lop_stab syms => some syms.size
  | .tetra .. | .lop_quote .. | .lop_loc .. | .lop_skip .. | .lop_fixo ..
  | .lop_fixr .. | .lop_fixrx .. | .lop_file .. | .lop_line .. | .lop_spec ..
  | .lop_pre .. | .lop_post .. | .lop_end .. => none

private def validTrailer (rs : List MmoRecord) : Bool :=
  match rs with
  | [table, last] => match last with
    | .lop_end n => symbolCount table == some n.toNat
    | .tetra .. | .lop_quote .. | .lop_loc .. | .lop_skip .. | .lop_fixo ..
    | .lop_fixr .. | .lop_fixrx .. | .lop_file .. | .lop_line .. | .lop_spec ..
    | .lop_pre .. | .lop_post .. | .lop_stab .. => false
  | [] | [_] | _ :: _ :: _ :: _ => false

def resolve (m : Mem) (p : UInt64) (special : Bool) :
    List MmoRecord → Except MmoError MmoImage
  | [] => .error .badPostamble
  | r :: rs => match r with
    | .tetra t | .lop_quote t =>
      if special then resolve m p true rs
      else resolve (patch m p t.toUInt64) (Sem.alignAddr .tetra (p+4)) false rs
    | .lop_loc a => resolve m a false rs
    | .lop_skip n => resolve m (p+n.toUInt64) false rs
    | .lop_fixo a =>
      resolve (patch (patch m a (p >>> 32)) (a+4) p) p false rs
    | .lop_fixr d => resolve (patch m (p-4*d.toUInt64) d.toUInt64) p false rs
    | .lop_fixrx width t =>
      -- Only the address uses the signed displacement. Bit 24 of
      -- the original tetra toggles the instruction's direction.
      let raw := t.toUInt64
      let d := if raw < 2^24 then raw else raw - 2^24 - 2^width.toNat
      resolve (patch m (p-4*d) raw) p false rs
    | .lop_file .. | .lop_line .. => resolve m p false rs
    | .lop_spec .. => resolve m p true rs
    | .lop_post g vs =>
      if h : g.toNat < 32 ∨ g.toNat + vs.size ≠ 256 then .error .badPostamble
      else if validTrailer rs then
        .ok ⟨m, ⟨g.toNat, g.toNat_lt⟩, Nat.le_of_not_lt (fun lt => h (.inl lt)),
          Array.replicate g.toNat 0 ++ vs, by
            rw [Array.size_append, Array.size_replicate]
            exact Decidable.of_not_not (fun ne => h (.inr ne))⟩
      else .error .badSymbols
    | .lop_pre .. | .lop_stab .. | .lop_end .. => .error .badPostamble

end MmoParser

def resolveObject (obj : MmoObject) : Except MmoError MmoImage :=
  match obj.records with
  | [] => .error .badPreamble
  | first :: rs => match first with
    | .lop_pre .. => resolve .empty 0 false rs
    | .tetra .. | .lop_quote .. | .lop_loc .. | .lop_skip .. | .lop_fixo ..
    | .lop_fixr .. | .lop_fixrx .. | .lop_file .. | .lop_line .. | .lop_spec ..
    | .lop_post .. | .lop_stab .. | .lop_end .. => .error .badPreamble

end MMIXWare
