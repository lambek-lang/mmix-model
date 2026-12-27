import MMIX.Base.Patched
import MMIX.Sem.Req

namespace MMIX
open ISA

def stackBase : UInt64 := 0x6000000000000000
def userLimit : UInt64 := 0x8000000000000000
def stackCapOctas : Nat := 2 ^ 58

theorem stackCapOctas_eq : stackCapOctas = (userLimit.toNat - stackBase.toNat) / 8 := by decide

/-- Ordinary architectural special registers stored as a flat record.
Total projection eliminates size invariants and out-of-bounds defaults. -/
structure OrdSpecials where
  rB  : UInt64 := 0
  rD  : UInt64 := 0
  rE  : UInt64 := 0
  rH  : UInt64 := 0
  rJ  : UInt64 := 0
  rM  : UInt64 := 0
  rR  : UInt64 := 0
  rBB : UInt64 := 0
  rF  : UInt64 := 0
  rP  : UInt64 := 0
  rW  : UInt64 := 0
  rX  : UInt64 := 0
  rY  : UInt64 := 0
  rZ  : UInt64 := 0
  rWW : UInt64 := 0
  rXX : UInt64 := 0
  rYY : UInt64 := 0
  rZZ : UInt64 := 0
  deriving DecidableEq, Repr

def OrdSpecials.get (s : OrdSpecials) : OrdSpecial → UInt64
  | .rB  => s.rB  | .rD  => s.rD  | .rE  => s.rE  | .rH  => s.rH
  | .rJ  => s.rJ  | .rM  => s.rM  | .rR  => s.rR  | .rBB => s.rBB
  | .rF  => s.rF  | .rP  => s.rP  | .rW  => s.rW  | .rX  => s.rX
  | .rY  => s.rY  | .rZ  => s.rZ  | .rWW => s.rWW | .rXX => s.rXX
  | .rYY => s.rYY | .rZZ => s.rZZ

def OrdSpecials.set (s : OrdSpecials) (k : OrdSpecial) (v : UInt64) : OrdSpecials :=
  match k with
  | .rB  => { s with rB  := v } | .rD  => { s with rD  := v }
  | .rE  => { s with rE  := v } | .rH  => { s with rH  := v }
  | .rJ  => { s with rJ  := v } | .rM  => { s with rM  := v }
  | .rR  => { s with rR  := v } | .rBB => { s with rBB := v }
  | .rF  => { s with rF  := v } | .rP  => { s with rP  := v }
  | .rW  => { s with rW  := v } | .rX  => { s with rX  := v }
  | .rY  => { s with rY  := v } | .rZ  => { s with rZ  := v }
  | .rWW => { s with rWW := v } | .rXX => { s with rXX := v }
  | .rYY => { s with rYY := v } | .rZZ => { s with rZZ := v }

@[simp] theorem OrdSpecials.get_set (s : OrdSpecials) (k j : OrdSpecial) (v : UInt64) :
    (s.set k v).get j = if k = j then v else s.get j := by
  cases k <;> cases j <;> rfl

@[simp] theorem OrdSpecials.get_default (k : OrdSpecial) : ({} : OrdSpecials).get k = 0 := by
  cases k <;> rfl

@[simp] theorem OrdSpecials.set_zero_default (k : OrdSpecial) :
    ({} : OrdSpecials).set k 0 = {} := by
  cases k <;> rfl

structure SavedFrame where
  saved : List UInt64
  fits : saved.length ≤ 255

def savedDepth : List SavedFrame → Nat
  | [] => 0
  | f :: fs => savedDepth fs + f.saved.length + 1

/-- Layer 1 architectural register file. Local windows and saved frames
are pure lists to avoid array/list conversion churn in proofs. -/
structure ArchRegs where
  rG : Fin 256
  hG_lo : 32 ≤ rG.val
  locals : List UInt64
  hL_le : locals.length ≤ rG.val
  globals : Array UInt64
  hGlob : globals.size = 256
  stack : List SavedFrame
  hDepth : savedDepth stack < stackCapOctas
  hCap : savedDepth stack + locals.length ≤ stackCapOctas

/-- Expose marginal registers as zero when lowering G. -/
def exposeGlobals (a : Array UInt64) (old g : Nat) :=
  (List.range (old-g)).foldl (fun a i => a.setIfInBounds (g+i) 0) a

@[simp] theorem size_exposeGlobals (a : Array UInt64) (old g : Nat) :
    (exposeGlobals a old g).size = a.size := by
  unfold exposeGlobals
  induction List.range (old-g) generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem getD_set (a : Array UInt64) (v : UInt64) {i : Nat} (hi : i < a.size) (k : Nat) :
    (a.setIfInBounds i v).getD k 0 = if i = k then v else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_left hi]
  split <;> rfl

theorem exposeGlobals_get (xs : Array UInt64) (old g k : Nat) (size : xs.size = 256)
    (lo : g ≤ k) (hi : k < 256) :
    (exposeGlobals xs old g).getD k 0 = if k < old then 0 else xs.getD k 0 := by
  have aux (n : Nat) : (exposeGlobals xs (g+n) g).getD k 0 =
      if k < g+n then 0 else xs.getD k 0 := by
    induction n with
    | zero => simp [exposeGlobals, Nat.not_lt_of_ge lo]
    | succ n ih =>
      have eq : exposeGlobals xs (g+n.succ) g =
          (exposeGlobals xs (g+n) g).setIfInBounds (g+n) 0 := by
        simp [exposeGlobals, List.range_succ, List.foldl_append]
      rw [eq]
      by_cases e : g+n = k
      · rw [getD_set _ _ (by rw [size_exposeGlobals, size]; omega), ite_eq_left e,
          ite_eq_left (by omega)]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right e,
          ← Array.getD_eq_getD_getElem?, ih]
        split <;> split <;> first | rfl | omega
  by_cases h : g ≤ old
  · simpa [Nat.add_sub_of_le h] using aux (old-g)
  · simp [exposeGlobals, Nat.sub_eq_zero_of_le (by omega : old ≤ g), show ¬k < old by omega]

/-- Update local slot `i`, zero-extending the local window if needed. -/
def putLocal (v : List UInt64) (i : Nat) (x : UInt64) : List UInt64 :=
  (v ++ List.replicate (i + 1 - v.length) 0).set i x

theorem get_putLocal (v : List UInt64) (i : Nat) (x : UInt64) (k : Nat) :
    (putLocal v i x)[k]?.getD 0 = if i = k then x else v[k]?.getD 0 := by
  rw [putLocal, List.getElem?_set]
  split
  · subst k
    rw [ite_eq_left (by simp; omega)]; rfl
  · by_cases hk : k < v.length
    · rw [List.getElem?_append_left hk]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      rw [List.getElem?_eq_none (by omega)]
      split <;> rfl

theorem putLocal_putLocal (v : List UInt64) (i : Nat) (x y : UInt64) :
    putLocal (putLocal v i x) i y = putLocal v i y := by
  have le : i + 1 - (putLocal v i x).length = 0 := by simp [putLocal]; omega
  rw [putLocal, le, List.replicate_zero, List.append_nil, putLocal, List.set_set]; rfl

@[simp] theorem length_putLocal (v : List UInt64) (i : Nat) (x : UInt64) :
    (putLocal v i x).length = max v.length (i + 1) := by
  rw [putLocal, List.length_set, List.length_append, List.length_replicate]
  match Nat.decLe v.length (i + 1) with
  | isTrue h => rw [Nat.add_sub_of_le h, Nat.max_eq_right h]
  | isFalse h =>
    have ge : i + 1 ≤ v.length := Nat.le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le ge, Nat.add_zero, Nat.max_eq_left ge]

namespace ArchRegs

def readReg (r : ArchRegs) (x : Reg) : UInt64 :=
  if x.idx.toNat ≥ r.rG.val then r.globals.getD x.idx.toNat 0
  else r.locals[x.idx.toNat]?.getD 0

def putGlobal (r : ArchRegs) (i : Nat) (v : UInt64) : ArchRegs :=
  { r with globals := r.globals.setIfInBounds i v, hGlob := by simp [r.hGlob] }

@[simp] theorem rG_putGlobal (r : ArchRegs) (i : Nat) (v : UInt64) :
    (r.putGlobal i v).rG = r.rG := rfl

@[simp] theorem locals_putGlobal (r : ArchRegs) (i : Nat) (v : UInt64) :
    (r.putGlobal i v).locals = r.locals := rfl

@[simp] theorem stack_putGlobal (r : ArchRegs) (i : Nat) (v : UInt64) :
    (r.putGlobal i v).stack = r.stack := rfl

/-- Allocate through X and assign it, given the two window bounds. -/
def setLocal (r : ArchRegs) (x : Reg) (v : UInt64) (hlt : x.idx.toNat < r.rG.val)
    (hcap : savedDepth r.stack + max r.locals.length (x.idx.toNat + 1) ≤ stackCapOctas) :
    ArchRegs :=
  { r with locals := putLocal r.locals x.idx.toNat v
           hL_le := by rw [length_putLocal]; exact Nat.max_le.mpr ⟨r.hL_le, hlt⟩
           hCap := by rw [length_putLocal]; exact hcap }

section
variable (r : ArchRegs) (x : Reg) (v : UInt64) (hlt : x.idx.toNat < r.rG.val)
  (hcap : savedDepth r.stack + max r.locals.length (x.idx.toNat + 1) ≤ stackCapOctas)

@[simp] theorem rG_setLocal : (r.setLocal x v hlt hcap).rG = r.rG := rfl

@[simp] theorem locals_setLocal :
    (r.setLocal x v hlt hcap).locals = putLocal r.locals x.idx.toNat v := rfl

@[simp] theorem stack_setLocal : (r.setLocal x v hlt hcap).stack = r.stack := rfl

@[simp] theorem globals_setLocal : (r.setLocal x v hlt hcap).globals = r.globals := rfl
end

def writeReg (r : ArchRegs) (x : Reg) (v : UInt64) : Except Sem.UnsupportedKind ArchRegs :=
  if x.idx.toNat ≥ r.rG.val then .ok (r.putGlobal x.idx.toNat v)
  else if x.idx.toNat < r.locals.length then
    .ok { r with locals := r.locals.set x.idx.toNat v
                 hL_le := by simpa using r.hL_le
                 hCap := by simpa using r.hCap }
  else .error .unallocatedDest

private theorem padded_le (r : ArchRegs) (i : Nat) (h : ¬ i ≥ r.rG.val) :
    r.locals.length + (i+1-r.locals.length) ≤ r.rG.val := by
  by_cases le : r.locals.length ≤ i+1
  · rw [Nat.add_sub_of_le le]
    exact Nat.lt_of_not_ge h
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le), Nat.add_zero]
    exact r.hL_le

def ensureDest (r : ArchRegs) (x : Reg) : Except Sem.UnsupportedKind ArchRegs :=
  if h : x.idx.toNat ≥ r.rG.val then .ok r else
  let n := x.idx.toNat + 1 - r.locals.length
  if hc : savedDepth r.stack + (r.locals.length + n) ≤ stackCapOctas then
    .ok { r with locals := r.locals ++ List.replicate n 0
                 hL_le := by simpa [n] using padded_le r _ h
                 hCap := by simpa using hc }
  else .error .stackCapacity

@[simp] theorem ensureDest_of_ge {r : ArchRegs} {x : Reg} (h : x.idx.toNat ≥ r.rG.val) :
    r.ensureDest x = .ok r := by
  rw [ensureDest, dite_eq_left h]

@[simp] theorem writeReg_of_ge {r : ArchRegs} {x : Reg} (v : UInt64)
    (h : x.idx.toNat ≥ r.rG.val) :
    r.writeReg x v = .ok (r.putGlobal x.idx.toNat v) := by
  rw [writeReg, ite_eq_left h]

theorem ensureDest_then_writeReg_global {r : ArchRegs} {x : Reg} (v : UInt64)
    (hge : x.idx.toNat ≥ r.rG.val) :
    r.ensureDest x = .ok r ∧ r.writeReg x v = .ok (r.putGlobal x.idx.toNat v) :=
  ⟨ensureDest_of_ge hge, writeReg_of_ge v hge⟩

theorem ensureDest_then_writeReg_local {r : ArchRegs} {x : Reg} (v : UInt64)
    (hlt : x.idx.toNat < r.rG.val)
    (hcap : savedDepth r.stack + max r.locals.length (x.idx.toNat + 1) ≤ stackCapOctas) :
    ∃ r₁, r.ensureDest x = .ok r₁ ∧ r₁.writeReg x v = .ok (r.setLocal x v hlt hcap) := by
  have lt : ¬ x.idx.toNat ≥ r.rG.val := Nat.not_le_of_lt hlt
  have cap : savedDepth r.stack +
      (r.locals.length + (x.idx.toNat + 1 - r.locals.length)) ≤ stackCapOctas := by omega
  rw [ensureDest, dite_eq_right lt]
  dsimp only
  rw [dite_eq_left cap]
  refine ⟨_, rfl, ?_⟩
  have allocated : x.idx.toNat <
      (r.locals ++ List.replicate (x.idx.toNat + 1 - r.locals.length) 0).length := by
    rw [List.length_append, List.length_replicate]
    omega
  simp only [writeReg, ite_eq_right lt, ite_eq_left allocated, setLocal, putLocal]

theorem ensureDest_allocated {r r' : ArchRegs} {x : Reg} (ok : r.ensureDest x = .ok r') :
    x.idx.toNat ≥ r'.rG.val ∨ x.idx.toNat < r'.locals.length := by
  simp only [ensureDest] at ok
  split at ok
  · cases ok
    exact .inl ‹_›
  · split at ok
    · cases ok
      right
      simp only [List.length_append, List.length_replicate]
      omega
    · contradiction

private theorem prefix_fits (r : ArchRegs) (h : Nat) :
    min h r.locals.length ≤ 255 :=
  Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans r.hL_le (Nat.le_of_lt_succ r.rG.isLt))

/-- The lifecycle allocates local X before asking for a window shift.
Returning `Except` carries the exact failure reason instead of forcing
callers to re-check the allocation guard. -/
def pushWindow (r : ArchRegs) (x : Reg) : Except Sem.UnsupportedKind ArchRegs :=
  let h := if x.idx.toNat ≥ r.rG.val then r.locals.length else x.idx.toNat
  if x.idx.toNat < r.rG.val ∧ r.locals.length ≤ x.idx.toNat then .error .unallocatedDest else
  let f : SavedFrame := ⟨r.locals.take h, by simpa using prefix_fits r h⟩
  let vs := r.locals.drop (h+1)
  let fs := f :: r.stack
  if ok : savedDepth fs < stackCapOctas ∧ savedDepth fs + vs.length ≤ stackCapOctas then
    .ok { r with stack := fs, locals := vs, hDepth := ok.1, hCap := ok.2
                 hL_le := by simpa [vs] using Nat.le_trans (Nat.sub_le r.locals.length (h+1)) r.hL_le }
  else .error .stackCapacity

def principal (v : List UInt64) (n : Nat) : UInt64 :=
  if n > 0 ∧ n ≤ v.length then v[n-1]?.getD 0 else 0

def returns (v : List UInt64) (n : Nat) : List UInt64 :=
  if n = 0 then [] else principal v n :: v.take (n-1)

@[simp] theorem length_returns (v : List UInt64) (n : Nat) :
    (returns v n).length = min n (v.length + 1) := by
  cases n with
  | zero => simp [returns]
  | succ n => simp [returns, Nat.succ_min_succ]

def restored (f : SavedFrame) (v : List UInt64) (g n : Nat) :=
  (f.saved ++ returns v n).take g

@[simp] theorem length_restored (f : SavedFrame) (v : List UInt64) (g n : Nat) :
    (restored f v g n).length = min g (f.saved.length + min n (v.length+1)) := by
  simp [restored]

theorem pop_footprint (f : SavedFrame) (fs : List SavedFrame) (v : List UInt64) (g n : Nat) :
    savedDepth fs + (restored f v g n).length ≤ savedDepth (f :: fs) + v.length := by
  rw [length_restored, savedDepth]
  apply Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right ..) _)
  apply Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.min_le_right ..) _) _)
  rw [← Nat.add_assoc, Nat.add_comm v.length, ← Nat.add_assoc]
  exact Nat.le_refl _

def popWindow (r : ArchRegs) (x : UInt8) : Except Sem.UnsupportedKind ArchRegs :=
  match hs : r.stack with
  | [] => .error .emptyStack
  | f :: fs =>
    have cap : savedDepth (f :: fs) + r.locals.length ≤ stackCapOctas := hs ▸ r.hCap
    have dep : savedDepth fs + f.saved.length + 1 < stackCapOctas := by
      rw [← savedDepth, ← hs]; exact r.hDepth
    .ok { r with stack := fs, locals := restored f r.locals r.rG.val x.toNat
                 hL_le := by simp; exact Nat.min_le_left ..
                 hDepth := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..)
                   (Nat.le_add_right ..)) dep
                 hCap := Nat.le_trans (pop_footprint ..) cap }

theorem popWindow_footprint {r r' : ArchRegs} {x : UInt8} (ok : r.popWindow x = .ok r') :
    savedDepth r'.stack + r'.locals.length ≤ savedDepth r.stack + r.locals.length := by
  unfold popWindow at ok
  split at ok
  · contradiction
  · rename_i f fs st
    cases ok
    simp only [st]
    exact pop_footprint f fs _ _ _

def shrinkRL (r : ArchRegs) (v : UInt64) : ArchRegs :=
  { r with locals := r.locals.take v.toNat
           hL_le := by simpa using Nat.le_trans (Nat.min_le_right v.toNat r.locals.length) r.hL_le
           hCap := by
             simp only [List.length_take]
             exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right ..) _) r.hCap }

def setRG (r : ArchRegs) (v : UInt64) : Option ArchRegs :=
  let g := v.toNat
  if h : 32 ≤ g ∧ g ≤ 255 ∧ r.locals.length ≤ g then
    some { r with rG := ⟨g, Nat.lt_succ_of_le h.2.1⟩, hG_lo := h.1, hL_le := h.2.2
                  globals := exposeGlobals r.globals r.rG.val g, hGlob := by simp [r.hGlob] }
  else none

private theorem idx_eq (x y : Reg) : x.idx.toNat = y.idx.toNat ↔ y = x := by
  cases x
  cases y
  rw [UInt8.toNat_inj, Reg.mk.injEq, eq_comm]

@[simp] theorem readReg_putGlobal (r : ArchRegs) {x : Reg} (v : UInt64)
    (hge : x.idx.toNat ≥ r.rG.val) (y : Reg) :
    (r.putGlobal x.idx.toNat v).readReg y = if y = x then v else r.readReg y := by
  have hi : x.idx.toNat < r.globals.size := by rw [r.hGlob]; exact x.idx.toNat_lt
  simp only [readReg, putGlobal, getD_set _ _ hi, idx_eq]
  by_cases e : y = x
  · subst y
    simp only [ite_eq_left hge]
  · simp only [ite_eq_right e]

@[simp] theorem readReg_setLocal (r : ArchRegs) {x : Reg} (v : UInt64)
    (hlt : x.idx.toNat < r.rG.val)
    (hcap : savedDepth r.stack + max r.locals.length (x.idx.toNat + 1) ≤ stackCapOctas)
    (y : Reg) :
    (r.setLocal x v hlt hcap).readReg y = if y = x then v else r.readReg y := by
  simp only [readReg, setLocal, get_putLocal, idx_eq]
  by_cases e : y = x
  · subst y
    simp only [ite_eq_right (Nat.not_le_of_lt hlt)]
  · simp only [ite_eq_right e]

@[simp] theorem readReg_shrinkRL (r : ArchRegs) (v : UInt64) (y : Reg) :
    (r.shrinkRL v).readReg y =
      if y.idx.toNat < r.rG.val ∧ v.toNat ≤ y.idx.toNat then 0 else r.readReg y := by
  dsimp only [readReg, shrinkRL]
  by_cases hg : y.idx.toNat ≥ r.rG.val
  · rw [ite_eq_left hg, ite_eq_right (by omega), ite_eq_left hg]
  · rw [ite_eq_right hg]
    by_cases h : v.toNat ≤ y.idx.toNat
    · rw [ite_eq_left (by omega), List.getElem?_take_eq_none h]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right hg, List.getElem?_take_of_lt (by omega)]

/-- Crossing G exposes a zeroed global on descent and a marginal local on ascent. -/
@[simp] theorem readReg_setRG {r r' : ArchRegs} {v : UInt64} (ok : r.setRG v = some r')
    (y : Reg) :
    r'.readReg y = if r'.rG.val ≤ y.idx.toNat ∧ y.idx.toNat < r.rG.val ∨
        r.rG.val ≤ y.idx.toNat ∧ y.idx.toNat < r'.rG.val then 0 else r.readReg y := by
  simp only [setRG] at ok
  split at ok
  · cases ok
    dsimp only [readReg]
    by_cases newG : v.toNat ≤ y.idx.toNat
    · rw [ite_eq_left newG, exposeGlobals_get _ _ _ _ r.hGlob newG y.idx.toNat_lt]
      by_cases oldG : r.rG.val ≤ y.idx.toNat
      · rw [ite_eq_right (Nat.not_lt_of_ge oldG), ite_eq_right (by omega), ite_eq_left oldG]
      · rw [ite_eq_left (Nat.lt_of_not_ge oldG), ite_eq_left (by omega)]
    · rw [ite_eq_right newG]
      by_cases oldG : r.rG.val ≤ y.idx.toNat
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (Nat.le_trans r.hL_le oldG)]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right oldG]
  · contradiction

end ArchRegs

structure ArchState where
  pc : UInt64
  regs : ArchRegs
  ordSp : OrdSpecials := {}
  rA : Arith.ArithStatus := {}
  mem : Mem

end MMIX
