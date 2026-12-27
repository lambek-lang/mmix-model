import MMIXWare.Mmo.Load

namespace MMIXWare
open MMIX

structure Segment where
  base : UInt64
  words : List UInt32

structure CanonicalImage where
  segments : List Segment
  rG : Fin 256
  hG_lo : 32 ≤ rG.val
  postGlobals : Array UInt64
  hPost : postGlobals.size = 256 - rG.val

def CanonicalImage.globals (img : CanonicalImage) : Array UInt64 :=
  Array.replicate img.rG.val 0 ++ img.postGlobals

@[simp] theorem CanonicalImage.size_globals (img : CanonicalImage) : img.globals.size = 256 := by
  simp [globals, img.hPost]

def CanonicalImage.main (img : CanonicalImage) : UInt64 := img.globals.getD 255 0

def writeTetras (m : Mem) (p : UInt64) : List UInt32 → Mem
  | [] => m
  | t :: ts => writeTetras (m.writeBE .tetra p t.toUInt64) (p+4) ts

def Segment.write (m : Mem) (s : Segment) := writeTetras m s.base s.words

def CanonicalImage.toMem (img : CanonicalImage) : Mem :=
  img.segments.foldl Segment.write Mem.empty

def Segment.contains (s : Segment) (p : UInt64) : Prop :=
  s.base.toNat ≤ p.toNat ∧ p.toNat < s.base.toNat + 4*s.words.length

def Segment.WF (s : Segment) : Prop :=
  s.base.toNat % 4 = 0 ∧ s.base.toNat + 4*s.words.length ≤ poolBase.toNat

structure CanonicalImageWF (img : CanonicalImage) : Prop where
  layout : ∀ s ∈ img.segments, s.WF
  disjoint : img.segments.Pairwise fun s t => ∀ p, s.contains p → ¬ t.contains p
  noHook : img.toMem.readBE .tetra 0xf0 = 0

def dataRecord (t : UInt32) : MmoRecord :=
  if t.toNat / 2^24 = 0x98 then .lop_quote t else .tetra t

def Segment.records (s : Segment) : List MmoRecord := .lop_loc s.base :: s.words.map dataRecord

def canonicalObject (img : CanonicalImage) : MmoObject :=
  ⟨.lop_pre #[] :: img.segments.flatMap Segment.records ++
    [.lop_post img.rG.val.toUInt8 img.postGlobals, .lop_stab #[], .lop_end 0]⟩

namespace MmoEmitter

def split64 (x : UInt64) : List UInt32 :=
  [(x.toNat / 2^32).toUInt32, x.toUInt32]

/-- Record fields are emitted verbatim. Location and absolute fixup
directives always use the full two-tetra address form. -/
def encodeRecord : MmoRecord → List UInt32
  | .tetra t => [t]
  | .lop_quote t => [0x98000001, t]
  | .lop_loc a => 0x98010002 :: split64 a
  | .lop_skip n => [0x98020000 + n.toUInt32]
  | .lop_fixo a => 0x98030002 :: split64 a
  | .lop_fixr n => [0x98040000 + n.toUInt32]
  | .lop_fixrx w t => [0x98050000 + w.toUInt32, t]
  | .lop_file i name => (0x98060000 + i.toUInt32 * 256 + name.size.toUInt32) :: name.toList
  | .lop_line n => [0x98070000 + n.toUInt32]
  | .lop_spec n => [0x98080000 + n.toUInt32]
  | .lop_pre info => (0x98090100 + info.size.toUInt32) :: info.toList
  | .lop_post g vs => (0x980a0000 + g.toUInt32) :: vs.toList.flatMap split64
  | .lop_stab syms => 0x980b0000 :: syms.toList
  | .lop_end n => [0x980c0000 + n.toUInt32]

def bytes (t : UInt32) := encodeBE .tetra t.toUInt64

end MmoEmitter
open MmoEmitter

def emitObject (obj : MmoObject) : ByteArray :=
  ⟨((obj.records.flatMap encodeRecord).flatMap bytes).toArray⟩

def emit (img : CanonicalImage) : ByteArray := emitObject (canonicalObject img)

end MMIXWare
