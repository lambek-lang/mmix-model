import MMIX.ISA.Opcode

namespace MMIX.ISA

structure InstrWord where
  op : Opcode
  x : UInt8
  y : UInt8
  z : UInt8
  deriving DecidableEq, Repr

/-- Concatenation and projections shared by the raw and legal codecs. -/
def join16 (y z : UInt8) : UInt16 := UInt16.ofNat (256 * y.toNat + z.toNat)
def hi16 (n : UInt16) : UInt8 := UInt8.ofNat (n.toNat / 256)
def lo16 (n : UInt16) : UInt8 := UInt8.ofNat n.toNat

def join24 (x : UInt8) (yz : UInt16) : BitVec 24 :=
  BitVec.ofNat 24 (65536 * x.toNat + yz.toNat)
def hi24 (n : BitVec 24) : UInt8 := UInt8.ofNat (n.toNat / 65536)
def lo24 (n : BitVec 24) : UInt16 := UInt16.ofNat n.toNat

def join32 (o : UInt8) (xyz : BitVec 24) : UInt32 :=
  UInt32.ofNat (16777216 * o.toNat + xyz.toNat)
def hi32 (n : UInt32) : UInt8 := UInt8.ofNat (n.toNat / 16777216)
def lo32 (n : UInt32) : BitVec 24 := BitVec.ofNat 24 n.toNat

@[simp] theorem hi16_join16 (x : UInt8) (y : UInt8) :
    hi16 (join16 x y) = x := by
  apply UInt8.toNat_inj.mp
  simp only [hi16, join16, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  have := x.toNat_lt
  have := y.toNat_lt
  omega

@[simp] theorem lo16_join16 (x : UInt8) (y : UInt8) :
    lo16 (join16 x y) = y := by
  apply UInt8.toNat_inj.mp
  simp only [lo16, join16, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  have := x.toNat_lt
  have := y.toNat_lt
  omega

@[simp] theorem join16_split (z : UInt16) :
    join16 (hi16 z) (lo16 z) = z := by
  apply UInt16.toNat_inj.mp
  simp only [hi16, lo16, join16, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  have := z.toNat_lt
  omega

@[simp] theorem hi24_join24 (x : UInt8) (y : UInt16) :
    hi24 (join24 x y) = x := by
  apply UInt8.toNat_inj.mp
  simp only [hi24, join24, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  have := x.toNat_lt
  have := y.toNat_lt
  omega

@[simp] theorem lo24_join24 (x : UInt8) (y : UInt16) :
    lo24 (join24 x y) = y := by
  apply UInt16.toNat_inj.mp
  simp only [lo24, join24, BitVec.toNat_ofNat, UInt16.toNat_ofNat']
  have := x.toNat_lt
  have := y.toNat_lt
  omega

@[simp] theorem join24_split (z : BitVec 24) :
    join24 (hi24 z) (lo24 z) = z := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi24, lo24, join24, BitVec.toNat_ofNat, UInt8.toNat_ofNat', UInt16.toNat_ofNat']
  omega

@[simp] theorem hi32_join32 (x : UInt8) (y : BitVec 24) :
    hi32 (join32 x y) = x := by
  apply UInt8.toNat_inj.mp
  simp only [hi32, join32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  have := x.toNat_lt
  omega

@[simp] theorem lo32_join32 (x : UInt8) (y : BitVec 24) :
    lo32 (join32 x y) = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, join32, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
  have := x.toNat_lt
  omega

@[simp] theorem join32_split (z : UInt32) :
    join32 (hi32 z) (lo32 z) = z := by
  apply UInt32.toNat_inj.mp
  simp only [hi32, lo32, join32, UInt32.toNat_ofNat', UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  have := z.toNat_lt
  omega

def decodeWord (t : UInt32) : InstrWord :=
  let xyz := lo32 t
  let yz := lo24 xyz
  ⟨.ofUInt8 (hi32 t), hi24 xyz, hi16 yz, lo16 yz⟩

def encodeWord (w : InstrWord) : UInt32 :=
  join32 w.op.toUInt8 (join24 w.x (join16 w.y w.z))

@[simp] theorem decodeWord_encodeWord (w : InstrWord) : decodeWord (encodeWord w) = w := by
  simp [decodeWord, encodeWord]

@[simp] theorem encodeWord_decodeWord (t : UInt32) : encodeWord (decodeWord t) = t := by
  simp [decodeWord, encodeWord]

end MMIX.ISA
