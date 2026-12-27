namespace MMIX.ISA

structure Reg where
  idx : UInt8
  deriving DecidableEq, Repr

inductive OpSrc where
  | reg (r : Reg)
  | imm (v : UInt8)
  deriving DecidableEq, Repr

inductive Dir where
  | fwd | bwd
  deriving DecidableEq, Repr

inductive Cond where
  | N | Z | P | OD | NN | NZ | NP | EV
  deriving DecidableEq, Repr

def Cond.invert : Cond → Cond
  | .N => .NN
  | .Z => .NZ
  | .P => .NP
  | .OD => .EV
  | .NN => .N
  | .NZ => .Z
  | .NP => .P
  | .EV => .OD

@[simp] theorem Cond.invert_invert (c : Cond) : c.invert.invert = c := by
  cases c <;> rfl

inductive WydeOp where
  | SET | INC | OR | ANDN
  deriving DecidableEq, Repr

inductive WydePos where
  | H | MH | ML | L
  deriving DecidableEq, Repr

inductive RoundMode where
  | current | off | up | down | near
  deriving DecidableEq, Repr

namespace RoundMode

def toUInt8 (r : RoundMode) : UInt8 := r.ctorIdx.toUInt8

def ofUInt8? (b : UInt8) : Option RoundMode :=
  match b.toNat with
  | 0 => some .current
  | 1 => some .off
  | 2 => some .up
  | 3 => some .down
  | 4 => some .near
  | _ => none

/-- CONT supplies the mode in a full octa. Check the bound before narrowing. -/
def ofUInt64? (y : UInt64) : Option RoundMode :=
  if y ≤ 4 then ofUInt8? y.toUInt8 else none

@[simp] theorem ofUInt8?_toUInt8 (r : RoundMode) : ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

theorem toUInt8_ofUInt8? {b : UInt8} {r : RoundMode} (h : ofUInt8? b = some r) :
    r.toUInt8 = b := by
  unfold ofUInt8? at h
  split at h <;> cases h <;> apply UInt8.toNat_inj.mp <;> first | assumption | symm; assumption

end RoundMode

inductive SpecialReg where
  | rB | rD | rE | rH | rJ | rM | rR | rBB
  | rC | rN | rO | rS | rI | rT | rTT | rK
  | rQ | rU | rV | rG | rL | rA | rF | rP
  | rW | rX | rY | rZ | rWW | rXX | rYY | rZZ
  deriving DecidableEq, Repr

namespace SpecialReg

def toUInt8 (r : SpecialReg) : UInt8 := r.ctorIdx.toUInt8

def ofUInt8? (b : UInt8) : Option SpecialReg :=
  match b.toNat with
  | 0 => some .rB
  | 1 => some .rD
  | 2 => some .rE
  | 3 => some .rH
  | 4 => some .rJ
  | 5 => some .rM
  | 6 => some .rR
  | 7 => some .rBB
  | 8 => some .rC
  | 9 => some .rN
  | 10 => some .rO
  | 11 => some .rS
  | 12 => some .rI
  | 13 => some .rT
  | 14 => some .rTT
  | 15 => some .rK
  | 16 => some .rQ
  | 17 => some .rU
  | 18 => some .rV
  | 19 => some .rG
  | 20 => some .rL
  | 21 => some .rA
  | 22 => some .rF
  | 23 => some .rP
  | 24 => some .rW
  | 25 => some .rX
  | 26 => some .rY
  | 27 => some .rZ
  | 28 => some .rWW
  | 29 => some .rXX
  | 30 => some .rYY
  | 31 => some .rZZ
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (r : SpecialReg) : ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

theorem toUInt8_ofUInt8? {b : UInt8} {r : SpecialReg} (h : ofUInt8? b = some r) :
    r.toUInt8 = b := by
  unfold ofUInt8? at h
  split at h <;> cases h <;> apply UInt8.toNat_inj.mp <;> first | assumption | symm; assumption

end SpecialReg

inductive OrdSpecial where
  | rB | rD | rE | rH | rJ | rM | rR | rBB
  | rF | rP | rW | rX | rY | rZ | rWW | rXX
  | rYY | rZZ
  deriving DecidableEq, Repr

inductive WareSpecial where
  | rC | rN | rO | rS | rI | rT | rTT | rK
  | rQ | rU | rV
  deriving DecidableEq, Repr

/-- The window bounds and arithmetic status each have a dedicated request. -/
inductive SpecialClass where
  | ordinary (r : OrdSpecial)
  | ware (r : WareSpecial)
  | rG | rL | rA
  deriving DecidableEq, Repr

def SpecialReg.classify : SpecialReg → SpecialClass
  | .rB => .ordinary .rB
  | .rD => .ordinary .rD
  | .rE => .ordinary .rE
  | .rH => .ordinary .rH
  | .rJ => .ordinary .rJ
  | .rM => .ordinary .rM
  | .rR => .ordinary .rR
  | .rBB => .ordinary .rBB
  | .rC => .ware .rC
  | .rN => .ware .rN
  | .rO => .ware .rO
  | .rS => .ware .rS
  | .rI => .ware .rI
  | .rT => .ware .rT
  | .rTT => .ware .rTT
  | .rK => .ware .rK
  | .rQ => .ware .rQ
  | .rU => .ware .rU
  | .rV => .ware .rV
  | .rG => .rG
  | .rL => .rL
  | .rA => .rA
  | .rF => .ordinary .rF
  | .rP => .ordinary .rP
  | .rW => .ordinary .rW
  | .rX => .ordinary .rX
  | .rY => .ordinary .rY
  | .rZ => .ordinary .rZ
  | .rWW => .ordinary .rWW
  | .rXX => .ordinary .rXX
  | .rYY => .ordinary .rYY
  | .rZZ => .ordinary .rZZ

end MMIX.ISA
