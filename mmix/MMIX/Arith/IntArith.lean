import MMIX.Base.Bits
import MMIX.ISA.Reg

namespace MMIX.Arith
open ISA

/-! Lean's Nat.bitwise (including the UInt instances) and Nat.testBit
use choice. Tabulate the finite bit functions structurally, and use the
standard operators only in the specifications. -/

def bit (x : UInt64) (i : Nat) : Bool := decide ((x.toNat >>> i) % 2 = 1)

theorem bit_eq_getLsbD (x : UInt64) (i : Nat) : bit x i = x.toBitVec.getLsbD i := by
  rw [bit, Nat.shiftRight_eq_div_pow, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rfl

private def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if f n then (1 <<< n) + pack f n else pack f n

private theorem pack_lt (f : Nat → Bool) (n : Nat) : pack f n < 2 ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ, Nat.shiftLeft_eq, Nat.one_mul]
    split <;> omega

private theorem testBit_pack (f : Nat → Bool) (n i : Nat) (hi : i < n) :
    (pack f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack, Nat.shiftLeft_eq, Nat.one_mul]
    by_cases h : i = n
    · subst i
      cases f n <;> simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (pack_lt f n)]
    · have lt : i < n := by omega
      split <;> simp [Nat.testBit_two_pow_add_gt lt, ih lt]

def tabulate (f : Nat → Bool) : UInt64 := (pack f 64).toUInt64

@[simp] theorem bit_tabulate (f : Nat → Bool) (i : Nat) (hi : i < 64) :
    bit (tabulate f) i = f i := by
  rw [bit_eq_getLsbD, BitVec.getLsbD]
  change (pack f 64 % 2 ^ 64).testBit i = _
  rw [Nat.mod_eq_of_lt (pack_lt f 64), testBit_pack f 64 i hi]

def OR (y z : UInt64) : UInt64 := tabulate fun i => bit y i || bit z i
def ORN (y z : UInt64) : UInt64 := tabulate fun i => bit y i || !bit z i
def NOR (y z : UInt64) : UInt64 := tabulate fun i => !(bit y i || bit z i)
def XOR (y z : UInt64) : UInt64 := tabulate fun i => bit y i ^^ bit z i
def AND (y z : UInt64) : UInt64 := tabulate fun i => bit y i && bit z i
def ANDN (y z : UInt64) : UInt64 := tabulate fun i => bit y i && !bit z i
def NAND (y z : UInt64) : UInt64 := tabulate fun i => !(bit y i && bit z i)
def NXOR (y z : UInt64) : UInt64 := tabulate fun i => !(bit y i ^^ bit z i)

theorem tabulate_eq (f : Nat → Bool) (x : UInt64)
    (h : ∀ i, i < 64 → f i = x.toBitVec.getLsbD i) : tabulate f = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← bit_eq_getLsbD, bit_tabulate f i hi, h i hi]

theorem bitwise_spec (y z : UInt64) :
    OR y z = (y ||| z) ∧ ORN y z = (y ||| ~~~z) ∧ NOR y z = ~~~(y ||| z) ∧
    XOR y z = (y ^^^ z) ∧ AND y z = (y &&& z) ∧ ANDN y z = (y &&& ~~~z) ∧
    NAND y z = ~~~(y &&& z) ∧ NXOR y z = ~~~(y ^^^ z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply tabulate_eq <;> intro i hi <;> simp [bit_eq_getLsbD, hi]

/-- The low (sticky) byte of rA. MMIX-SIM stores exc shifted left by
eight to compare it directly with the corresponding enable bits. -/
structure EventMask where
  bits : UInt8
  deriving DecidableEq, Repr

namespace EventMask
def none : EventMask := ⟨0⟩
def D : EventMask := ⟨0x80⟩
def V : EventMask := ⟨0x40⟩
def W : EventMask := ⟨0x20⟩
def I : EventMask := ⟨0x10⟩
def O : EventMask := ⟨0x08⟩
def U : EventMask := ⟨0x04⟩
def Z : EventMask := ⟨0x02⟩
def X : EventMask := ⟨0x01⟩

private def combine (f : Bool → Bool → Bool) (a b : EventMask) : EventMask :=
  ⟨(pack (fun i => f (bit a.bits.toUInt64 i) (bit b.bits.toUInt64 i)) 8).toUInt8⟩

def union (a b : EventMask) : EventMask := combine (· || ·) a b
def has (a b : EventMask) : Bool := decide ((combine (· && ·) a b).bits ≠ 0)
def erase (a b : EventMask) : EventMask := combine (fun x y => x && !y) a b
end EventMask

structure ArithResult (α : Type) where
  val : α
  events : EventMask
  deriving DecidableEq, Repr

private def overflow (b : Bool) : EventMask := if b then .V else .none
def negative (x : UInt64) : Bool := decide (x ≥ 0x8000000000000000)

private theorem negative_msb (x : UInt64) : negative x = x.toBitVec.msb := by
  rw [negative, BitVec.msb_eq_toNat, decide_eq_decide]
  exact UInt64.le_iff_toNat_le (a := 0x8000000000000000) (b := x)

private theorem negative_iff (x : UInt64) : negative x = true ↔ x.toInt64 < 0 := by
  rw [negative_msb, BitVec.msb_eq_toInt, decide_eq_true_eq]
  exact (Int64.lt_iff_toInt_lt (x := x.toInt64) (y := 0)).symm

private theorem overflow_V (b : Bool) : overflow b = .V ↔ b = true := by
  cases b <;> decide

private theorem overflow_none (b : Bool) : overflow b = .none ↔ ¬ b = true := by
  cases b <;> decide

def addU (y z : UInt64) : UInt64 := y + z
def subU (y z : UInt64) : UInt64 := y - z
def scaleAddU (scale y z : UInt64) : UInt64 := scale * y + z

def addS (y z : UInt64) : ArithResult UInt64 :=
  let x := addU y z
  ⟨x, overflow (negative y == negative z && negative y != negative x)⟩

def subS (y z : UInt64) : ArithResult UInt64 :=
  let x := subU y z
  ⟨x, overflow (negative x == negative z && negative x != negative y)⟩

private theorem addS_events (y z : UInt64) :
    (addS y z).events = overflow (y.toBitVec.saddOverflow z.toBitVec) := by
  simp only [addS, addU, negative_msb, UInt64.toBitVec_add, BitVec.saddOverflow_eq]
  cases y.toBitVec.msb <;> cases z.toBitVec.msb <;> cases (y.toBitVec + z.toBitVec).msb <;> rfl

theorem addS_events_iff (y z : UInt64) :
    (addS y z).events = .V ↔ y.toBitVec.toInt + z.toBitVec.toInt < -(2 : Int)^63 ∨
      (2 : Int)^63 ≤ y.toBitVec.toInt + z.toBitVec.toInt := by
  simp only [addS_events, overflow_V, BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq]
  exact or_comm

theorem addS_noOverflow_toInt {y z : UInt64} (h : (addS y z).events = .none) :
    (addS y z).val.toBitVec.toInt = y.toBitVec.toInt + z.toBitVec.toInt := by
  rw [addS_events, overflow_none] at h
  exact BitVec.toInt_add_of_not_saddOverflow h

private theorem subS_events (y z : UInt64) :
    (subS y z).events = overflow (y.toBitVec.ssubOverflow z.toBitVec) := by
  simp only [subS, subU, negative_msb, UInt64.toBitVec_sub, BitVec.ssubOverflow_eq]
  cases y.toBitVec.msb <;> cases z.toBitVec.msb <;> cases (y.toBitVec - z.toBitVec).msb <;> rfl

theorem subS_events_iff (y z : UInt64) :
    (subS y z).events = .V ↔ y.toBitVec.toInt - z.toBitVec.toInt < -(2 : Int)^63 ∨
      (2 : Int)^63 ≤ y.toBitVec.toInt - z.toBitVec.toInt := by
  simp only [subS_events, overflow_V, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
  exact or_comm

theorem subS_noOverflow_toInt {y z : UInt64} (h : (subS y z).events = .none) :
    (subS y z).val.toBitVec.toInt = y.toBitVec.toInt - z.toBitVec.toInt := by
  rw [subS_events, overflow_none] at h
  exact BitVec.toInt_sub_of_not_ssubOverflow h

def negS (y : UInt8) (z : UInt64) : ArithResult UInt64 := subS y.toUInt64 z
def negU (y : UInt8) (z : UInt64) : UInt64 := subU y.toUInt64 z

def cmpS (y z : UInt64) : UInt64 :=
  if y.toInt64 < z.toInt64 then -1 else if y = z then 0 else 1

def cmpU (y z : UInt64) : UInt64 :=
  if y < z then -1 else if y = z then 0 else 1

def mulS (y z : UInt64) : ArithResult UInt64 :=
  let p := y.toBitVec.toInt * z.toBitVec.toInt
  let lo := y * z
  ⟨lo, overflow (decide (lo.toBitVec.toInt ≠ p))⟩

theorem mulS_events_iff (y z : UInt64) :
    (mulS y z).events = .V ↔ y.toBitVec.toInt * z.toBitVec.toInt < -(2 : Int)^63 ∨
      (2 : Int)^63 ≤ y.toBitVec.toInt * z.toBitVec.toInt := by
  simp only [mulS, overflow_V, decide_eq_true_eq, UInt64.toBitVec_mul]
  constructor
  · intro ne
    by_cases h : y.toBitVec.smulOverflow z.toBitVec = true
    · simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.symm
    · exact False.elim (ne (BitVec.toInt_mul_of_not_smulOverflow h))
  · intro out eq
    have lo := BitVec.le_toInt (y.toBitVec * z.toBitVec)
    have hi := BitVec.toInt_lt (x := y.toBitVec * z.toBitVec)
    omega

theorem mulS_noOverflow_toInt {y z : UInt64} (h : (mulS y z).events = .none) :
    (mulS y z).val.toBitVec.toInt = y.toBitVec.toInt * z.toBitVec.toInt := by
  simp only [mulS, overflow_none, decide_eq_true_eq] at h
  exact Decidable.byContradiction h

/-- Low octa first, then the high octa for rH. -/
def mulU (y z : UInt64) : UInt64 × UInt64 :=
  (y * z, ((y.toNat * z.toNat) >>> 64).toUInt64)

theorem mulU_identity (y z : UInt64) :
    2^64 * (mulU y z).2.toNat + (mulU y z).1.toNat = y.toNat * z.toNat := by
  have high : (y.toNat * z.toNat) / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (Nat.mul_lt_mul_of_lt_of_lt y.toNat_lt z.toNat_lt)
  simp only [mulU, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_mul,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt high, Nat.div_add_mod]

private theorem signed_value (x : UInt64) :
    x.toBitVec.toInt = if x.toInt64 < 0 then (x.toNat : Int) - 2^64 else (x.toNat : Int) := by
  rw [BitVec.toInt_eq_msb_cond, UInt64.toNat_toBitVec, ← negative_msb]
  by_cases h : x.toInt64 < 0
  · simp [negative_iff, h]
  · simp [negative_iff, h]

private theorem signed_sub_sub (x y z : UInt64) :
    (x - y - z).toBitVec.toInt = ((x.toNat : Int) - y.toNat - z.toNat).bmod (2^64) := by
  rw [UInt64.toBitVec_sub, UInt64.toBitVec_sub, BitVec.toInt_sub, BitVec.toInt_sub]
  simp only [BitVec.toInt_eq_toNat_bmod, UInt64.toNat_toBitVec, Int.bmod_sub_bmod,
    Int.sub_bmod_bmod]

-- A double sign correction can add a full radix to the lifted high word.
-- The product bounds make the balanced representative exact in either case.
private theorem signed_high_exact (h : Int) (lo : UInt64) (y z : BitVec 64)
    (lifted : h * 2^64 + lo.toNat = y.toInt * z.toInt ∨
      (h + (↑(2^64 : Nat) : Int)) * 2^64 + lo.toNat = y.toInt * z.toInt) :
    h.bmod (2^64) * 2^64 + lo.toNat = y.toInt * z.toInt := by
  have fits (q : Int) (e : q * 2^64 + lo.toNat = y.toInt * z.toInt) :
      q.bmod (2^64) = q := by
    have := lo.toNat_lt
    have := BitVec.le_toInt_mul_toInt (x := y) (y := z)
    have := BitVec.toInt_mul_toInt_le (x := y) (y := z)
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rcases lifted with e | e
  · rw [fits _ e]
    exact e
  · rw [← Int.add_bmod_right h (2^64), fits _ e]
    exact e

/-- MULU followed by one conditional subtraction per negative operand. -/
theorem mulU_to_smulhi (y z : UInt64) :
    let hi := (mulU y z).2 - (if y.toInt64 < 0 then z else 0) -
      (if z.toInt64 < 0 then y else 0)
    hi.toBitVec.toInt * 2^64 + ((mulU y z).1.toNat : Int) = y.toBitVec.toInt * z.toBitVec.toInt := by
  dsimp only
  rw [signed_sub_sub]
  apply signed_high_exact
  have prod := congrArg (fun n : Nat => (n : Int)) (mulU_identity y z)
  simp only [Int.natCast_add, Int.natCast_mul] at prod
  rw [signed_value y, signed_value z]
  (repeat' split) <;> simp only [UInt64.toNat_zero, Int.sub_mul, Int.mul_sub] <;> omega

/-- signed_odiv rounds down and gives a nonzero remainder the divisor's
sign. The sole unrepresentable quotient wraps to MIN. -/
def divS (y z : UInt64) : ArithResult (UInt64 × UInt64) :=
  if z = 0 then ⟨(0, y), .D⟩
  else
    let a := y.toBitVec.toInt
    let b := z.toBitVec.toInt
    let q := UInt64.ofBitVec (BitVec.ofInt 64 (a.fdiv b))
    let r := UInt64.ofBitVec (BitVec.ofInt 64 (a.fmod b))
    ⟨(q, r), overflow (decide (y = 0x8000000000000000 ∧ z = -1))⟩

/-- The word identity even covers DIV by zero and MIN / -1. -/
theorem divS_identity (y z : UInt64) :
    (divS y z).val.1 * z + (divS y z).val.2 = y := by
  unfold divS
  split
  · simp
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_mul]
    have h := congrArg (BitVec.ofInt 64) (Int.fdiv_mul_add_fmod y.toBitVec.toInt z.toBitVec.toInt)
    simpa only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt] using h

/-- The signed remainder is exact even when the quotient overflows.
In particular, it lies in [0,z) for z positive and (z,0] for z negative. -/
theorem divS_remainder (y z : UInt64) :
    (divS y z).val.2.toBitVec.toInt = y.toBitVec.toInt.fmod z.toBitVec.toInt := by
  unfold divS
  split
  · subst z
    rw [UInt64.toBitVec_zero, BitVec.toInt_zero, Int.fmod_zero]
  · let a := y.toBitVec.toInt
    let b := z.toBitVec.toInt
    have lo : -(2: Int)^63 ≤ b := BitVec.le_toInt _
    have hi : b < (2: Int)^63 := BitVec.toInt_lt
    have bounds : -(2: Int)^63 ≤ a.fmod b ∧ a.fmod b < (2: Int)^63 := by
      by_cases pos : 0 < b
      · have := Int.fmod_nonneg_of_pos a pos
        have := Int.fmod_lt_of_pos a pos
        omega
      by_cases neg : b < 0
      · have := (Int.fdiv_fmod_unique' (a := a) neg).mp ⟨rfl, rfl⟩
        omega
      rw [show b = 0 by omega, Int.fmod_zero]
      exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
    exact BitVec.toInt_ofInt_eq_self (by decide) bounds.1 bounds.2

private theorem fdiv_fits (a b : Int) (lo : -(2 : Int)^63 ≤ a) (hi : a < (2 : Int)^63)
    (hno : ¬ (a = -(2 : Int)^63 ∧ b = -1)) :
    -(2 : Int)^63 ≤ a.fdiv b ∧ a.fdiv b < (2 : Int)^63 := by
  have size := Int.natAbs_fdiv_le_natAbs a b
  refine ⟨by omega, ?_⟩
  by_cases min : a = -(2 : Int)^63
  · have strict : (-a) / (-b) < -a :=
      Int.ediv_lt_self_of_pos_of_ne_one (by omega) (by omega)
    rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv]
    split <;> omega
  · omega

theorem divS_quot_toInt {y z : UInt64} (hz : z ≠ 0)
    (hno : ¬ (y = 0x8000000000000000 ∧ z = -1)) :
    (divS y z).val.1.toBitVec.toInt = y.toBitVec.toInt.fdiv z.toBitVec.toInt ∧
      (divS y z).events = .none := by
  have bounds := fdiv_fits y.toBitVec.toInt z.toBitVec.toInt (BitVec.le_toInt _) BitVec.toInt_lt
    (by
      rintro ⟨hy, hz'⟩
      apply hno
      constructor
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.toInt_inj.mp
        exact hy
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.toInt_inj.mp
        exact hz')
  rw [divS, ite_eq_right hz]
  refine ⟨BitVec.toInt_ofInt_eq_self (w := 64) (by decide) bounds.1 bounds.2, ?_⟩
  exact (overflow_none (decide (y = 0x8000000000000000 ∧ z = -1))).mpr
    (fun e => hno (of_decide_eq_true e))

/-- Truncation adjusts an inexact negative quotient one step toward zero.
The adjustment to the remainder follows from the same quotient identity. -/
theorem fdiv_eq_tdiv_bridge (a b : Int) (hb : b ≠ 0) :
    (if a.fmod b = 0 ∨ (0 ≤ a ∧ 0 < b) ∨ (a ≤ 0 ∧ b < 0)
      then a.fdiv b else a.fdiv b + 1) = a.tdiv b ∧
    (if a.fmod b = 0 ∨ (0 ≤ a ∧ 0 < b) ∨ (a ≤ 0 ∧ b < 0)
      then a.fmod b else a.fmod b - b) = a.tmod b := by
  have q : (if a.fmod b = 0 ∨ (0 ≤ a ∧ 0 < b) ∨ (a ≤ 0 ∧ b < 0)
      then a.fdiv b else a.fdiv b + 1) = a.tdiv b := by
    rw [Int.tdiv_eq_fdiv]
    by_cases exactDiv : a.fmod b = 0
    · simp [exactDiv, Int.dvd_iff_fmod_eq_zero.mpr exactDiv]
    have ndvd : ¬ b ∣ a := fun hd => exactDiv (Int.dvd_iff_fmod_eq_zero.mp hd)
    have ha : a ≠ 0 := by
      intro h
      subst a
      exact exactDiv (Int.zero_fmod b)
    have sign : b.sign = if 0 ≤ b then 1 else -1 := by
      split
      · exact Int.sign_eq_one_of_pos (by omega)
      · exact Int.sign_eq_neg_one_of_neg (by omega)
    rw [ite_eq_right ndvd, sign]
    (repeat' split) <;> omega
  refine ⟨q, ?_⟩
  rw [Int.tmod_def, ← q]
  split
  · exact Int.fmod_def a b
  · rw [Int.fmod_def, Int.mul_add, Int.mul_one]
    omega

/-- odiv returns its two dividend limbs unchanged if the quotient would
not fit, including for a zero divisor. Neither case raises an event. -/
def divU (rD y z : UInt64) : UInt64 × UInt64 :=
  if rD < z then
    let n := rD.toNat * 2^64 + y.toNat
    ((n / z.toNat).toUInt64, (n % z.toNat).toUInt64)
  else (rD, y)

private theorem quotient_fits {d y z base : Nat} (h : d < z) (hy : y < base) :
    (d * base + y) / z < base := by
  rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt h), Nat.mul_comm base]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy (d * base))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right base h)

theorem divU_identity (rD y z : UInt64) (h : rD < z) :
    z.toNat * (divU rD y z).1.toNat + (divU rD y z).2.toNat =
      rD.toNat * 2^64 + y.toNat ∧ (divU rD y z).2 < z := by
  have lt := UInt64.lt_iff_toNat_lt.mp h
  have q := quotient_fits lt y.toNat_lt
  have r := Nat.mod_lt (rD.toNat * 2^64 + y.toNat) (Nat.zero_lt_of_lt lt)
  simp only [divU, h, ↓reduceIte, UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt q, Nat.mod_eq_of_lt (Nat.lt_trans r z.toNat_lt)]
  exact ⟨Nat.div_add_mod _ _, r⟩

def slU (y z : UInt64) : UInt64 := if z < 64 then y <<< z else 0
def srU (y z : UInt64) : UInt64 := if z < 64 then y >>> z else 0

def srS (y z : UInt64) : UInt64 :=
  if z < 64 then .ofBitVec (y.toBitVec.sshiftRight z.toNat)
  else if negative y then -1 else 0

def slS (y z : UInt64) : ArithResult UInt64 :=
  let x := slU y z
  ⟨x, overflow (decide (srS x z ≠ y))⟩

theorem slS_events_iff (y z : UInt64) :
    (slS y z).events = .V ↔ srS (slU y z) z ≠ y := by
  simp only [slS, overflow_V, decide_eq_true_eq]

theorem slS_noOverflow_iff (y z : UInt64) :
    (slS y z).events = .none ↔ srS (slU y z) z = y := by
  simp [slS, overflow_none]

theorem slU_of_lt (y z : UInt64) (h : z < 64) : slU y z = y <<< z := by
  rw [slU, ite_eq_left h]

theorem slU_of_ge (y z : UInt64) (h : 64 ≤ z) : slU y z = 0 := by
  rw [slU, ite_eq_right (UInt64.not_lt.mpr h)]

theorem srU_of_lt (y z : UInt64) (h : z < 64) : srU y z = y >>> z := by
  rw [srU, ite_eq_left h]

theorem srU_of_ge (y z : UInt64) (h : 64 ≤ z) : srU y z = 0 := by
  rw [srU, ite_eq_right (UInt64.not_lt.mpr h)]

theorem srS_of_lt (y z : UInt64) (h : z < 64) :
    srS y z = UInt64.ofBitVec (y.toBitVec.sshiftRight z.toNat) := by
  rw [srS, ite_eq_left h]

theorem srS_of_ge_negative (y z : UInt64) (h : 64 ≤ z) :
    srS y z = if negative y then -1 else 0 := by
  rw [srS, ite_eq_right (UInt64.not_lt.mpr h)]

theorem srS_of_ge (y z : UInt64) (h : 64 ≤ z) :
    srS y z = if y.toInt64 < 0 then -1 else 0 := by
  simp only [srS_of_ge_negative y z h, negative_iff]

def evalCond (c : Cond) (x : UInt64) : Bool :=
  match c with
  | .N => negative x
  | .Z => decide (x = 0)
  | .P => !negative x && decide (x ≠ 0)
  | .OD => decide (x % 2 = 1)
  | .NN => !negative x
  | .NZ => decide (x ≠ 0)
  | .NP => negative x || decide (x = 0)
  | .EV => decide (x % 2 = 0)

theorem evalCond_invert (c : Cond) (x : UInt64) : evalCond c.invert x = !evalCond c x := by
  have parity : decide (x % 2 = 0) = !decide (x % 2 = 1) := by
    rw [← decide_not, decide_eq_decide, ← UInt64.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_mod]
    change x.toNat % 2 = 0 ↔ ¬ x.toNat % 2 = 1
    omega
  have nz : decide (x ≠ 0) = !decide (x = 0) := decide_not
  cases c <;> simp only [Cond.invert, evalCond, nz, parity, Bool.not_not] <;>
    cases negative x <;> cases decide (x = 0) <;> rfl

private theorem cmp_tests (lt eq : Prop) [Decidable lt] [Decidable eq] :
    let x : UInt64 := if lt then -1 else if eq then 0 else 1
    evalCond .N x = decide lt ∧ evalCond .Z x = decide (¬lt ∧ eq) ∧
      evalCond .P x = decide (¬lt ∧ ¬eq) := by
  by_cases hl : lt <;> by_cases he : eq <;> simp [*] <;> decide

private theorem eq_signed (y z : UInt64) : y = z ↔ y.toInt64 = z.toInt64 :=
  ⟨congrArg UInt64.toInt64, fun h => congrArg Int64.toUInt64 h⟩

@[simp] theorem evalCond_cmpS_N (y z : UInt64) :
    evalCond .N (cmpS y z) = decide (y.toInt64 < z.toInt64) :=
  (cmp_tests (y.toInt64 < z.toInt64) (y = z)).1

@[simp] theorem evalCond_cmpS_Z (y z : UInt64) :
    evalCond .Z (cmpS y z) = decide (y.toInt64 = z.toInt64) := by
  rw [cmpS, (cmp_tests (y.toInt64 < z.toInt64) (y = z)).2.1, decide_eq_decide, eq_signed]
  simp only [Int64.lt_iff_toInt_lt, ← Int64.toInt_inj]
  omega

@[simp] theorem evalCond_cmpS_P (y z : UInt64) :
    evalCond .P (cmpS y z) = decide (y.toInt64 > z.toInt64) := by
  rw [cmpS, (cmp_tests (y.toInt64 < z.toInt64) (y = z)).2.2, decide_eq_decide, eq_signed]
  simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj]
  omega

@[simp] theorem evalCond_cmpS_NN (y z : UInt64) :
    evalCond .NN (cmpS y z) = decide (y.toInt64 ≥ z.toInt64) := by
  rw [← show Cond.N.invert = .NN from rfl, evalCond_invert, evalCond_cmpS_N,
    ← decide_not, decide_eq_decide]
  exact Int64.not_lt

@[simp] theorem evalCond_cmpS_NZ (y z : UInt64) :
    evalCond .NZ (cmpS y z) = decide (y.toInt64 ≠ z.toInt64) := by
  rw [← show Cond.Z.invert = .NZ from rfl, evalCond_invert, evalCond_cmpS_Z]
  exact decide_not.symm

@[simp] theorem evalCond_cmpS_NP (y z : UInt64) :
    evalCond .NP (cmpS y z) = decide (y.toInt64 ≤ z.toInt64) := by
  rw [← show Cond.P.invert = .NP from rfl, evalCond_invert, evalCond_cmpS_P,
    ← decide_not, decide_eq_decide]
  exact Int64.not_lt

@[simp] theorem evalCond_cmpU_N (y z : UInt64) :
    evalCond .N (cmpU y z) = decide (y < z) :=
  (cmp_tests (y < z) (y = z)).1

@[simp] theorem evalCond_cmpU_Z (y z : UInt64) :
    evalCond .Z (cmpU y z) = decide (y = z) := by
  rw [cmpU, (cmp_tests (y < z) (y = z)).2.1, decide_eq_decide]
  simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  omega

@[simp] theorem evalCond_cmpU_P (y z : UInt64) :
    evalCond .P (cmpU y z) = decide (y > z) := by
  rw [cmpU, (cmp_tests (y < z) (y = z)).2.2, decide_eq_decide]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  omega

@[simp] theorem evalCond_cmpU_NN (y z : UInt64) :
    evalCond .NN (cmpU y z) = decide (y ≥ z) := by
  rw [← show Cond.N.invert = .NN from rfl, evalCond_invert, evalCond_cmpU_N,
    ← decide_not, decide_eq_decide]
  exact UInt64.not_lt

@[simp] theorem evalCond_cmpU_NZ (y z : UInt64) :
    evalCond .NZ (cmpU y z) = decide (y ≠ z) := by
  rw [← show Cond.Z.invert = .NZ from rfl, evalCond_invert, evalCond_cmpU_Z]
  exact decide_not.symm

@[simp] theorem evalCond_cmpU_NP (y z : UInt64) :
    evalCond .NP (cmpU y z) = decide (y ≤ z) := by
  rw [← show Cond.P.invert = .NP from rfl, evalCond_invert, evalCond_cmpU_P,
    ← decide_not, decide_eq_decide]
  exact UInt64.not_lt

/-- Independent base-radix digits. Nat subtraction saturates at zero. -/
private def laneDif (radix : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, y, z =>
    (y % radix - z % radix) + radix * laneDif radix n (y / radix) (z / radix)

def bdif (y z : UInt64) : UInt64 := (laneDif 256 8 y.toNat z.toNat).toUInt64
def wdif (y z : UInt64) : UInt64 := (laneDif 65536 4 y.toNat z.toNat).toUInt64
def tdif (y z : UInt64) : UInt64 := (laneDif (2^32) 2 y.toNat z.toNat).toUInt64
def odif (y z : UInt64) : UInt64 := (y.toNat - z.toNat).toUInt64

def wydeShift (pos : WydePos) (yz : UInt16) : UInt64 :=
  yz.toUInt64 <<< (match pos with
    | .H => 48 | .MH => 32 | .ML => 16 | .L => 0 : UInt64)

def evalWydeCore (op : WydeOp) (old shifted : UInt64) : UInt64 :=
  match op with
  | .SET => shifted
  | .INC => old + shifted
  | .OR => OR old shifted
  | .ANDN => ANDN old shifted

def evalWyde (op : WydeOp) (pos : WydePos) (old : UInt64) (yz : UInt16) : UInt64 :=
  evalWydeCore op old (wydeShift pos yz)

theorem evalWyde_literal64 (x v : UInt64) :
    evalWyde .INC .L (evalWyde .INC .ML (evalWyde .INC .MH
      (evalWyde .SET .H x (v.toNat / 2^48).toUInt16) (v.toNat / 2^32).toUInt16)
      (v.toNat / 2^16).toUInt16) v.toUInt16 = v := by
  apply UInt64.toNat_inj.mp
  have := v.toNat_lt
  simp [evalWyde, evalWydeCore, wydeShift, UInt64.toNat_add, UInt64.toNat_shiftLeft,
    Nat.toUInt16, Nat.shiftLeft_eq]
  omega

def checkSignedStore (w : Width) (val : UInt64) : EventMask :=
  match w with
  | .byte | .wyde | .tetra => overflow (decide (signExtend w val ≠ val))
  | .octa => .none

@[simp] theorem checkSignedStore_octa (val : UInt64) : checkSignedStore .octa val = .none := rfl

theorem checkSignedStore_none_iff (w : Width) (v : UInt64) :
    checkSignedStore w v = .none ↔ w = .octa ∨ signExtend w v = v := by
  cases w <;> simp [checkSignedStore, overflow_none]

theorem checkSignedStore_V_iff (w : Width) (v : UInt64) :
    checkSignedStore w v = .V ↔ w ≠ .octa ∧ signExtend w v ≠ v := by
  have distinct : EventMask.none ≠ EventMask.V := by decide
  cases w <;> simp [checkSignedStore, overflow_V, distinct]

example : mulU 2 0x8000000000000000 = (0, 1) := by decide
example : divS (-7) 3 = ⟨(-3, 2), .none⟩ := by decide
example : divS 7 (-3) = ⟨(-3, -2), .none⟩ := by decide
example : divS (-7) (-3) = ⟨(2, -1), .none⟩ := by decide
example : divS 0x8000000000000000 (-1) = ⟨(0x8000000000000000, 0), .V⟩ := by decide
example : divS 9 0 = ⟨(0, 9), .D⟩ := by decide
example : divU 1 1 3 = (0x5555555555555555, 2) := by decide
example : divU 1 2 0 = (1, 2) := by decide
example : slS 1 64 = ⟨0, .V⟩ := by decide
example : srS (-1) 0x100000000 = -1 := by decide

end MMIX.Arith
