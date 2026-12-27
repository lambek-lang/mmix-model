namespace MMIX

inductive Width where
  | byte | wyde | tetra | octa
  deriving DecidableEq, Repr

def Width.byteWidth : Width → Nat
  | .byte => 1
  | .wyde => 2
  | .tetra => 4
  | .octa => 8

def Width.bitWidth (w : Width) : Nat := 8 * w.byteWidth

/-- Clear the low address bits to obtain the containing aligned word. -/
def Width.alignMask (w : Width) : UInt64 := (2 ^ 64 - w.byteWidth).toUInt64

def zeroExtend (w : Width) (v : UInt64) : UInt64 :=
  (v.toNat % 256 ^ w.byteWidth).toUInt64

@[simp] theorem zeroExtend_octa (v : UInt64) : zeroExtend .octa v = v := by
  apply UInt64.toNat_inj.mp
  have := v.toNat_lt
  simp [zeroExtend, Width.byteWidth, Nat.toUInt64]

def signExtend (w : Width) (v : UInt64) : UInt64 :=
  .ofBitVec ((v.toBitVec.setWidth w.bitWidth).signExtend 64)

-- Base-256 digits, least significant first. Reversal at the boundary
-- keeps both recursions structural and the radix laws independent of width.
private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => v.toUInt8 :: digits n (v / 256)

private def value : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

def encodeBE (w : Width) (v : UInt64) : List UInt8 :=
  (digits w.byteWidth v.toNat).reverse

def decodeBE (bs : List UInt8) : UInt64 := (value bs.reverse).toUInt64

private theorem digits_length (n v : Nat) : (digits n v).length = n := by
  induction n generalizing v <;> simp [digits, *]

@[simp] theorem encodeBE_length (w : Width) (v : UInt64) :
    (encodeBE w v).length = w.byteWidth := by
  simp [encodeBE, digits_length]

private theorem value_digits (n v : Nat) : value (digits n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [digits, value, Nat.mod_one]
  | succ n ih =>
    rw [digits, value, ih, Nat.pow_succ', Nat.mod_mul]
    rfl

@[simp] theorem decodeBE_encodeBE (w : Width) (v : UInt64) :
    decodeBE (encodeBE w v) = zeroExtend w v := by
  simp only [decodeBE, encodeBE, List.reverse_reverse, value_digits, zeroExtend]

private theorem digits_value (bs : List UInt8) : digits bs.length (value bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, digits, value, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (show b.toNat < 256 from b.toNat_lt), Nat.zero_add, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    change (b.toNat + 256 * value bs) % 256 = b.toNat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.toNat_lt]

private theorem value_lt (bs : List UInt8) : value bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value, List.length_cons, Nat.pow_succ']
    have := b.toNat_lt
    omega

theorem encodeBE_decodeBE (w : Width) (bs : List UInt8) (h : bs.length = w.byteWidth) :
    encodeBE w (decodeBE bs) = bs := by
  have len : bs.reverse.length = w.byteWidth := by simp [h]
  have lt : value bs.reverse < 2 ^ 64 := by
    refine Nat.lt_of_lt_of_le (value_lt _) ?_
    rw [len]
    cases w <;> decide
  unfold encodeBE decodeBE
  rw [show (value bs.reverse).toUInt64.toNat = value bs.reverse from Nat.mod_eq_of_lt lt,
    ← len, digits_value, List.reverse_reverse]

end MMIX
