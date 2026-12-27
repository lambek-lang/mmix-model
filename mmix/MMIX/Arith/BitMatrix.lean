import MMIX.Arith.IntArith

namespace MMIX.Arith

def mux (rM y z : UInt64) : UInt64 :=
  tabulate fun i => if bit rM i then bit y i else bit z i

theorem mux_spec (rM y z : UInt64) :
    mux rM y z = ((y &&& rM) ||| (z &&& ~~~rM)) := by
  apply tabulate_eq
  intro i hi
  simp [bit_eq_getLsbD, hi]
  cases rM.toBitVec[i] <;> simp

/-- Sideways add counts the bits set in y and clear in z. -/
def sadd (y z : UInt64) : UInt64 :=
  ((List.range 64).countP fun i => bit y i && !bit z i).toUInt64

/-- MMIX-ARITH bool_mult broadcasts byte k of y into the output
bytes selected by bit k of each byte of z. Number bytes from the LSB. -/
private def products (y z : UInt64) (n k : Nat) : Bool :=
  bit z (8 * (n / 8) + k) && bit y (8 * k + n % 8)

def mor (y z : UInt64) : UInt64 :=
  tabulate fun n => (List.range 8).any (products y z n)

def mxor (y z : UInt64) : UInt64 :=
  tabulate fun n => (List.range 8).foldl (fun acc k => acc ^^ products y z n k) false

private theorem products_at (y z : UInt64) (i j : Nat) (hj : j < 8) :
    products y z (8 * i + j) = fun k => bit z (8 * i + k) && bit y (8 * k + j) := by
  unfold products
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem mor_bit (y z : UInt64) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    bit (mor y z) (8 * i + j) =
      (List.range 8).any (fun k => bit z (8 * i + k) && bit y (8 * k + j)) := by
  rw [mor, bit_tabulate _ _ (by omega), products_at y z i j hj]

/-- The anti-diagonal Boolean matrix selects byte 7 − i for output byte i. -/
theorem mor_bswap (y : UInt64) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    bit (mor y 0x0102040810204080) (8 * i + j) = bit y (8 * (7 - i) + j) := by
  have mask : ∀ a b : Fin 8,
      bit 0x0102040810204080 (8 * a.val + b.val) = true ↔ b.val = 7 - a.val := by decide
  rw [mor_bit y _ i j hi hj, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨sel, value⟩ := Bool.and_eq_true_iff.mp h
    have eq : k = 7 - i := (mask ⟨i, hi⟩ ⟨k, List.mem_range.mp hk⟩).mp sel
    subst k
    exact value
  · intro h
    have hk : 7 - i < 8 := by omega
    exact ⟨7 - i, List.mem_range.mpr hk,
      Bool.and_eq_true_iff.mpr ⟨(mask ⟨i, hi⟩ ⟨7 - i, hk⟩).mpr rfl, h⟩⟩

theorem mxor_bit (y z : UInt64) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    bit (mxor y z) (8 * i + j) =
      (List.range 8).foldl (fun acc k => acc ^^ (bit z (8 * i + k) && bit y (8 * k + j))) false := by
  rw [mxor, bit_tabulate _ _ (by omega), products_at y z i j hj]

end MMIX.Arith
