namespace MMIX

/-- Relative cost in υ (oops) and μ (mems), ordered componentwise. -/
structure Cost where
  υ : Nat := 0
  μ : Nat := 0
  deriving DecidableEq, Repr

namespace Cost

theorem ext {a b : Cost} (h : a.υ = b.υ) (k : a.μ = b.μ) : a = b := by
  cases a
  cases b
  simp_all

instance : Zero Cost := ⟨{}⟩
instance : Add Cost := ⟨fun a b => ⟨a.υ + b.υ, a.μ + b.μ⟩⟩
instance : LE Cost := ⟨fun a b => a.υ ≤ b.υ ∧ a.μ ≤ b.μ⟩

theorem add_assoc (a b c : Cost) : a + b + c = a + (b + c) :=
  ext (Nat.add_assoc ..) (Nat.add_assoc ..)

theorem add_comm (a b : Cost) : a + b = b + a :=
  ext (Nat.add_comm ..) (Nat.add_comm ..)

@[simp] theorem zero_add (a : Cost) : 0 + a = a :=
  ext (Nat.zero_add _) (Nat.zero_add _)

@[simp] theorem add_zero (a : Cost) : a + 0 = a := rfl

theorem le_refl (a : Cost) : a ≤ a := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : Cost} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h.1 k.1, Nat.le_trans h.2 k.2⟩

theorem le_antisymm {a b : Cost} (h : a ≤ b) (k : b ≤ a) : a = b :=
  ext (Nat.le_antisymm h.1 k.1) (Nat.le_antisymm h.2 k.2)

theorem add_le_add {a b c d : Cost} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d :=
  ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩

end Cost
end MMIX
