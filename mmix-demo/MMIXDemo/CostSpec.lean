import MMIXDemo.Lang

namespace MMIXDemo
open MMIX

/-- At most two extra registers per level. Deeper closed subtrees are folded. -/
def levels := 15

def Bin.oops : Bin → Nat
  | .add | .sub => 1
  | .mul => 10

def exprCost : Nat → Expr → Nat
  | 0, _ => 4
  | k+1, e => match e with
    | .const _ => 4
    | .bin op x y => exprCost k x + exprCost k y + op.oops
    | .ifz t x y => exprCost k y + exprCost k t + exprCost k x + 1

/-- A non-leaf pays 1 each for BZ (fall through), GET, SUBU, PUSHJ,
PUT and ADDU, plus 3 for POP. The leaf pays 3 each for BZ and POP.
The tail body pays 1 each for BZ, ADDU, SUBU and JMP and exits via a taken BZ. -/
def Program.computeCost : Program → Nat
  | .recSum n e => 13 + 9*n + exprCost levels e
  | .tailSum n => 8 + 4*n
  | .expr e => exprCost levels e

/-- Four setup instructions including one wyde store, 65υ + 1μ per
digit, two extra υ on the final PBNZ miss, and 12υ to print and halt. -/
def Program.exactCost (p : Program) : Cost :=
  let d := (digits 20 p.eval.toNat).length
  ⟨p.computeCost + (18 + 65*d), 1+d⟩

theorem digits_length (k n : Nat) : (digits k n).length ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [digits]
    dsimp only
    split <;> simp only [List.length_append, List.length_cons, List.length_nil]
    · omega
    · exact Nat.succ_le_succ (ih _)

theorem cost_bound (p : Program) : p.exactCost ≤ ⟨p.computeCost + 1318, 21⟩ := by
  have := digits_length 20 p.eval.toNat
  unfold Program.exactCost
  constructor <;> dsimp only <;> omega

theorem recSum_bound (n : Nat) (e : Expr) :
    (Program.recSum n e).exactCost ≤ ⟨13 + 9*n + exprCost levels e + 1318, 21⟩ :=
  cost_bound _

theorem tailSum_bound (n : Nat) :
    (Program.tailSum n).exactCost ≤ ⟨8 + 4*n + 1318, 21⟩ := cost_bound _

end MMIXDemo
