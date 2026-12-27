import MMIX.Logic.Lts

namespace MMIX.Logic
open Sem

inductive Outcome (S α : Type) where
  | ok (val : α) (state : S)
  | fault (reason : FaultKind) (state : S)
  | unsupported (reason : UnsupportedKind) (state : S)

structure Algebra (S : Type) where
  eval : (q : Req) → S → Outcome S q.Ans

variable {S α ω : Type}

/-- Interpret a request tree, retaining the state at a failed request. -/
def runProg (A : Algebra S) : StepProg α → S → Outcome S α :=
  StepProg.fold Outcome.ok Outcome.fault Outcome.unsupported fun q k s =>
    match A.eval q s with
    | .ok ans s' => k ans s'
    | .fault e s' => .fault e s'
    | .unsupported e s' => .unsupported e s'

def OutcomeRel {S₁ S₂ α : Type} (R : S₁ → S₂ → Prop) :
    Outcome S₁ α → Outcome S₂ α → Prop
  | .ok x a, o₂ => match o₂ with
    | .ok y b => x = y ∧ R a b
    | .fault .. => False
    | .unsupported .. => False
  | .fault e _, o₂ => match o₂ with
    | .ok .. => False
    | .fault f _ => e = f
    | .unsupported .. => False
  | .unsupported .., _ => True

/-- Predicate algebra induced by successful evaluation of each generator. -/
def WpProg (A : Algebra S) (p : StepProg α) (Q : α → S → Prop) : S → Prop :=
  StepProg.fold Q (fun _ _ => False) (fun _ _ => False)
    (fun q k s => ∃ ans s', A.eval q s = .ok ans s' ∧ k ans s') p

abbrev StepPost (S ω : Type) := Config S ω → List IoEvent → Cost → Prop

/-- Safe one-step WP. The continuation sees only this step's observations.
The world must admit a reply, and every admitted reply must work. -/
def WpStep (M : S → Boundary S) (W : World ω) (Q : StepPost S ω) (s : S) (w : ω) : Prop :=
  match M s with
  | .next s' δ => Q (.running s' w) [] δ
  | .halt code s' δ => Q (.halted s' w code) [.halt code] δ
  | .io q k => (∃ r w', W.step w q r w') ∧
      ∀ r w', W.step w q r w' → Q (.running (k r).state w') [.io q r] (k r).cost
  | .fault .. | .unsupported .. => False

/-- Continue with a total execution after accounting for a relative step. -/
def Continue (M : S → Boundary S) (W : World ω) (Q : Post)
    (tr : List IoEvent) (c : Cost) : StepPost S ω
  | .running s w, t, δ => Total M W Q s w (tr ++ t) (c + δ)
  | .halted _ _ code, t, δ => Q (tr ++ t) code (c + δ)
  | .failed .., _, _ | .unsupported .., _, _ => False

end MMIX.Logic
