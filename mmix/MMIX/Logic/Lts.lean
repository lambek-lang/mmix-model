import MMIX.Logic.World

namespace MMIX.Logic
open Sem

inductive Config (S ω : Type) where
  | running (s : S) (w : ω)
  | halted (s : S) (w : ω) (code : UInt64)
  | failed (s : S) (w : ω) (reason : FaultKind)
  | unsupported (s : S) (w : ω) (reason : UnsupportedKind)

abbrev Label := List IoEvent × Cost
abbrev Post := List IoEvent → UInt64 → Cost → Prop

variable {S ω : Type}

inductive Step (M : S → Boundary S) (W : World ω) : Config S ω → Label → Config S ω → Prop where
  | next {s w s' δ} : M s = .next s' δ →
      Step M W (.running s w) ([], δ) (.running s' w)
  | halt {s w code s' δ} : M s = .halt code s' δ →
      Step M W (.running s w) ([.halt code], δ) (.halted s' w code)
  | io {s w q k r w'} : M s = .io q k → W.step w q r w' →
      Step M W (.running s w) ([.io q r], (k r).cost) (.running (k r).state w')
  | fault {s w e s'} : M s = .fault e s' →
      Step M W (.running s w) ([], 0) (.failed s' w e)
  | unsupported {s w e} : M s = .unsupported e →
      Step M W (.running s w) ([], 0) (.unsupported s w e)

inductive Runs (M : S → Boundary S) (W : World ω) (start : Config S ω) :
    Label → Config S ω → Prop where
  | refl : Runs M W start ([], 0) start
  | snoc {tr c x t δ y} : Runs M W start (tr, c) x → Step M W x (t, δ) y →
      Runs M W start (tr ++ t, c + δ) y

variable {M : S → Boundary S} {W : World ω} {Q P : Post} {s : S} {w : ω}
  {tr : List IoEvent} {c : Cost} {x y z : Config S ω}

theorem Runs.single {l} (h : Step M W x l y) : Runs M W x l y := by
  cases l
  simpa using Runs.snoc .refl h

theorem Runs.trans {l} (h : Runs M W x (tr, c) y) (g : Runs M W y l z) :
    Runs M W x (tr ++ l.1, c + l.2) z := by
  induction g with
  | refl => simpa
  | snoc _ step ih => simpa [Cost.add_assoc] using ih.snoc step

def Reachable (M : S → Boundary S) (W : World ω) (s : S) (w : ω)
    (cfg : Config S ω) (tr : List IoEvent) (c : Cost) : Prop :=
  Runs M W (.running s w) (tr, c) cfg

def Safe (M : S → Boundary S) (W : World ω) (Q : Post) (tr : List IoEvent) (c : Cost) :
    Config S ω → Prop
  | .running s w => ∃ l y, Step M W (.running s w) l y
  | .halted _ _ code => Q tr code c
  | .failed .. | .unsupported .. => False

def Partial (M : S → Boundary S) (W : World ω) (Q : Post) (s : S) (w : ω) : Prop :=
  ∀ ⦃cfg tr c⦄, Reachable M W s w cfg tr c → Safe M W Q tr c cfg

/-- Finite derivations require progress and cover *every* world response.
The trace and cost indices are observations already accumulated. -/
inductive Total (M : S → Boundary S) (W : World ω) (Q : Post) :
    S → ω → List IoEvent → Cost → Prop where
  | halted {s s' w tr c δ code} :
      M s = .halt code s' δ → Q (tr ++ [.halt code]) code (c + δ) → Total M W Q s w tr c
  | internal {s s' w tr c δ} :
      M s = .next s' δ → Total M W Q s' w tr (c + δ) → Total M W Q s w tr c
  | io {s w tr c q k} :
      M s = .io q k → (∃ r w', W.step w q r w') →
      (∀ r w', W.step w q r w' →
        Total M W Q (k r).state w' (tr ++ [.io q r]) (c + (k r).cost)) →
      Total M W Q s w tr c

/-- Reindex a derivation by changing only the prefix of each observation. -/
theorem Total.reindex (h : Total M W Q s w tr c) {t d}
    (post : ∀ l code δ, Q (tr ++ l) code (c + δ) → P (t ++ l) code (d + δ)) :
    Total M W P s w t d := by
  induction h generalizing t d with
  | halted hm hq => exact .halted hm (post _ _ _ hq)
  | internal hm _ ih =>
    refine .internal hm (ih ?_)
    intro l code δ
    simp only [Cost.add_assoc]
    exact post _ _ _
  | io hm progress _ ih =>
    refine .io hm progress fun r w' hw => ih r w' hw ?_
    intro l code δ
    simp only [List.append_assoc, Cost.add_assoc]
    exact post _ _ _

theorem total_mono (h : Total M W Q s w tr c) (post : ∀ l code δ, Q l code δ → P l code δ) :
    Total M W P s w tr c :=
  h.reindex fun _ _ _ => post _ _ _

theorem total_shift {t d} :
    Total M W Q s w (tr ++ t) (c + d) ↔
      Total M W (fun l code δ => Q (tr ++ l) code (c + δ)) s w t d := by
  constructor <;> intro h <;> apply h.reindex <;> simp [Cost.add_assoc]

theorem total_implies_exists_halt (h : Total M W Q s w tr c) :
    ∃ t δ s' w' code, Runs M W (.running s w) (t, δ) (.halted s' w' code) ∧
      Q (tr ++ t) code (c + δ) := by
  induction h with
  | halted hm hq => exact ⟨_, _, _, _, _, .single (.halt hm), hq⟩
  | internal hm _ ih =>
    obtain ⟨_, _, _, _, _, run, hq⟩ := ih
    exact ⟨_, _, _, _, _, (Runs.single (.next hm)).trans run, by simpa [Cost.add_assoc] using hq⟩
  | io hm progress _ ih =>
    obtain ⟨r, w', hw⟩ := progress
    obtain ⟨_, _, _, _, _, run, hq⟩ := ih r w' hw
    exact ⟨_, _, _, _, _, (Runs.single (.io hm hw)).trans run, by simpa [Cost.add_assoc] using hq⟩

theorem total_false_impossible : ¬ Total M W (fun _ _ _ => False) s w tr c := by
  intro h
  obtain ⟨_, _, _, _, _, _, f⟩ := total_implies_exists_halt h
  exact f

theorem Total.progress (h : Total M W Q s w tr c) :
    ∃ l y, Step M W (.running s w) l y := by
  cases h with
  | halted hm _ => exact ⟨_, _, .halt hm⟩
  | internal hm _ => exact ⟨_, _, .next hm⟩
  | io hm progress _ =>
    obtain ⟨_, _, hw⟩ := progress
    exact ⟨_, _, .io hm hw⟩

private def Residual (M : S → Boundary S) (W : World ω) (Q : Post) (l : Label) :
    Config S ω → Prop
  | .running s w => Total M W Q s w l.1 l.2
  | .halted _ _ code => Q l.1 code l.2
  | .failed .. | .unsupported .. => False

private theorem residual_runs (h : Total M W Q s w [] 0) {l}
    (run : Runs M W (.running s w) l x) : Residual M W Q l x := by
  induction run with
  | refl => exact h
  | snoc _ step ih =>
    cases step with
    | next hm | halt hm | fault hm | unsupported hm =>
      simp only [Residual] at ih
      cases ih with
      | halted he hq => rw [hm] at he; cases he <;> exact hq
      | internal he next => rw [hm] at he; cases he <;> simpa [Residual] using next
      | io he _ _ => rw [hm] at he; cases he
    | io hm hw =>
      simp only [Residual] at ih
      cases ih with
      | halted he _ | internal he _ => rw [hm] at he; cases he
      | io he _ k => rw [hm] at he; cases he; exact k _ _ hw

theorem total_implies_partial (h : Total M W Q s w [] 0) : Partial M W Q s w := by
  intro cfg tr c run
  have res := residual_runs h run
  cases cfg with
  | running => exact Total.progress res
  | _ => exact res

def InfiniteRun (M : S → Boundary S) (W : World ω) (x : Config S ω) : Prop :=
  ∃ f : Nat → Config S ω, f 0 = x ∧ ∀ n, ∃ l, Step M W (f n) l (f (n + 1))

theorem InfiniteRun.uncons (h : InfiniteRun M W x) :
    ∃ l y, Step M W x l y ∧ InfiniteRun M W y := by
  obtain ⟨f, rfl, steps⟩ := h
  obtain ⟨_, step⟩ := steps 0
  exact ⟨_, _, step, fun n => f (n + 1), rfl, fun n => steps (n + 1)⟩

theorem total_implies_no_infinite_run (h : Total M W Q s w tr c) :
    ¬ InfiniteRun M W (.running s w) := by
  induction h with
  | halted hm _ =>
    intro inf
    obtain ⟨_, _, step, tail⟩ := inf.uncons
    cases step with
    | halt =>
      obtain ⟨_, _, step', _⟩ := tail.uncons
      cases step'
    | _ => simp_all
  | internal hm _ ih =>
    intro inf
    obtain ⟨_, _, step, tail⟩ := inf.uncons
    cases step <;> simp_all
  | io hm _ _ ih =>
    intro inf
    obtain ⟨_, _, step, tail⟩ := inf.uncons
    cases step with
    | io he hw => rw [hm] at he; cases he; exact ih _ _ hw tail
    | _ => simp_all

/-- Compositional finite effectful execution reaching a running postcondition
`P` without requiring whole-program termination at `.halt`. Supports direct
verification of effectful `PUSHJ`/`POP` subroutines and I/O loops followed
by subsequent code. -/
inductive TotalTo (M : S → Boundary S) (W : World ω)
    (P : S → ω → List IoEvent → Cost → Prop) :
    S → ω → List IoEvent → Cost → Prop where
  | done {a : S} {u : ω} {l : List IoEvent} {d : Cost} :
      P a u l d → TotalTo M W P a u l d
  | internal {a b : S} {u : ω} {l : List IoEvent} {d δ : Cost} :
      M a = .next b δ → TotalTo M W P b u l (d + δ) → TotalTo M W P a u l d
  | io {a : S} {u : ω} {l : List IoEvent} {d : Cost} {q : IoReq} {k : q.Reply → Completion S} :
      M a = .io q k → (∃ r v, W.step u q r v) →
      (∀ r v, W.step u q r v →
        TotalTo M W P (k r).state v (l ++ [.io q r]) (d + (k r).cost)) →
      TotalTo M W P a u l d

namespace TotalTo

variable {P R : S → ω → List IoEvent → Cost → Prop}

theorem reindex (h : TotalTo M W P s w tr c) {t d}
    (post : ∀ b v l δ, P b v (tr ++ l) (c + δ) → R b v (t ++ l) (d + δ)) :
    TotalTo M W R s w t d := by
  induction h generalizing t d with
  | @done a u _ _ hp => exact .done (by simpa using post a u [] 0 (by simpa using hp))
  | internal hm _ ih =>
    refine .internal hm (ih ?_)
    intro b v l δ
    simp only [Cost.add_assoc]
    exact post _ _ _ _
  | io hm progress _ ih =>
    refine .io hm progress fun r w' hw => ih r w' hw ?_
    intro b v l δ
    simp only [List.append_assoc, Cost.add_assoc]
    exact post _ _ _ _

theorem mono (h : TotalTo M W P s w tr c) (post : ∀ b v l δ, P b v l δ → R b v l δ) :
    TotalTo M W R s w tr c :=
  h.reindex fun _ _ _ _ => post _ _ _ _

theorem shift {t d} :
    TotalTo M W P s w (tr ++ t) (c + d) ↔
      TotalTo M W (fun b v l δ => P b v (tr ++ l) (c + δ)) s w t d := by
  constructor <;> intro h <;> apply h.reindex <;> simp [Cost.add_assoc]

theorem bind (h : TotalTo M W P s w tr c)
    (next : ∀ b v l δ, P b v l δ → TotalTo M W R b v l δ) :
    TotalTo M W R s w tr c := by
  induction h with
  | done hp => exact next _ _ _ _ hp
  | internal hm _ ih => exact .internal hm ih
  | io hm progress _ ih => exact .io hm progress ih

/-- Prove each suffix from empty observations, prefixing its result by
the observations at the running state where the first derivation stops. -/
theorem seq (h : TotalTo M W P s w tr c)
    (next : ∀ b v t d, P b v t d →
      TotalTo M W (fun x y l δ => R x y (t ++ l) (d + δ)) b v [] 0) :
    TotalTo M W R s w tr c := by
  refine h.bind fun b v t d hp => ?_
  simpa using (shift (P := R) (tr := t) (c := d)).mpr (next b v t d hp)

theorem toTotal (h : TotalTo M W P s w tr c)
    (next : ∀ b v l δ, P b v l δ → Total M W Q b v l δ) :
    Total M W Q s w tr c := by
  induction h with
  | done hp => exact next _ _ _ _ hp
  | internal hm _ ih => exact .internal hm ih
  | io hm progress _ ih => exact .io hm progress ih

theorem implies_exists_run (h : TotalTo M W P s w tr c) :
    ∃ t δ s' w', Runs M W (.running s w) (t, δ) (.running s' w') ∧
      P s' w' (tr ++ t) (c + δ) := by
  induction h with
  | done hp => exact ⟨[], 0, _, _, .refl, by simpa using hp⟩
  | internal hm _ ih =>
    obtain ⟨_, _, _, _, run, hp⟩ := ih
    exact ⟨_, _, _, _, (Runs.single (.next hm)).trans run, by simpa [Cost.add_assoc] using hp⟩
  | io hm progress _ ih =>
    obtain ⟨r, w', hw⟩ := progress
    obtain ⟨_, _, _, _, run, hp⟩ := ih r w' hw
    exact ⟨_, _, _, _, (Runs.single (.io hm hw)).trans run, by simpa [Cost.add_assoc] using hp⟩

theorem false_impossible : ¬ TotalTo M W (fun _ _ _ _ => False) s w tr c := by
  intro h
  obtain ⟨_, _, _, _, _, f⟩ := h.implies_exists_run
  exact f

end TotalTo

section Refinement

variable {A B : Type} {R : A → B → Prop} {M₁ : A → Boundary A} {M₂ : B → Boundary B}
  {a : A} {b : B} (hSim : ∀ a b, R a b → BoundaryRel R (M₁ a) (M₂ b))

include hSim in
theorem total_of_refines (rel : R a b) (h : Total M₁ W Q a w tr c) :
    Total M₂ W Q b w tr c := by
  induction h generalizing b with
  | halted hm hq =>
    have sim := hSim _ _ rel
    rw [hm] at sim
    generalize hb : M₂ b = out at sim
    cases sim
    exact .halted hb hq
  | internal hm _ ih =>
    have sim := hSim _ _ rel
    rw [hm] at sim
    generalize hb : M₂ b = out at sim
    cases sim with
    | next hr => exact .internal hb (ih hr)
  | io hm progress _ ih =>
    have sim := hSim _ _ rel
    rw [hm] at sim
    generalize hb : M₂ b = out at sim
    cases sim with
    | io hk =>
      refine .io hb progress fun r w' hw => ?_
      rw [← (hk r).2]
      exact ih r w' hw (hk r).1

include hSim in
theorem totalTo_of_refines {P : A → ω → List IoEvent → Cost → Prop} (rel : R a b)
    (h : TotalTo M₁ W P a w tr c) :
    TotalTo M₂ W (fun b' w' tr' c' => ∃ a', R a' b' ∧ P a' w' tr' c') b w tr c := by
  induction h generalizing b with
  | done hp => exact .done ⟨_, rel, hp⟩
  | internal hm _ ih =>
    have sim := hSim _ _ rel
    rw [hm] at sim
    generalize hb : M₂ b = out at sim
    cases sim with
    | next hr => exact .internal hb (ih hr)
  | io hm progress _ ih =>
    have sim := hSim _ _ rel
    rw [hm] at sim
    generalize hb : M₂ b = out at sim
    cases sim with
    | io hk =>
      refine .io hb progress fun r w' hw => ?_
      rw [← (hk r).2]
      exact ih r w' hw (hk r).1

/-- Only configurations that can occur in a safe source run. -/
inductive ConfigRel (R : A → B → Prop) : Config A ω → Config B ω → Prop where
  | running {a : A} {b : B} {w : ω} : R a b → ConfigRel R (.running a w) (.running b w)
  | halted {a : A} {b : B} {w : ω} {code} : R a b → ConfigRel R (.halted a w code) (.halted b w code)

include hSim in
/-- Replay the target's actual world choices, preserving the whole label. -/
theorem runs_of_refines (rel : R a b) (h : Partial M₁ W Q a w) {l y}
    (run : Runs M₂ W (.running b w) l y) :
    ∃ x, Runs M₁ W (.running a w) l x ∧ ConfigRel R x y := by
  induction run with
  | refl => exact ⟨_, .refl, .running rel⟩
  | snoc _ step ih =>
    obtain ⟨_, src, hr⟩ := ih
    cases hr with
    | halted => cases step
    | @running a' b' w' hr =>
      have sim := hSim _ _ hr
      generalize ha : M₁ a' = out at sim
      cases step with
      | next hb =>
        rw [hb] at sim
        cases sim with
        | next hr' => exact ⟨_, src.snoc (.next ha), .running hr'⟩
        | unsupported => exact False.elim (h (src.snoc (.unsupported ha)))
      | halt hb =>
        rw [hb] at sim
        cases sim with
        | halt hr' => exact ⟨_, src.snoc (.halt ha), .halted hr'⟩
        | unsupported => exact False.elim (h (src.snoc (.unsupported ha)))
      | @io _ _ _ _ r _ hb hw =>
        rw [hb] at sim
        cases sim with
        | io hk =>
          rw [← (hk r).2]
          exact ⟨_, src.snoc (.io ha hw), .running (hk r).1⟩
        | unsupported => exact False.elim (h (src.snoc (.unsupported ha)))
      | unsupported hb =>
        rw [hb] at sim
        cases sim
        exact False.elim (h (src.snoc (.unsupported ha)))
      | fault hb =>
        rw [hb] at sim
        cases sim with
        | fault => exact False.elim (h (src.snoc (.fault ha)))
        | unsupported => exact False.elim (h (src.snoc (.unsupported ha)))

include hSim in
theorem partial_of_refines (rel : R a b) (h : Partial M₁ W Q a w) :
    Partial M₂ W Q b w := by
  intro cfg tr c run
  obtain ⟨_, src, hr⟩ := runs_of_refines hSim rel h run
  cases hr with
  | halted => exact h src
  | @running a' b' w' hr =>
    have sim := hSim _ _ hr
    generalize hb : M₂ b' = out at sim
    obtain ⟨_, _, step⟩ := h src
    cases step with
    | next ha => rw [ha] at sim; cases sim; exact ⟨_, _, .next hb⟩
    | halt ha => rw [ha] at sim; cases sim; exact ⟨_, _, .halt hb⟩
    | io ha hw => rw [ha] at sim; cases sim; exact ⟨_, _, .io hb hw⟩
    | fault ha => exact False.elim (h (src.snoc (.fault ha)))
    | unsupported ha => exact False.elim (h (src.snoc (.unsupported ha)))

end Refinement
end MMIX.Logic
