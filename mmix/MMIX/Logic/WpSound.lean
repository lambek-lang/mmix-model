import MMIX.Base.Patched
import MMIX.Logic.Wp

namespace MMIX.Logic
open Sem

variable {S α β ω : Type} {s : S}

theorem runProg_ret (A : Algebra S) (x : α) (s : S) :
    runProg A (.ret x) s = .ok x s := rfl

theorem runProg_ask (A : Algebra S) (q : Req) (k : q.Ans → StepProg α) (s : S) :
    runProg A (.ask q k) s =
      match A.eval q s with
      | .ok ans s' => runProg A (k ans) s'
      | .fault e s' => .fault e s'
      | .unsupported e s' => .unsupported e s' := rfl

theorem runProg_request (A : Algebra S) (q : Req) (s : S) :
    runProg A (.ask q .ret) s = A.eval q s := by
  rw [runProg_ask]
  cases A.eval q s <;> rfl

theorem runProg_bind (A : Algebra S) (p : StepProg α) (k : α → StepProg β) (s : S) :
    runProg A (p.bind k) s =
      match runProg A p s with
      | .ok x t => runProg A (k x) t
      | .fault e t => .fault e t
      | .unsupported e t => .unsupported e t := by
  induction p generalizing s with
  | ask q f ih =>
    simp only [StepProg.bind, runProg_ask] at ih ⊢
    cases A.eval q s <;> simp only [ih]
  | _ => rfl

/-- Agreement on generators lifts through the free syntax at every result type. -/
theorem runProg_refines {S₁ S₂ : Type} {R : S₁ → S₂ → Prop} {A₁ : Algebra S₁} {A₂ : Algebra S₂}
    (sim : ∀ q a b, R a b → OutcomeRel R (A₁.eval q a) (A₂.eval q b))
    (p : StepProg α) (a : S₁) (b : S₂) (hr : R a b) :
    OutcomeRel R (runProg A₁ p a) (runProg A₂ p b) := by
  induction p generalizing a b with
  | ret => exact ⟨rfl, hr⟩
  | fault => exact rfl
  | unsupported => exact True.intro
  | ask q k ih =>
    have rel := sim q a b hr
    rw [runProg_ask, runProg_ask]
    cases ha : A₁.eval q a <;> cases hb : A₂.eval q b <;>
      simp only [ha, hb, OutcomeRel] at rel ⊢
    · obtain ⟨rfl, h⟩ := rel
      exact ih _ _ _ h
    all_goals first | exact rel | contradiction

section Program
variable {A : Algebra S} {p : StepProg α} {Q P : α → S → Prop}

@[simp] theorem wpProg_ret (x : α) : WpProg A (.ret x) Q s ↔ Q x s := Iff.rfl

theorem wpProg_ask (q : Req) (k : q.Ans → StepProg α) :
    WpProg A (.ask q k) Q s ↔ ∃ ans s', A.eval q s = .ok ans s' ∧ WpProg A (k ans) Q s' :=
  Iff.rfl

theorem wpProg_bind (k : α → StepProg β) (post : β → S → Prop) :
    WpProg A (p.bind k) post s ↔ WpProg A p (fun x => WpProg A (k x) post) s := by
  unfold WpProg
  rw [StepProg.fold_bind]

theorem wpProg_iff :
    WpProg A p Q s ↔ ∃ x s', runProg A p s = .ok x s' ∧ Q x s' := by
  induction p generalizing s with
  | ret | fault | unsupported => simp [WpProg, runProg, and_assoc, exists_and_left]
  | ask q k ih =>
    rw [wpProg_ask, runProg_ask]
    cases A.eval q s <;> simp [ih, and_assoc, exists_and_left]

theorem wpProg_mono (h : WpProg A p Q s) (post : ∀ x s', Q x s' → P x s') :
    WpProg A p P s := by
  obtain ⟨x, s', run, hq⟩ := wpProg_iff.mp h
  exact wpProg_iff.mpr ⟨x, s', run, post _ _ hq⟩

/-- Each request in this tree preserves F on success, for every possible answer. -/
def Frames (A : Algebra S) (F : S → Prop) : StepProg α → Prop :=
  StepProg.fold (fun _ => True) (fun _ => True) (fun _ => True) fun q k =>
    (∀ ans s t, A.eval q s = .ok ans t → F s → F t) ∧ ∀ ans, k ans

/-- Frame an invariant using just the generators of the given program. -/
theorem wpProg_frame {F : S → Prop} (h : WpProg A p Q s) (hf : F s)
    (preserve : Frames A F p) :
    WpProg A p (fun x s' => Q x s' ∧ F s') s := by
  induction p generalizing s with
  | ret => exact ⟨h, hf⟩
  | fault | unsupported => exact False.elim h
  | ask q k ih =>
    rw [wpProg_ask] at h ⊢
    obtain ⟨ans, t, ok, next⟩ := h
    obtain ⟨step, rest⟩ := preserve
    exact ⟨ans, t, ok, @ih ans t next (step ans s t ok hf) (rest ans)⟩

end Program

section Machine

variable {M : S → Boundary S} {W : World ω} {w : ω} {Q : Post}
  {tr : List IoEvent} {c : Cost}

theorem wpStep_mono {P P' : StepPost S ω} (h : WpStep M W P s w)
    (post : ∀ cfg t δ, P cfg t δ → P' cfg t δ) : WpStep M W P' s w := by
  unfold WpStep at *
  generalize M s = out at h ⊢
  cases out with
  | next | halt => exact post _ _ _ h
  | io => exact ⟨h.1, fun r w' hw => post _ _ _ (h.2 r w' hw)⟩
  | fault | unsupported => exact h

theorem wpStep_total :
    WpStep M W (Continue M W Q tr c) s w ↔ Total M W Q s w tr c := by
  unfold WpStep
  constructor
  · intro step
    cases hm : M s with
    | next => rw [hm] at step; exact .internal hm (by simpa [Continue] using step)
    | halt => rw [hm] at step; exact .halted hm step
    | io => rw [hm] at step; exact .io hm step.1 step.2
    | fault | unsupported => rw [hm] at step; exact False.elim step
  · intro h
    cases h with
    | internal hm next => simpa [hm, Continue] using next
    | halted hm post => rw [hm]; exact post
    | io hm progress k => rw [hm]; exact ⟨progress, k⟩

/-- Compose a step specification with suffix proofs starting at empty
observations. Each suffix is charged exactly the prefix of its own branch. -/
theorem total_seq {P : StepPost S ω} (step : WpStep M W P s w)
    (next : ∀ s' w' t δ, P (.running s' w') t δ →
      Total M W (fun l code d => Q (tr ++ t ++ l) code (c + δ + d)) s' w' [] 0)
    (halt : ∀ s' w' code t δ, P (.halted s' w' code) t δ → Q (tr ++ t) code (c + δ)) :
    Total M W Q s w tr c := by
  apply wpStep_total.mp
  unfold WpStep at step ⊢
  cases hm : M s with
  | next =>
    rw [hm] at step
    simpa [Continue] using total_shift.mpr (next _ _ _ _ step)
  | halt => rw [hm] at step; exact halt _ _ _ _ _ step
  | io =>
    rw [hm] at step
    refine ⟨step.1, fun r w' hw => ?_⟩
    simpa [Continue] using total_shift.mpr (next _ _ _ _ (step.2 r w' hw))
  | fault | unsupported => rw [hm] at step; exact False.elim step

theorem total_bind_next {s' δ} (step : M s = .next s' δ)
    (next : Total M W (fun l code d => Q (tr ++ l) code (c + δ + d)) s' w [] 0) :
    Total M W Q s w tr c :=
  .internal step (by simpa using total_shift.mpr next)

/-- The invariant may refer to all observations so far. Only the rank must
decrease strictly, even when a step costs zero. -/
theorem total_loop_nat (rank : S → ω → Nat) (I : S → ω → List IoEvent → Cost → Prop)
    (body : ∀ a u l d, I a u l d → WpStep M W (fun cfg t δ =>
      match cfg with
      | .running b v => I b v (l ++ t) (d + δ) ∧ rank b v < rank a u
      | .halted _ _ code => Q (l ++ t) code (d + δ)
      | .failed .. => False
      | .unsupported .. => False) a u)
    (init : I s w tr c) : Total M W Q s w tr c := by
  induction n : rank s w using Nat.strongRecOn generalizing s w tr c with
  | ind _ ih =>
    apply wpStep_total.mp
    refine wpStep_mono (body _ _ _ _ init) ?_
    intro cfg t δ h
    cases cfg with
    | running b v => exact ih (rank b v) (n ▸ h.2) h.1 rfl
    | _ => exact h

/-- The potential pays for every transition including the final halt.
Both components of Cost are bounded independently. -/
theorem total_loop_nat_potential (rank : S → ω → Nat) (Φ : S → ω → Cost)
    (I : S → ω → List IoEvent → Cost → Prop)
    (body : ∀ a u l d, I a u l d → WpStep M W (fun cfg t δ =>
      match cfg with
      | .running b v => I b v (l ++ t) (d + δ) ∧ rank b v < rank a u ∧ δ + Φ b v ≤ Φ a u
      | .halted _ _ code => Q (l ++ t) code (d + δ) ∧ δ ≤ Φ a u
      | .failed .. => False
      | .unsupported .. => False) a u)
    (init : I s w [] 0) :
    Total M W (fun l code d => Q l code d ∧ d ≤ Φ s w) s w [] 0 := by
  refine total_loop_nat rank (fun a u l d => I a u l d ∧ d + Φ a u ≤ Φ s w) ?_
    ⟨init, by rw [Cost.zero_add]; exact Cost.le_refl _⟩
  rintro a u l d ⟨inv, bound⟩
  refine wpStep_mono (body _ _ _ _ inv) ?_
  intro cfg t δ h
  cases cfg with
  | running b v =>
    refine ⟨⟨h.1, ?_⟩, h.2.1⟩
    rw [Cost.add_assoc]
    exact Cost.le_trans (Cost.add_le_add (Cost.le_refl d) h.2.2) bound
  | halted => exact ⟨h.1, Cost.le_trans (Cost.add_le_add (Cost.le_refl d) h.2) bound⟩
  | _ => exact h

/-- Cost-graded reflexive-transitive closure of deterministic internal
transitions. Forms the compositional basic-block execution category. -/
inductive Steps (M : S → Boundary S) : S → S → Cost → Prop where
  | refl {a : S} : Steps M a a 0
  | one {a b : S} {c : Cost} : M a = .next b c → Steps M a b c
  | trans {a b c : S} {d e : Cost} : Steps M a b d → Steps M b c e → Steps M a c (d + e)

theorem Steps.toTotal {a b : S} {c d : Cost} (h : Steps M a b c)
    (k : Total M W Q b w tr (d + c)) : Total M W Q a w tr d := by
  induction h generalizing d with
  | refl => rwa [Cost.add_zero] at k
  | one eq => exact wpStep_total.mp (by simpa [WpStep, eq, Continue] using k)
  | trans _ _ ih ih' => exact ih (ih' (by rwa [Cost.add_assoc]))

/-- Compositional bounded loop rule: a rank-decreasing internal loop
produces a graded `Steps` derivation to its exit state, ready to compose
with any subsequent basic block. -/
theorem Steps.loop_nat (rank : S → Nat) (I : S → Cost → Prop) (Exit : S → Cost → Prop)
    (body : ∀ a d, I a d →
      (∃ b δ, Steps M a b δ ∧ I b (d + δ) ∧ rank b < rank a) ∨
      (∃ b δ, Steps M a b δ ∧ Exit b (d + δ)))
    {a : S} {d : Cost} (init : I a d) : ∃ b c, Steps M a b c ∧ Exit b (d + c) := by
  induction n : rank a using Nat.strongRecOn generalizing a d with
  | ind _ ih =>
    rcases body a d init with ⟨b, δ, s, hb, lt⟩ | ⟨b, δ, s, exit⟩
    · obtain ⟨c, e, s', hexit⟩ := ih (rank b) (n ▸ lt) hb rfl
      exact ⟨c, δ + e, s.trans s', by rwa [Cost.add_assoc] at hexit⟩
    · exact ⟨b, δ, s, exit⟩

namespace TotalTo

variable {P : S → ω → List IoEvent → Cost → Prop}

theorem ofSteps {a b : S} {δ : Cost} (h : Steps M a b δ) (post : P b w tr (c + δ)) :
    TotalTo M W P a w tr c := by
  suffices TotalTo M W P b w tr (c + δ) → TotalTo M W P a w tr c from this (.done post)
  clear post
  intro k
  induction h generalizing c with
  | refl => rwa [Cost.add_zero] at k
  | one hm => exact .internal hm k
  | trans _ _ ih ih' => exact ih (ih' (by rwa [Cost.add_assoc]))

/-- Continue a running execution after one safe machine step. -/
theorem step (h : WpStep M W (fun cfg t δ =>
    match cfg with
    | .running b v => TotalTo M W P b v (tr ++ t) (c + δ)
    | .halted .. | .failed .. | .unsupported .. => False) s w) :
    TotalTo M W P s w tr c := by
  unfold WpStep at h
  cases hm : M s with
  | next => rw [hm] at h; exact .internal hm (by simpa using h)
  | io => rw [hm] at h; exact .io hm h.1 h.2
  | halt | fault | unsupported => rw [hm] at h; exact False.elim h

theorem ofWpStep (h : WpStep M W (fun cfg t δ =>
    match cfg with
    | .running b v => P b v (tr ++ t) (c + δ)
    | .halted .. | .failed .. | .unsupported .. => False) s w) :
    TotalTo M W P s w tr c := by
  apply TotalTo.step
  refine wpStep_mono h ?_
  intro cfg t δ post
  cases cfg with
  | running => exact TotalTo.done post
  | _ => exact post

/-- The rank decreases only on return to the loop head. Each iteration
may itself be a finite effectful execution. -/
theorem loop_nat (rank : S → ω → Nat)
    (I Exit : S → ω → List IoEvent → Cost → Prop)
    (body : ∀ a u l d, I a u l d →
      TotalTo M W (fun b v l' d' =>
        (I b v l' d' ∧ rank b v < rank a u) ∨ Exit b v l' d') a u l d)
    (init : I s w tr c) : TotalTo M W Exit s w tr c := by
  induction n : rank s w using Nat.strongRecOn generalizing s w tr c with
  | ind _ ih =>
    refine (body _ _ _ _ init).bind ?_
    rintro b v l d (⟨inv, lt⟩ | exit)
    · exact ih (rank b v) (n ▸ lt) inv rfl
    · exact .done exit

/-- At the loop head the accumulated cost plus remaining potential is
bounded by the initial potential. The exit only owes its accumulated cost. -/
theorem loop_nat_potential (rank : S → ω → Nat) (Φ : S → ω → Cost)
    (I Exit : S → ω → List IoEvent → Cost → Prop)
    (body : ∀ a u l d, I a u l d →
      TotalTo M W (fun b v l' d' =>
        (I b v l' d' ∧ rank b v < rank a u ∧ d' + Φ b v ≤ d + Φ a u) ∨
        (Exit b v l' d' ∧ d' ≤ d + Φ a u)) a u l d)
    (init : I s w [] 0) :
    TotalTo M W (fun b v l d => Exit b v l d ∧ d ≤ Φ s w) s w [] 0 := by
  refine loop_nat rank (fun a u l d => I a u l d ∧ d + Φ a u ≤ Φ s w) _ ?_
    ⟨init, by rw [Cost.zero_add]; exact Cost.le_refl _⟩
  rintro a u l d ⟨inv, bound⟩
  refine (body _ _ _ _ inv).mono ?_
  rintro b v l' d' (⟨next, lt, le⟩ | ⟨exit, le⟩)
  · exact .inl ⟨⟨next, Cost.le_trans le bound⟩, lt⟩
  · exact .inr ⟨exit, Cost.le_trans le bound⟩

end TotalTo

end Machine
end MMIX.Logic

namespace MMIX.Mem

variable {m n p : Mem}

theorem Equiv.refl (m : Mem) : Equiv m m := fun _ => rfl

theorem Equiv.symm (h : Equiv m n) : Equiv n m := fun a => (h a).symm

theorem Equiv.trans (h : Equiv m n) (k : Equiv n p) : Equiv m p := fun a => (h a).trans (k a)

theorem Equiv.set (h : Equiv m n) (a : UInt64) (v : UInt8) :
    Equiv (m.set a v) (n.set a v) := by
  intro b
  rw [get_set, get_set, h b]

theorem Equiv.readBytes (h : Equiv m n) (a : UInt64) (len : Nat) :
    m.readBytes a len = n.readBytes a len := by
  induction len generalizing a with
  | zero => rfl
  | succ _ ih => rw [Mem.readBytes, Mem.readBytes, h a, ih]

theorem Equiv.writeBytes (h : Equiv m n) (a : UInt64) (bs : List UInt8) :
    Equiv (m.writeBytes a bs) (n.writeBytes a bs) := by
  induction bs generalizing m n a with
  | nil => exact h
  | cons v _ ih => exact ih (h.set a v) (a + 1)

theorem Equiv.readBE (h : Equiv m n) (w : Width) (a : UInt64) :
    m.readBE w a = n.readBE w a :=
  congrArg decodeBE (h.readBytes a w.byteWidth)

theorem Equiv.writeBE (h : Equiv m n) (w : Width) (a v : UInt64) :
    Equiv (m.writeBE w a v) (n.writeBE w a v) :=
  h.writeBytes a (encodeBE w v)

/-- An arbitrary byte footprint, including noncontiguous regions, can
serve as a frame for wpProg_frame. Addresses use modular arithmetic. -/
def AgreesOn (F : UInt64 → Prop) (m n : Mem) : Prop := ∀ b, F b → m.get b = n.get b

theorem AgreesOn.readBE {F : UInt64 → Prop} (eq : AgreesOn F m n)
    (w : Width) (p : UInt64) (h : ∀ i < w.byteWidth, F (p + UInt64.ofNat i)) :
    m.readBE w p = n.readBE w p := by
  apply congrArg decodeBE
  generalize w.byteWidth = l at *
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    rw [Mem.readBytes, Mem.readBytes, eq p (by simpa using h 0 (by omega)), ih]
    intro i hi
    rw [UInt64.add_assoc, UInt64.add_comm 1]
    have t := h (i+1) (by omega)
    rw [UInt64.ofNat_add] at t
    exact t

theorem AgreesOn.writeBytes {F : UInt64 → Prop} (h : AgreesOn F m n) (a : UInt64) (bs : List UInt8)
    (disjoint : ∀ i < bs.length, ¬ F (a + UInt64.ofNat i)) :
    AgreesOn F (m.writeBytes a bs) n := by
  intro b hb
  rw [write_preserves_outside]
  · exact h b hb
  · intro i hi eq
    exact disjoint i hi (eq ▸ hb)

theorem AgreesOn.writeBE {F : UInt64 → Prop} (h : AgreesOn F m n) (w : Width) (a v : UInt64)
    (disjoint : ∀ i < w.byteWidth, ¬ F (a + UInt64.ofNat i)) :
    AgreesOn F (m.writeBE w a v) n :=
  h.writeBytes a (encodeBE w v) (by rwa [encodeBE_length])

end MMIX.Mem
