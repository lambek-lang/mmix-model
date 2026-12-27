import MMIX.ISA.Parse
import MMIX.Arith.Ieee

namespace MMIX.Sem
open ISA

/-- The window requests affect registers only. Control flow and rJ are
explicit in the instruction semantics. -/
inductive Req where
  | readReg     (r : Reg)
  | ensureDest  (r : Reg)
  | writeReg    (r : Reg) (v : UInt64)
  | pushWindow  (x : Reg)
  | popWindow   (x : UInt8)
  | getRL
  | getRG
  | shrinkRL    (v : UInt64)
  | setRG       (v : UInt64)
  | readSp      (s : OrdSpecial)
  | writeSp     (s : OrdSpecial) (v : UInt64)
  | readRA
  | readRound
  | writeRA     (v : UInt64)
  | readWareSp  (s : WareSpecial)
  | saveCtx     (x : Reg)
  | unsaveCtx   (z : Reg)
  | fetchTetra  (addr : UInt64)
  | load        (w : Width) (addr : UInt64)
  | store       (w : Width) (addr : UInt64) (val : UInt64)
deriving DecidableEq, Repr

abbrev Req.Ans : Req → Type
  | .readReg _ | .getRL | .getRG | .readSp _ | .readRA | .readWareSp _ | .load _ _ => UInt64
  | .fetchTetra _ => UInt32
  | .readRound => Arith.ActiveRound
  | .ensureDest _ | .writeReg _ _ | .pushWindow _ | .popWindow _
  | .shrinkRL _ | .setRG _ | .writeSp _ _ | .writeRA _ | .saveCtx _ | .unsaveCtx _ | .store _ _ _ => Unit

inductive FaultKind where
  | decode (error : DecodeError)
  | illegalInstruction
  | privilegedInstruction
  | invalidFetch (addr : UInt64)
  | invalidAccess (addr : UInt64)
  | invalidSpecialWrite (r : SpecialReg) (value : UInt64)
  deriving DecidableEq, Repr

inductive UnsupportedKind where
  | stackCapacity
  | unallocatedDest
  | emptyStack
  | stackSegment
  | wareSpecial (r : WareSpecial)
  | contextSave
  | contextRestore
  | trip
  | tripEnables
  | resume
  deriving DecidableEq, Repr

/-- Free syntax for the request container, with two distinct nullary
effects. The answer family keeps both the signature and its trees small. -/
inductive StepProg (α : Type) where
  | ret (a : α)
  | fault (reason : FaultKind)
  | unsupported (reason : UnsupportedKind)
  | ask (q : Req) (k : q.Ans → StepProg α)

namespace StepProg
variable {α β γ : Type}

def bind (p : StepProg α) (f : α → StepProg β) : StepProg β :=
  match p with
  | .ret a => f a
  | .fault e => .fault e
  | .unsupported e => .unsupported e
  | .ask q k => .ask q (fun a => bind (k a) f)

instance : Monad StepProg where
  pure := ret
  bind := bind

@[simp] theorem bind_ret (p : StepProg α) : p.bind ret = p := by
  induction p with
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | _ => rfl

@[simp] theorem ret_bind (a : α) (f : α → StepProg β) : (ret a).bind f = f a := rfl

theorem bind_assoc (p : StepProg α) (f : α → StepProg β) (g : β → StepProg γ) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | _ => rfl

/-- Catamorphism into an arbitrary algebra. In particular the carrier can
be a function from machine state, or a predicate transformer. -/
def fold (r : α → β) (fault : FaultKind → β) (unsupported : UnsupportedKind → β)
    (ask : (q : Req) → (q.Ans → β) → β) : StepProg α → β
  | .ret a => r a
  | .fault e => fault e
  | .unsupported e => unsupported e
  | .ask q k => ask q (fun a => fold r fault unsupported ask (k a))

variable (r : α → β) (f : FaultKind → β) (u : UnsupportedKind → β)
  (h : (q : Req) → (q.Ans → β) → β)

@[simp] theorem fold_ret (a : α) : fold r f u h (.ret a) = r a := rfl

@[simp] theorem fold_ask (q : Req) (k : q.Ans → StepProg α) :
    fold r f u h (.ask q k) = h q (fun a => fold r f u h (k a)) := rfl

@[simp] theorem fold_fault (e : FaultKind) : fold r f u h (.fault e) = f e := rfl

@[simp] theorem fold_unsupported (e : UnsupportedKind) :
    fold r f u h (.unsupported e) = u e := rfl

theorem fold_bind (p : StepProg γ) (k : γ → StepProg α) :
    fold r f u h (p.bind k) = fold (fun a => fold r f u h (k a)) f u h p := by
  induction p with
  | ask q _ ih => exact congrArg (h q) (funext ih)
  | _ => rfl

/-- Uniqueness of the catamorphism: `StepProg` is the initial algebra
of the request container with two nullary effect constructors. -/
theorem fold_unique (g : StepProg α → β)
    (hr : ∀ a, g (.ret a) = r a)
    (hf : ∀ e, g (.fault e) = f e)
    (hu : ∀ e, g (.unsupported e) = u e)
    (ha : ∀ q k, g (.ask q k) = h q (fun a => g (k a))) :
    ∀ p, g p = fold r f u h p := by
  intro p
  induction p with
  | ret a => exact hr a
  | fault e => exact hf e
  | unsupported e => exact hu e
  | ask q k ih => rw [ha, fold_ask]; exact congrArg (h q) (funext ih)

end StepProg
end MMIX.Sem
