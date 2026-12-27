import MMIX.Base.Cost
import MMIX.Sem.Req

namespace MMIX.Logic
open Sem

/-- External arguments of the ten MMIXware calls. The machine resolves
addresses and retains the destination of a read in its continuation.
String arguments exclude the terminator. Sizes count elements (wydes for
Fgetws), including space for the terminator on line input. Mode is the
full octa so the world can implement Fopen's invalid-mode side effect.
Negative Fseek offsets are relative to EOF, with -1 denoting EOF itself. -/
inductive IoReq where
  | fopen (handle : UInt8) (name : List UInt8) (mode : UInt64)
  | fclose (handle : UInt8)
  | fread (handle : UInt8) (size : UInt64)
  | fgets (handle : UInt8) (size : UInt64)
  | fgetws (handle : UInt8) (size : UInt64)
  | fwrite (handle : UInt8) (bytes : List UInt8)
  | fputs (handle : UInt8) (bytes : List UInt8)
  | fputws (handle : UInt8) (wydes : List UInt16)
  | fseek (handle : UInt8) (offset : Int64)
  | ftell (handle : UInt8)
  deriving DecidableEq, Repr

/-- MMIX-IO returns a signed octa. Input also carries the data deposited
in memory, including any terminator written by Fgets/Fgetws (even a
partial line can have been stored before an error).
* Fread returns n - size, or -1 - size on error.
* Fwrite returns minus the remaining size (zero on success). MMIX-IO
  decrements size by the attempted chunk before testing for failure.
* Line and string operations count bytes or wydes excluding the terminator.
* Ftell returns a byte offset. Fopen, Fclose and Fseek return zero.
  All except Fread and Fwrite report errors as -1. -/
abbrev IoReq.Reply : IoReq → Type
  | .fread .. | .fgets .. => List UInt8 × Int64
  | .fgetws .. => List UInt16 × Int64
  | .fopen .. | .fclose .. | .fwrite .. | .fputs .. | .fputws .. | .fseek .. | .ftell .. => Int64

inductive IoEvent where
  | io (q : IoReq) (r : q.Reply)
  | halt (code : UInt64)

structure Completion (S : Type) where
  state : S
  cost : Cost

inductive Boundary (S : Type) where
  | next (s : S) (cost : Cost)
  | halt (code : UInt64) (s : S) (cost : Cost)
  | io (q : IoReq) (k : q.Reply → Completion S)
  | fault (reason : FaultKind) (s : S)
  | unsupported (reason : UnsupportedKind)

/-- The environment owns the file handles and specifies admissible replies. -/
structure World (ω : Type) where
  step : ω → (q : IoReq) → q.Reply → ω → Prop

/-- The shared request index identifies the two reply types definitionally.
Only an unsupported source boundary can refine an arbitrary target. -/
inductive BoundaryRel {S₁ S₂ : Type} (R : S₁ → S₂ → Prop) :
    Boundary S₁ → Boundary S₂ → Prop where
  | next {a b δ} : R a b → BoundaryRel R (.next a δ) (.next b δ)
  | halt {code a b δ} : R a b → BoundaryRel R (.halt code a δ) (.halt code b δ)
  | io {q : IoReq} {k₁ : q.Reply → Completion S₁} {k₂ : q.Reply → Completion S₂} :
      (∀ r, R (k₁ r).state (k₂ r).state ∧ (k₁ r).cost = (k₂ r).cost) →
      BoundaryRel R (.io q k₁) (.io q k₂)
  | fault {e a b} : BoundaryRel R (.fault e a) (.fault e b)
  | unsupported {e t} : BoundaryRel R (.unsupported e) t

end MMIX.Logic
