import MMIX.Sem.ArchState
import MMIX.Sem.Lifecycle
import MMIX.Logic.World

namespace MMIX.Sem
open Logic

def fitsBuffer (a : UInt64) (size : Nat) : Bool :=
  decide (a.toNat + size ≤ userLimit.toNat)

/-- The simulator addresses the two argument octas via mem_find,
which discards the low two address bits. -/
def argPair (m : Mem) (b : UInt64) : Option (UInt64 × UInt64) :=
  let a := alignAddr .tetra b
  if fitsBuffer a 16 then some (m.readBE .octa a, m.readBE .octa (a+8)) else none

def scan (m : Mem) (w : Width) (a : UInt64) (acc : List UInt64) :
    Nat → Option (List UInt64)
  | 0 => none
  | n+1 =>
    let v := m.readBE w a
    if v = 0 then some acc.reverse else scan m w (a+w.byteWidth.toUInt64) (v::acc) n

def readBuffer (m : Mem) (a : UInt64) (acc : List UInt8) : Nat → List UInt8
  | 0 => acc.reverse
  | n+1 => readBuffer m (a+1) (m.get a :: acc) n

/-- Fread and Fwrite require a user pointer even when the length is zero. -/
def fitsUserBuffer (a : UInt64) (size : Nat) : Bool :=
  a < userLimit && fitsBuffer a size

def trapSpecials (sp : OrdSpecials) (call : Syscall) (fd : UInt8) (nextPC y z : UInt64) : OrdSpecials :=
  let raw := call.code.toUInt64 * 256 + fd.toUInt64
  (((sp.set .rWW nextPC).set .rXX (2^63 + raw)).set .rYY y).set .rZZ z

def bufferValid (user : Bool) (a : UInt64) (n : Nat) : Bool :=
  if user then fitsUserBuffer a n else fitsBuffer a n

/-- The boundary argument of checkBuf is strict. Do not traverse an
out-of-range Fwrite payload while constructing that argument. -/
def readBounded (m : Mem) (limit a : UInt64) (n : Nat) : List UInt8 :=
  if a.toNat + n ≤ limit.toNat then readBuffer m a [] n else []

def scanBounded {S : Type} (s : S) (m : Mem) (limit : UInt64) (onEnd : Boundary S)
    (w : Width) (p errAddr : UInt64) (k : List UInt64 → Boundary S) : Boundary S :=
  if p ≥ userLimit then .fault (.invalidAccess errAddr) s
  else match scan m w p [] ((limit.toNat - p.toNat) / w.byteWidth) with
    | some vs => k vs
    | none => onEnd

structure SyscallAlgebra (S : Type) where
  readReg255  : S → UInt64
  setHaltBB   : S → UInt64 → S
  haltWarning : S → UInt64 → Cost → Boundary S
  reply       : S → Cost → Int64 → Completion S
  receive     : S → Cost → UInt64 → Nat → List UInt8 → Int64 → Completion S
  readPair    : S → UInt64 → (UInt64 → UInt64 → Boundary S) → Boundary S
  checkBuf    : S → Bool → UInt64 → Nat → Boundary S → Boundary S
  readBuf     : S → UInt64 → Nat → List UInt8
  scanStr     : S → Width → UInt64 → UInt64 → (List UInt64 → Boundary S) → Boundary S

/-- A resumed TRAP may supply a different argument b. Halt always uses $255. -/
def invokeSyscall {S : Type} (A : SyscallAlgebra S) (s : S) (cost : Cost)
    (call : Syscall) (loc : UInt64) (fd : UInt8) (b : UInt64) : Boundary S :=
  match call with
  | .halt =>
    let code := A.readReg255 s
    if fd = 0 then .halt code (A.setHaltBB s code) cost
    else if fd = 1 ∧ loc < 0x90 then A.haltWarning (A.setHaltBB s code) loc cost
    else .fault .privilegedInstruction s
  | .fopen => A.readPair s b fun a mode =>
    A.scanStr s .byte a a fun bs =>
      .io (.fopen fd (bs.map UInt64.toUInt8) mode) (A.reply s cost)
  | .fclose => .io (.fclose fd) (A.reply s cost)
  | .fread => A.readPair s b fun a n =>
    A.checkBuf s true a n.toNat <|
      .io (.fread fd n) fun r => A.receive s cost a n.toNat r.1 r.2
  | .fgets => A.readPair s b fun a n =>
    A.checkBuf s false a n.toNat <|
      .io (.fgets fd n) fun r => A.receive s cost a n.toNat r.1 r.2
  | .fgetws => A.readPair s b fun a n =>
    let p := alignAddr .wyde a
    A.checkBuf s false p (2 * n.toNat) <|
      .io (.fgetws fd n) fun r =>
        A.receive s cost p (2 * n.toNat) (r.1.flatMap fun w => encodeBE .wyde w.toUInt64) r.2
  | .fwrite => A.readPair s b fun a n =>
    A.checkBuf s true a n.toNat <|
      .io (.fwrite fd (A.readBuf s a n.toNat)) (A.reply s cost)
  | .fputs => A.scanStr s .byte b b fun bs =>
    .io (.fputs fd (bs.map UInt64.toUInt8)) (A.reply s cost)
  | .fputws => A.scanStr s .wyde (alignAddr .wyde b) b fun ws =>
    .io (.fputws fd (ws.map UInt64.toUInt16)) (A.reply s cost)
  | .fseek => .io (.fseek fd b.toInt64) (A.reply s cost)
  | .ftell => .io (.ftell fd) (A.reply s cost)

variable {S₁ S₂ : Type}

def CompletionRel (R : S₁ → S₂ → Prop) (x : Completion S₁) (y : Completion S₂) : Prop :=
  R x.state y.state ∧ x.cost = y.cost

/-- The buffer law grants read agreement and preservation by receive
only inside the checked continuation, independently of the memory layout. -/
structure SyscallAlgebraSim (R : S₁ → S₂ → Prop)
    (A₁ : SyscallAlgebra S₁) (A₂ : SyscallAlgebra S₂) : Prop where
  readReg255 : ∀ {s : S₁} {t : S₂}, R s t → A₁.readReg255 s = A₂.readReg255 t
  setHaltBB : ∀ {s : S₁} {t : S₂}, R s t → ∀ v, R (A₁.setHaltBB s v) (A₂.setHaltBB t v)
  haltWarning : ∀ {s : S₁} {t : S₂}, R s t → ∀ loc c,
    BoundaryRel R (A₁.haltWarning s loc c) (A₂.haltWarning t loc c)
  reply : ∀ {s : S₁} {t : S₂}, R s t → ∀ c v, CompletionRel R (A₁.reply s c v) (A₂.reply t c v)
  readPair : ∀ {s : S₁} {t : S₂}, R s t → ∀ b
    (k : UInt64 → UInt64 → Boundary S₁) (l : UInt64 → UInt64 → Boundary S₂),
    (∀ a n, BoundaryRel R (k a n) (l a n)) →
    BoundaryRel R (A₁.readPair s b k) (A₂.readPair t b l)
  checkBuf : ∀ {s : S₁} {t : S₂}, R s t → ∀ user a n x y,
    (A₁.readBuf s a n = A₂.readBuf t a n →
      (∀ c bs v, CompletionRel R (A₁.receive s c a n bs v) (A₂.receive t c a n bs v)) →
      BoundaryRel R x y) →
    BoundaryRel R (A₁.checkBuf s user a n x) (A₂.checkBuf t user a n y)
  scanStr : ∀ {s : S₁} {t : S₂}, R s t → ∀ w p errAddr
    (k : List UInt64 → Boundary S₁) (l : List UInt64 → Boundary S₂),
    (∀ vs, BoundaryRel R (k vs) (l vs)) →
    BoundaryRel R (A₁.scanStr s w p errAddr k) (A₂.scanStr t w p errAddr l)

theorem invokeSyscall_refines {R : S₁ → S₂ → Prop} {A₁ : SyscallAlgebra S₁} {A₂ : SyscallAlgebra S₂}
    (sim : SyscallAlgebraSim R A₁ A₂) {s : S₁} {t : S₂} (h : R s t)
    (cost : Cost) (call : Syscall) (loc : UInt64) (fd : UInt8) (b : UInt64) :
    BoundaryRel R (invokeSyscall A₁ s cost call loc fd b) (invokeSyscall A₂ t cost call loc fd b) := by
  cases call <;> simp only [invokeSyscall]
  case halt =>
    rw [sim.readReg255 h]
    split
    · exact .halt (sim.setHaltBB h _)
    · split
      · exact sim.haltWarning (sim.setHaltBB h _) loc cost
      · exact .fault
  case fread | fgets | fgetws | fwrite =>
    apply sim.readPair h
    intro a n
    apply sim.checkBuf h
    intro bytes recv
    first
    | rw [bytes]; exact .io (sim.reply h cost)
    | exact .io fun r => recv cost _ r.2
  case fopen | fputs | fputws =>
    try (apply sim.readPair h; intro a mode)
    apply sim.scanStr h
    exact fun _ => .io (sim.reply h cost)
  all_goals exact .io (sim.reply h cost)

end MMIX.Sem
