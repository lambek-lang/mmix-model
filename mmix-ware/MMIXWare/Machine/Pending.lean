import MMIX.ISA.CodecLemmas
import MMIX.Sem.Exec

namespace MMIXWare
open MMIX ISA Sem Arith

/-- Parsed CONT-eligible operation. Validated once at `RESUME` rather
than by a raw hex mask or mutating the instruction word before parsing. -/
inductive ContOp where
  | trap (x y z : UInt8)
  | fp (op : FloatOp) (x : Reg)
  | round (op : RoundOp) (x : Reg)
  | flot (op : FlotOp) (x : Reg)
  | alu (op : AluOp) (x : Reg)
  | neg (unsigned : Bool) (x : Reg)
  | select (cond : Cond) (x : Reg)
  | wyde (op : WydeOp) (x : Reg)
  deriving DecidableEq, Repr

/-- CONT takes its operands (including the rounding mode) from rY and
rZ. Only TRAP needs the original Y and Z fields. -/
def ContOp.ofWord (w : InstrWord) : Option ContOp :=
  match classifyOp w.op with
  | .trap => some (.trap w.x w.y w.z)
  | .fp op => some (.fp op ⟨w.x⟩)
  | .round op => some (.round op ⟨w.x⟩)
  | .flot op _ => some (.flot op ⟨w.x⟩)
  | .alu op _ => some (.alu op ⟨w.x⟩)
  | .neg u _ => some (.neg u ⟨w.x⟩)
  | .select _ c _ => some (.select c ⟨w.x⟩)
  | .wyde op _ => some (.wyde op ⟨w.x⟩)
  | .branch .. | .load .. | .store .. | .mem .. | .range ..
  | .go .. | .pushgo .. | .jmp .. | .pushj .. | .geta ..
  | .put .. | .pop | .resume | .save | .unsave | .sync
  | .swym | .get | .trip => none

/-- Representative instruction for querying `instructionCost`. -/
def ContOp.toInstr : ContOp → Instr
  | .trap x y z => .trap x y z
  | .fp op x => .fp op x x x
  | .round op x => .round op x .current x
  | .flot op x => .flot op x .current (.reg x)
  | .alu op x => .alu op x x (.reg x)
  | .neg u x => .neg u x 0 (.reg x)
  | .select c x => .select false c x x (.reg x)
  | .wyde op x => .wyde op .L x 0

/-- Forgetting operands and modifiers discarded by CONT preserves cost. -/
theorem ContOp.cost_eq {i : Instr} {cop : ContOp}
    (h : ContOp.ofWord (encodeInstr i) = some cop) (facts : RetireFacts) :
    instructionCost cop.toInstr facts = instructionCost i facts := by
  cases i <;> simp only [encodeInstr, ofWord, classifyOp_encodeOp] at h <;> cases h <;> rfl

inductive InjectedKind where
  | again
  | continue_ (op : ContOp) (y z : UInt64)
  | set (dest : Reg) (value : UInt64) (events : EventMask)
  deriving DecidableEq, Repr

/-- A single instruction supplied by RESUME. The PC still points at rW. -/
structure Injected where
  raw : UInt32
  kind : InjectedKind
  deriving DecidableEq, Repr

/-- MMIX-SIM §126. CONT and SET share the allocated-destination check.
All three forms prohibit recursively injecting RESUME. -/
def Injected.prepare (rx ry rz : UInt64) (l g : Nat) : Except FaultKind (Option Injected) :=
  if rx ≥ 2^63 then .ok none
  else
    let raw := rx.toUInt32
    let w := decodeWord raw
    let x := w.x.toNat
    let rop := rx >>> 56
    if w.op == Opcode.RESUME then .error .illegalInstruction
    else if rop = 0 then .ok (some ⟨raw, .again⟩)
    else if l ≤ x ∧ x < g then .error .illegalInstruction
    else if rop = 1 then
      match ContOp.ofWord w with
      | some cop => .ok (some ⟨raw, .continue_ cop ry rz⟩)
      | none => .error .illegalInstruction
    -- g[rX].h & 0xff00 becomes the low event byte after exc >> 8.
    else if rop = 2 then .ok (some ⟨raw, .set ⟨w.x⟩ rz ⟨(rx >>> 40).toUInt8⟩⟩)
    else .error .illegalInstruction

/-- CONT skips operand acquisition and runs the shared `Exec` core
directly on the injected `(y, z)` values (with third operand `b = 0`). -/
def continueInstr (pc : UInt64) (cop : ContOp) (y z : UInt64) :
    StepProg (Cost × InstrOutcome) := do
  let rounded := fun (x : Reg) f =>
    match RoundMode.ofUInt64? y with
    | none => StepProg.fault .illegalInstruction
    | some mode => Exec.roundedValue pc x mode z f
  let out ← match cop with
    | .trap x ty tz => execInstr (pc - 4) (.trap x ty tz)
    | .fp op x => Exec.floatValues pc op x y z 0
    | .round op x => rounded x (Exec.roundFn op)
    | .flot op x => rounded x (Exec.flotFn op)
    | .alu op x => Exec.aluValues pc op x y z 0
    | .neg u x => Exec.aluValues pc (if u then .SUBU else .SUB) x y z 0
    | .select c x => Exec.selectValues pc c x y z 0
    | .wyde op x => Exec.wydeValues pc op x y z
  return (out.cost cop.toInstr, out)

end MMIXWare
