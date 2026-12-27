import MMIXWare.Trap.IoHandler

namespace MMIXWare
open MMIX ISA Sem Logic

def updateRing (s : WareState) (p : Ring × Mem) : Outcome WareState Unit :=
  .ok () { s with ring := p.1, mem := p.2 }

def evalReq : (q : Req) → WareState → Outcome WareState q.Ans
  | .readReg x, s => .ok (s.ring.readReg x) s
  | .ensureDest x, s => updateRing s (s.ring.ensureDest s.mem x)
  | .writeReg x v, s => .ok () { s with ring := s.ring.writeReg x v }
  | .pushWindow x, s => updateRing s (s.ring.pushWindow s.mem x)
  | .popWindow x, s => .ok () { s with ring := s.ring.popWindow s.mem x }
  | .getRL, s => .ok s.ring.rL.toUInt64 s
  | .getRG, s => .ok s.ring.rG.toUInt64 s
  | .shrinkRL v, s => .ok () { s with ring := s.ring.shrinkRL v }
  | .setRG v, s => match s.ring.setRG v with
    | some ring => .ok () { s with ring }
    | none => .fault (.invalidSpecialWrite .rG v) s
  | .readSp k, s => .ok (s.ordSp.get k) s
  | .writeSp k v, s => .ok () { s with ordSp := s.ordSp.set k v }
  | .readRound, s => .ok s.curRound s
  | .readRA, s => .ok s.rA.toUInt64 s
  | .writeRA v, s => match Arith.WareStatus.ofUInt64? v with
    | none => .fault (.invalidSpecialWrite .rA v) s
    | some st => .ok () { s with rA := st, curRound := st.round }
  | .readWareSp k, s => .ok (s.readWareSp k) s
  | .saveCtx x, s => updateRing s (s.ring.saveCtx s.mem s.ordSp s.rA x)
  | .unsaveCtx z, s =>
    let (ring, ordSp, rA) := s.ring.unsaveCtx s.mem s.ordSp (s.ring.readReg z)
    .ok () { s with ring, ordSp, rA }
  | .fetchTetra a, s =>
    if a ≥ 0x2000000000000000 then .fault (.invalidFetch a) s
    else .ok (s.mem.readBE .tetra (alignAddr .tetra a)).toUInt32 s
  | .load w a, s =>
    if a ≥ userLimit then .fault (.invalidAccess a) s
    else .ok (s.mem.readBE w a) s
  | .store w a v, s =>
    if a ≥ userLimit then .fault (.invalidAccess a) s
    else .ok () { s with mem := s.mem.writeBE w a v }

def wareAlgebra : Algebra WareState := ⟨evalReq⟩

def runWare {α : Type} (p : StepProg α) := runProg wareAlgebra p

/-- User programs cannot change the usage filter. Knuth's sclock is
separate from rC, which retains its initial value. -/
def retire (s : WareState) (cost : Cost) : WareState :=
  let w := s.wareSp
  { s with wareSp := { w with rI := w.rI - cost.υ.toUInt64, rU := (w.rU+1) % (2^47) } }

open Arith

def WareState.loc (s : WareState) : UInt64 :=
  if s.pending.isSome then s.pc - 4 else s.pc

def WareState.raw (s : WareState) : UInt32 :=
  match s.pending with
  | none => (s.mem.readBE .tetra (alignAddr .tetra s.pc)).toUInt32
  | some inj => inj.raw

/-- Dispatch a taken trip using the operands already produced by `Exec`
and the pre-step raw tetra (preserving self-modifying store behavior). -/
private def dispatch (s t : WareState) (pc vector y z : UInt64) : WareState :=
  let sp := (t.ordSp.set .rW pc).set .rX (2^63 + s.raw.toUInt64)
  let sp := ((sp.set .rY y).set .rZ z).set .rB (t.ring.readReg ⟨255⟩)
  { t with pc := vector, ordSp := sp, ring := t.ring.writeReg ⟨255⟩ (t.ordSp.get .rJ) }

private def priority (enables ev : EventMask) : Option (UInt64 × EventMask) :=
  [((0x10 : UInt64), EventMask.D), (0x20, .V), (0x30, .W), (0x40, .I),
   (0x50, .O), (0x60, .U), (0x70, .Z), (0x80, .X)].find? fun (_, e) =>
     enables.has e && ev.has e

def arithmetic (s t : WareState) (pc : UInt64) (ev : EventMask) (y z : UInt64) : WareState :=
  if t.rA.enables.bits = 0 ∨ ev.bits = 0 then
    { t with pc, rA := t.rA.logEventsNoTrip ev }
  else
    let ev := if ev.has .U && !ev.has .X && !t.rA.enables.has .U then ev.erase .U else ev
    match priority t.rA.enables ev with
    | none => { t with pc, rA := { t.rA with sticky := t.rA.sticky.union ev } }
    | some (vector, e) =>
      -- Suppression precedes selection. Removing X must not make an
      -- inexact underflow look exact when logging the remaining events.
      let ra := { t.rA with sticky := t.rA.sticky.union (ev.erase e) }
      dispatch s {t with rA := ra} pc vector y z

def resume (t : WareState) (cost : Cost) : Boundary WareState :=
  let sp := t.ordSp.get
  match Injected.prepare (sp .rX) (sp .rY) (sp .rZ) t.ring.rL t.ring.rG with
  | .error e => .fault e t
  | .ok pending => .next {t with pc := sp .rW, pending} cost

private def inject (s : WareState) (inj : Injected) : StepProg (Cost × InstrOutcome) := do
  if s.loc ≥ 0x2000000000000000 then .fault .privilegedInstruction
  else
    match inj.kind with
    | .again =>
      match parseInstr (decodeWord inj.raw) with
      | .error _ => .fault .illegalInstruction
      | .ok i =>
        let out ← execInstr s.loc i
        return (out.cost i, out)
    | .continue_ cop y z => continueInstr s.pc cop y z
    | .set dest v ev => return (⟨1, 0⟩, ← Exec.writeX s.pc dest v ev v 0)

def execute (s : WareState) : Outcome WareState (Cost × InstrOutcome) :=
  match s.pending with
  | none => runWare (fetchAndExec s.pc) s
  | some inj => runWare (inject s inj) {s with pending := none}

def finishTrap (s t : WareState) (call : Syscall) (fd : UInt8)
    (loc pc tripY tripZ : UInt64) (cost : Cost) : Boundary WareState :=
  match s.pending with
  | none => handleTrap t call fd loc pc tripY tripZ cost
  | some inj =>
    match inj.kind with
    | .continue_ _ a b =>
      let sp := (t.ordSp.set .rWW pc).set .rXX (2^63 + inj.raw.toUInt64)
      invokeWith {t with pc, ordSp := (sp.set .rYY a).set .rZZ b} cost call loc fd 0
    | .again | .set .. => handleTrap t call fd loc pc tripY tripZ cost

def wareStep (s : WareState) : Boundary WareState :=
  match execute s with
  | .fault e t => .fault e t
  | .unsupported e _ => .unsupported e
  | .ok (cost, out) t =>
    let t := retire t cost
    match out with
    | .normal pc ev _ y z => .next (arithmetic s t pc ev y z) cost
    | .trap call fd loc pc y z => finishTrap s t call fd loc pc y z cost
    | .trip pc y z => .next (dispatch s t pc 0 y z) cost
    | .resume => resume t cost

end MMIXWare
