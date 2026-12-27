import MMIX.Sem.Syscall
import MMIX.Sem.Exec
import MMIX.Logic.Wp

namespace MMIX.Sem
open ISA Logic

namespace Arch

def update (s : ArchState) : Except UnsupportedKind ArchRegs → Outcome ArchState Unit
  | .error e => .unsupported e s
  | .ok regs => .ok () { s with regs }

def evalReq : (q : Req) → ArchState → Outcome ArchState q.Ans
  | .readReg x, s => .ok (s.regs.readReg x) s
  | .ensureDest x, s => update s (s.regs.ensureDest x)
  | .writeReg x v, s => update s (s.regs.writeReg x v)
  | .pushWindow x, s => update s (s.regs.pushWindow x)
  | .popWindow x, s => update s (s.regs.popWindow x)
  | .getRL, s => .ok s.regs.locals.length.toUInt64 s
  | .getRG, s => .ok s.regs.rG.val.toUInt64 s
  | .shrinkRL v, s => .ok () { s with regs := s.regs.shrinkRL v }
  | .setRG v, s => match s.regs.setRG v with
    | some regs => .ok () { s with regs }
    | none => .fault (.invalidSpecialWrite .rG v) s
  | .readSp k, s => .ok (s.ordSp.get k) s
  | .writeSp k v, s => .ok () { s with ordSp := s.ordSp.set k v }
  | .readRound, s => .ok s.rA.round s
  | .readRA, s => .ok s.rA.toUInt64 s
  | .writeRA v, s => match Arith.WareStatus.ofUInt64? v with
    | none => .fault (.invalidSpecialWrite .rA v) s
    | some st =>
      if st.enables.bits ≠ 0 then .unsupported .tripEnables s
      else .ok () { s with rA := ⟨st.round, st.sticky⟩ }
  | .readWareSp k, s => .unsupported (.wareSpecial k) s
  | .saveCtx _, s => .unsupported .contextSave s
  | .unsaveCtx _, s => .unsupported .contextRestore s
  | .fetchTetra a, s =>
    if a ≥ 0x2000000000000000 then .fault (.invalidFetch a) s
    else .ok (s.mem.readBE .tetra (alignAddr .tetra a)).toUInt32 s
  | .load w a, s =>
    if a ≥ userLimit then .fault (.invalidAccess a) s
    else if a.toNat + w.byteWidth > stackBase.toNat then .unsupported .stackSegment s
    else .ok (s.mem.readBE w a) s
  | .store w a v, s =>
    if a ≥ userLimit then .fault (.invalidAccess a) s
    else if a.toNat + w.byteWidth > stackBase.toNat then .unsupported .stackSegment s
    else .ok () { s with mem := s.mem.writeBE w a v }

def reply (s : ArchState) (cost : Cost) (result : Int64) : Completion ArchState :=
  let v := result.toUInt64
  ⟨{ s with ordSp := s.ordSp.set .rBB v, regs := s.regs.putGlobal 255 v }, cost⟩

def receive (s : ArchState) (cost : Cost) (a : UInt64) (n : Nat)
    (bs : List UInt8) (v : Int64) : Completion ArchState :=
  reply { s with mem := s.mem.writeBytes a (bs.take n) } cost v

def pairedPair (s : ArchState) (b : UInt64)
    (k : UInt64 → UInt64 → Boundary ArchState) : Boundary ArchState :=
  let p := alignAddr .tetra b
  if fitsBuffer p 16 then
    if p.toNat + 16 ≤ stackBase.toNat then
      k (s.mem.readBE .octa p) (s.mem.readBE .octa (p+8))
    else .unsupported .stackSegment
  else .fault (.invalidAccess b) s

def checkBuf (s : ArchState) (user : Bool) (a : UInt64) (n : Nat) (k : Boundary ArchState) :
    Boundary ArchState :=
  if bufferValid user a n then
    if a.toNat + n ≤ stackBase.toNat then k else .unsupported .stackSegment
  else .fault (.invalidAccess a) s

def syscallAlgebra : SyscallAlgebra ArchState where
  readReg255 s := s.regs.readReg ⟨255⟩
  setHaltBB s v := { s with ordSp := s.ordSp.set .rBB v }
  haltWarning _ _ _ := .unsupported .trip
  reply := reply
  receive := receive
  readPair := pairedPair
  checkBuf := checkBuf
  readBuf s := readBounded s.mem stackBase
  scanStr s := scanBounded s s.mem stackBase (.unsupported .stackSegment)

def invoke (s : ArchState) (cost : Cost) (call : Syscall) (loc : UInt64) (fd : UInt8) :
    Boundary ArchState :=
  invokeSyscall syscallAlgebra s cost call loc fd (s.regs.readReg ⟨255⟩)

end Arch

def archAlgebra : Algebra ArchState := ⟨Arch.evalReq⟩

def runArch {α : Type} (p : StepProg α) := runProg archAlgebra p

def handleTrapArch (s : ArchState) (call : Syscall) (fd : UInt8)
    (loc nextPC tripY tripZ : UInt64) (cost : Cost) : Boundary ArchState :=
  let sp := trapSpecials s.ordSp call fd nextPC tripY tripZ
  Arch.invoke { s with pc := nextPC, ordSp := sp } cost call loc fd

/-- Retire one decoded instruction, including the trap boundary. -/
def Arch.retire (t : ArchState) (cost : Cost) (out : InstrOutcome) : Boundary ArchState :=
  match out with
  | .normal pc ev _ _ _ => .next { t with pc, rA := t.rA.logEvents ev } cost
  | .trap call fd loc pc y z => handleTrapArch t call fd loc pc y z cost
  | .trip .. => .unsupported .trip
  | .resume => .unsupported .resume

def archStep (s : ArchState) : Boundary ArchState :=
  match runArch (fetchAndExec s.pc) s with
  | .fault e t => .fault e t
  | .unsupported e _ => .unsupported e
  | .ok (cost, out) t => Arch.retire t cost out

end MMIX.Sem
