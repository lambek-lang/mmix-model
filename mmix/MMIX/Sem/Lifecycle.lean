import MMIX.Arith.IntArith
import MMIX.ISA.CostTable
import MMIX.Sem.Req

namespace MMIX.Sem
open ISA Arith

inductive Syscall where
  | halt | fopen | fclose | fread | fgets | fgetws
  | fwrite | fputs | fputws | fseek | ftell
  deriving DecidableEq, Repr

namespace Syscall

def code (call : Syscall) : UInt8 := call.ctorIdx.toUInt8

def decode (y : UInt8) : Option Syscall :=
  match y.toNat with
  | 0 => some .halt
  | 1 => some .fopen
  | 2 => some .fclose
  | 3 => some .fread
  | 4 => some .fgets
  | 5 => some .fgetws
  | 6 => some .fwrite
  | 7 => some .fputs
  | 8 => some .fputws
  | 9 => some .fseek
  | 10 => some .ftell
  | _ + 11 => none

@[simp] theorem decode_code (call : Syscall) : decode call.code = some call := by
  cases call <;> rfl

theorem code_of_decode {y : UInt8} {call : Syscall} (h : decode y = some call) :
    call.code = y := by
  unfold decode at h
  split at h <;> cases h <;> apply UInt8.toNat_inj.mp <;> first | assumption | symm; assumption

end Syscall

/-- Execution supplies the decoded call and evaluated operands needed
at retirement, including the operands of a possible arithmetic trip. -/
inductive InstrOutcome where
  | normal (nextPC : UInt64) (events : EventMask) (facts : RetireFacts)
      (tripY : UInt64 := 0) (tripZ : UInt64 := 0)
  | trap (call : Syscall) (fd : UInt8) (loc nextPC tripY tripZ : UInt64)
  | trip (nextPC tripY tripZ : UInt64)
  | resume
  deriving DecidableEq, Repr

def InstrOutcome.cost (out : InstrOutcome) (i : Instr) : Cost :=
  instructionCost i (match out with
    | .normal _ _ facts _ _ => facts
    | .trap .. | .trip .. | .resume => {})

/-- The generator of the free request syntax. -/
def request (q : Req) : StepProg q.Ans := .ask q .ret

def readZ : OpSrc → StepProg UInt64
  | .reg z => request (.readReg z)
  | .imm z => pure z.toUInt64

/-- MMIX-SIM installs X or the third operand first (when present),
then Z, then Y. The caller allocates X only after those reads. -/
def readYZ (y : Reg) (z : OpSrc) : StepProg (UInt64 × UInt64) := do
  let zv ← readZ z
  let yv ← request (.readReg y)
  return (yv, zv)

def relativeTarget (loc : UInt64) (dir : Dir) (bits : Nat) (disp : UInt64) : UInt64 :=
  let offset := match dir with
    | .fwd => disp
    | .bwd => disp - (2^bits : Nat).toUInt64
  loc + 4 * offset

private def alignShift : Width → Nat
  | .byte => 0
  | .wyde => 1
  | .tetra => 2
  | .octa => 3

def alignAddr (w : Width) (addr : UInt64) : UInt64 :=
  let n := alignShift w
  .ofBitVec (addr.toBitVec >>> n <<< n)

theorem alignAddr_eq (w : Width) (addr : UInt64) :
    alignAddr w addr = (addr &&& w.alignMask) := by
  apply UInt64.eq_of_toBitVec_eq
  rw [alignAddr, UInt64.toBitVec_ofBitVec, BitVec.shiftLeft_ushiftRight, UInt64.toBitVec_and]
  congr 1
  cases w <;> decide

theorem alignAddr_of_aligned (w : Width) (a : UInt64) (h : a.toNat % w.byteWidth = 0) :
    alignAddr w a = a := by
  apply UInt64.toNat_inj.mp
  have := a.toNat_lt
  cases w <;> simp [alignAddr, alignShift, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Width.byteWidth] at h ⊢ <;> omega

end MMIX.Sem
