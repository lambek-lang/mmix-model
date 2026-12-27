import MMIX.Base.Cost
import MMIX.ISA.Instr

namespace MMIX.ISA

structure RetireFacts where
  branchTaken : Bool := false
  deriving DecidableEq, Repr

/-- MMIX-SIM info[256] lists mems before oops. Cost stores (υ, μ).
Defining cost directly on parsed instructions avoids 256-way opcode
case splits. Only an incorrect branch prediction adds two υ. -/
def instructionCost (i : Instr) (facts : RetireFacts := {}) : Cost :=
  match i with
  | .trap .. | .resume | .trip .. => ⟨5, 0⟩
  | .fp op .. => match op with
    | .FCMP | .FUN | .FEQL | .FUNE => ⟨1, 0⟩
    | .FADD | .FSUB | .FMUL | .FCMPE | .FEQLE | .FREM => ⟨4, 0⟩
    | .FDIV => ⟨40, 0⟩
  | .round op .. => match op with
    | .FIX | .FIXU | .FINT => ⟨4, 0⟩
    | .FSQRT => ⟨40, 0⟩
  | .flot .. => ⟨4, 0⟩
  | .alu op .. => match op with
    | .MUL | .MULU => ⟨10, 0⟩
    | .DIV | .DIVU => ⟨60, 0⟩
    | .ADD | .ADDU | .SUB | .SUBU | .IIADDU | .IVADDU | .VIIIADDU | .XVIADDU
    | .CMP | .CMPU | .SL | .SLU | .SR | .SRU
    | .OR | .ORN | .NOR | .XOR | .AND | .ANDN | .NAND | .NXOR
    | .BDIF | .WDIF | .TDIF | .ODIF | .MUX | .SADD | .MOR | .MXOR => ⟨1, 0⟩
  | .neg .. | .select .. | .wyde .. | .jmp .. | .pushj .. | .geta ..
  | .put .. | .sync .. | .swym .. | .get .. => ⟨1, 0⟩
  | .branch prob .. => if prob == facts.branchTaken then ⟨1, 0⟩ else ⟨3, 0⟩
  | .load .. | .store .. => ⟨1, 1⟩
  | .mem op .. => match op with
    | .LDSF | .LDHT | .LDUNC | .STSF | .STHT | .STUNC => ⟨1, 1⟩
    | .CSWAP => ⟨2, 2⟩
    | .LDVTS => ⟨1, 0⟩
  | .range op .. => match op with
    | .STCO => ⟨1, 1⟩
    | .PRELD | .PREGO | .SYNCD | .PREST | .SYNCID => ⟨1, 0⟩
  | .go .. | .pushgo .. | .pop .. => ⟨3, 0⟩
  | .save .. | .unsave .. => ⟨1, 20⟩

end MMIX.ISA
