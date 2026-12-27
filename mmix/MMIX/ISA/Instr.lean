import MMIX.Base.Bits
import MMIX.ISA.Reg

namespace MMIX.ISA

inductive FloatOp where
  | FCMP | FUN | FEQL | FADD | FSUB | FMUL | FCMPE | FUNE
  | FEQLE | FDIV | FREM
  deriving DecidableEq, Repr

inductive RoundOp where
  | FIX | FIXU | FSQRT | FINT
  deriving DecidableEq, Repr

inductive FlotOp where
  | FLOT | FLOTU | SFLOT | SFLOTU
  deriving DecidableEq, Repr

inductive AluOp where
  | MUL | MULU | DIV | DIVU | ADD | ADDU | SUB | SUBU
  | IIADDU | IVADDU | VIIIADDU | XVIADDU | CMP | CMPU | SL | SLU
  | SR | SRU | OR | ORN | NOR | XOR | AND | ANDN
  | NAND | NXOR | BDIF | WDIF | TDIF | ODIF | MUX | SADD
  | MOR | MXOR
  deriving DecidableEq, Repr

inductive MemOp where
  | LDSF | LDHT | CSWAP | LDUNC | LDVTS | STSF | STHT | STUNC
  deriving DecidableEq, Repr

inductive RangeOp where
  | PRELD | PREGO | STCO | SYNCD | PREST | SYNCID
  deriving DecidableEq, Repr

/-- Structurally legal user encodings. Dynamic checks (e.g. SAVE's global
destination and privileged SYNC modes) belong to execution. The unsigned
bit survives even at octa width, where it has no effect on the value. -/
inductive Instr where
  | trap (x y z : UInt8)
  | fp (op : FloatOp) (x y z : Reg)
  | round (op : RoundOp) (x : Reg) (mode : RoundMode) (z : Reg)
  | flot (op : FlotOp) (x : Reg) (mode : RoundMode) (z : OpSrc)
  | alu (op : AluOp) (x y : Reg) (z : OpSrc)
  | neg (unsigned : Bool) (x : Reg) (y : UInt8) (z : OpSrc)
  | branch (probable : Bool) (cond : Cond) (dir : Dir) (x : Reg) (yz : UInt16)
  | select (zero : Bool) (cond : Cond) (x y : Reg) (z : OpSrc)
  | load (width : Width) (unsigned : Bool) (x y : Reg) (z : OpSrc)
  | store (width : Width) (unsigned : Bool) (x y : Reg) (z : OpSrc)
  | mem (op : MemOp) (x y : Reg) (z : OpSrc)
  | range (op : RangeOp) (x : UInt8) (y : Reg) (z : OpSrc)
  | go (x y : Reg) (z : OpSrc)
  | pushgo (x y : Reg) (z : OpSrc)
  | wyde (op : WydeOp) (pos : WydePos) (x : Reg) (yz : UInt16)
  | jmp (dir : Dir) (xyz : BitVec 24)
  | pushj (dir : Dir) (x : Reg) (yz : UInt16)
  | geta (dir : Dir) (x : Reg) (yz : UInt16)
  | put (s : SpecialReg) (z : OpSrc)
  | pop (x : UInt8) (yz : UInt16)
  | resume
  | save (x : Reg)
  | unsave (z : Reg)
  | sync (z : Fin 8)
  | swym (x y z : UInt8)
  | get (x : Reg) (s : SpecialReg)
  | trip (x y z : UInt8)
  deriving DecidableEq, Repr

end MMIX.ISA
