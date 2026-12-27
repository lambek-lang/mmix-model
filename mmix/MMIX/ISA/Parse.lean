import MMIX.ISA.Instr
import MMIX.ISA.InstrWord

namespace MMIX.ISA

inductive DecodeError where
  | rounding (y : UInt8)
  | special (index : UInt8)
  | reserved (op : Opcode)
  deriving DecidableEq, Repr

namespace Codec

def rounded (y : UInt8) (k : RoundMode → Instr) : Except DecodeError Instr :=
  match RoundMode.ofUInt8? y with
  | some mode => .ok (k mode)
  | none => .error (.rounding y)

def special (op : Opcode) (y b : UInt8) (k : SpecialReg → Instr) :
    Except DecodeError Instr :=
  if y = 0 then
    match SpecialReg.ofUInt8? b with
    | some r => .ok (k r)
    | none => .error (.special b)
  else .error (.reserved op)

def opSrc (imm : Bool) (z : UInt8) : OpSrc :=
  if imm then .imm z else .reg ⟨z⟩

def srcImm : OpSrc → Bool
  | .reg _ => false
  | .imm _ => true

def srcByte : OpSrc → UInt8
  | .reg r => r.idx
  | .imm v => v

def dirOf (odd : Nat) : Dir := if odd = 0 then .fwd else .bwd
def dirBit : Dir → Nat | .fwd => 0 | .bwd => 1

def condOf : Nat → Cond
  | 0 => .N | 1 => .Z | 2 => .P | 3 => .OD
  | 4 => .NN | 5 => .NZ | 6 => .NP | _ => .EV

def condCode : Cond → Nat
  | .N => 0 | .Z => 1 | .P => 2 | .OD => 3
  | .NN => 4 | .NZ => 5 | .NP => 6 | .EV => 7

def widthOf : Nat → Width
  | 0 => .byte | 1 => .wyde | 2 => .tetra | _ => .octa

def widthCode : Width → Nat
  | .byte => 0 | .wyde => 1 | .tetra => 2 | .octa => 3

def wydeOpOf : Nat → WydeOp
  | 0 => .SET | 1 => .INC | 2 => .OR | _ => .ANDN

def wydeOpCode : WydeOp → Nat
  | .SET => 0 | .INC => 1 | .OR => 2 | .ANDN => 3

def wydePosOf : Nat → WydePos
  | 0 => .H | 1 => .MH | 2 => .ML | _ => .L

def wydePosCode : WydePos → Nat
  | .H => 0 | .MH => 1 | .ML => 2 | .L => 3

def flotOf : Nat → FlotOp
  | 0 => .FLOT | 1 => .FLOTU | 2 => .SFLOT | _ => .SFLOTU

def flotCode : FlotOp → Nat
  | .FLOT => 0 | .FLOTU => 1 | .SFLOT => 2 | .SFLOTU => 3

def fpBase : FloatOp → Nat
  | .FCMP => 0x01 | .FUN => 0x02 | .FEQL => 0x03 | .FADD => 0x04
  | .FSUB => 0x06 | .FMUL => 0x10 | .FCMPE => 0x11 | .FUNE => 0x12
  | .FEQLE => 0x13 | .FDIV => 0x14 | .FREM => 0x16

def roundBase : RoundOp → Nat
  | .FIX => 0x05 | .FIXU => 0x07 | .FSQRT => 0x15 | .FINT => 0x17

def aluBase : AluOp → Nat
  | .MUL => 0x18 | .MULU => 0x1a | .DIV => 0x1c | .DIVU => 0x1e
  | .ADD => 0x20 | .ADDU => 0x22 | .SUB => 0x24 | .SUBU => 0x26
  | .IIADDU => 0x28 | .IVADDU => 0x2a | .VIIIADDU => 0x2c | .XVIADDU => 0x2e
  | .CMP => 0x30 | .CMPU => 0x32 | .SL => 0x38 | .SLU => 0x3a
  | .SR => 0x3c | .SRU => 0x3e
  | .OR => 0xc0 | .ORN => 0xc2 | .NOR => 0xc4 | .XOR => 0xc6
  | .AND => 0xc8 | .ANDN => 0xca | .NAND => 0xcc | .NXOR => 0xce
  | .BDIF => 0xd0 | .WDIF => 0xd2 | .TDIF => 0xd4 | .ODIF => 0xd6
  | .MUX => 0xd8 | .SADD => 0xda | .MOR => 0xdc | .MXOR => 0xde

def memBase : MemOp → Nat
  | .LDSF => 0x90 | .LDHT => 0x92 | .CSWAP => 0x94 | .LDUNC => 0x96
  | .LDVTS => 0x98 | .STSF => 0xb0 | .STHT => 0xb2 | .STUNC => 0xb6

def rangeBase : RangeOp → Nat
  | .PRELD => 0x9a | .PREGO => 0x9c | .STCO => 0xb4
  | .SYNCD => 0xb8 | .PREST => 0xba | .SYNCID => 0xbc

def aluRow1 : Nat → AluOp
  | 0 => .MUL | 1 => .MULU | 2 => .DIV | _ => .DIVU

def aluRow2 : Nat → AluOp
  | 0 => .ADD | 1 => .ADDU | 2 => .SUB | 3 => .SUBU
  | 4 => .IIADDU | 5 => .IVADDU | 6 => .VIIIADDU | _ => .XVIADDU

def aluRowC : Nat → AluOp
  | 0 => .OR | 1 => .ORN | 2 => .NOR | 3 => .XOR
  | 4 => .AND | 5 => .ANDN | 6 => .NAND | _ => .NXOR

def aluRowD : Nat → AluOp
  | 0 => .BDIF | 1 => .WDIF | 2 => .TDIF | 3 => .ODIF
  | 4 => .MUX | 5 => .SADD | 6 => .MOR | _ => .MXOR

end Codec
open Codec

/-- Algebraic classification of an opcode byte, independent of operand
validation. Shared by instruction parsing and Layer 2 CONT decoding. -/
inductive OpClass where
  | trap
  | fp (op : FloatOp)
  | round (op : RoundOp)
  | flot (op : FlotOp) (imm : Bool)
  | alu (op : AluOp) (imm : Bool)
  | neg (unsigned imm : Bool)
  | branch (probable : Bool) (c : Cond) (dir : Dir)
  | select (zero : Bool) (c : Cond) (imm : Bool)
  | load (w : Width) (unsigned imm : Bool)
  | store (w : Width) (unsigned imm : Bool)
  | mem (op : MemOp) (imm : Bool)
  | range (op : RangeOp) (imm : Bool)
  | go (imm : Bool)
  | pushgo (imm : Bool)
  | wyde (op : WydeOp) (pos : WydePos)
  | jmp (dir : Dir)
  | pushj (dir : Dir)
  | geta (dir : Dir)
  | put (imm : Bool)
  | pop
  | resume
  | save
  | unsave
  | sync
  | swym
  | get
  | trip
  deriving DecidableEq, Repr

def classifyOp (op : Opcode) : OpClass :=
  let lo := op.byte.toNat % 16
  let imm := lo % 2 == 1
  match op.byte.toNat / 16 with
  | 0 =>
    match lo with
    | 0 => .trap
    | 1 => .fp .FCMP
    | 2 => .fp .FUN
    | 3 => .fp .FEQL
    | 4 => .fp .FADD
    | 5 => .round .FIX
    | 6 => .fp .FSUB
    | 7 => .round .FIXU
    | _ => .flot (flotOf ((lo - 8) / 2)) imm
  | 1 =>
    match lo with
    | 0 => .fp .FMUL
    | 1 => .fp .FCMPE
    | 2 => .fp .FUNE
    | 3 => .fp .FEQLE
    | 4 => .fp .FDIV
    | 5 => .round .FSQRT
    | 6 => .fp .FREM
    | 7 => .round .FINT
    | _ => .alu (aluRow1 ((lo - 8) / 2)) imm
  | 2 => .alu (aluRow2 (lo / 2)) imm
  | 3 =>
    match lo / 2 with
    | 0 => .alu .CMP imm
    | 1 => .alu .CMPU imm
    | 2 => .neg false imm
    | 3 => .neg true imm
    | 4 => .alu .SL imm
    | 5 => .alu .SLU imm
    | 6 => .alu .SR imm
    | _ => .alu .SRU imm
  | 4 => .branch false (condOf (lo / 2)) (dirOf (lo % 2))
  | 5 => .branch true (condOf (lo / 2)) (dirOf (lo % 2))
  | 6 => .select false (condOf (lo / 2)) imm
  | 7 => .select true (condOf (lo / 2)) imm
  | 8 => .load (widthOf (lo / 4)) ((lo / 2) % 2 == 1) imm
  | 9 =>
    match lo / 2 with
    | 0 => .mem .LDSF imm
    | 1 => .mem .LDHT imm
    | 2 => .mem .CSWAP imm
    | 3 => .mem .LDUNC imm
    | 4 => .mem .LDVTS imm
    | 5 => .range .PRELD imm
    | 6 => .range .PREGO imm
    | _ => .go imm
  | 10 => .store (widthOf (lo / 4)) ((lo / 2) % 2 == 1) imm
  | 11 =>
    match lo / 2 with
    | 0 => .mem .STSF imm
    | 1 => .mem .STHT imm
    | 2 => .range .STCO imm
    | 3 => .mem .STUNC imm
    | 4 => .range .SYNCD imm
    | 5 => .range .PREST imm
    | 6 => .range .SYNCID imm
    | _ => .pushgo imm
  | 12 => .alu (aluRowC (lo / 2)) imm
  | 13 => .alu (aluRowD (lo / 2)) imm
  | 14 => .wyde (wydeOpOf (lo / 4)) (wydePosOf (lo % 4))
  | _ =>
    match lo with
    | 0 => .jmp .fwd
    | 1 => .jmp .bwd
    | 2 => .pushj .fwd
    | 3 => .pushj .bwd
    | 4 => .geta .fwd
    | 5 => .geta .bwd
    | 6 => .put false
    | 7 => .put true
    | 8 => .pop
    | 9 => .resume
    | 10 => .save
    | 11 => .unsave
    | 12 => .sync
    | 13 => .swym
    | 14 => .get
    | _ => .trip

def encodeOp (c : OpClass) : Opcode :=
  let n := match c with
    | .trap => 0x00
    | .fp op => fpBase op
    | .round op => roundBase op
    | .flot op imm => 0x08 + 2 * flotCode op + imm.toNat
    | .alu op imm => aluBase op + imm.toNat
    | .neg u imm => 0x34 + 2 * u.toNat + imm.toNat
    | .branch p c d => 0x40 + 16 * p.toNat + 2 * condCode c + dirBit d
    | .select zero c imm => 0x60 + 16 * zero.toNat + 2 * condCode c + imm.toNat
    | .load w u imm => 0x80 + 4 * widthCode w + 2 * u.toNat + imm.toNat
    | .store w u imm => 0xa0 + 4 * widthCode w + 2 * u.toNat + imm.toNat
    | .mem op imm => memBase op + imm.toNat
    | .range op imm => rangeBase op + imm.toNat
    | .go imm => 0x9e + imm.toNat
    | .pushgo imm => 0xbe + imm.toNat
    | .wyde op pos => 0xe0 + 4 * wydeOpCode op + wydePosCode pos
    | .jmp d => 0xf0 + dirBit d
    | .pushj d => 0xf2 + dirBit d
    | .geta d => 0xf4 + dirBit d
    | .put imm => 0xf6 + imm.toNat
    | .pop => 0xf8
    | .resume => 0xf9
    | .save => 0xfa
    | .unsave => 0xfb
    | .sync => 0xfc
    | .swym => 0xfd
    | .get => 0xfe
    | .trip => 0xff
  ⟨UInt8.ofNat n⟩

/-- Parse operands according to their roles in the classified opcode. -/
def parseInstr (w : InstrWord) : Except DecodeError Instr :=
  let ⟨op, x, y, z⟩ := w
  match classifyOp op with
  | .trap => .ok (.trap x y z)
  | .fp f => .ok (.fp f ⟨x⟩ ⟨y⟩ ⟨z⟩)
  | .round f => rounded y fun r => .round f ⟨x⟩ r ⟨z⟩
  | .flot f imm => rounded y fun r => .flot f ⟨x⟩ r (opSrc imm z)
  | .alu a imm => .ok (.alu a ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .neg u imm => .ok (.neg u ⟨x⟩ y (opSrc imm z))
  | .branch p c d => .ok (.branch p c d ⟨x⟩ (join16 y z))
  | .select zero c imm => .ok (.select zero c ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .load width u imm => .ok (.load width u ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .store width u imm => .ok (.store width u ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .mem m imm => .ok (.mem m ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .range r imm => .ok (.range r x ⟨y⟩ (opSrc imm z))
  | .go imm => .ok (.go ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .pushgo imm => .ok (.pushgo ⟨x⟩ ⟨y⟩ (opSrc imm z))
  | .wyde a pos => .ok (.wyde a pos ⟨x⟩ (join16 y z))
  | .jmp d => .ok (.jmp d (join24 x (join16 y z)))
  | .pushj d => .ok (.pushj d ⟨x⟩ (join16 y z))
  | .geta d => .ok (.geta d ⟨x⟩ (join16 y z))
  | .put imm => special op y x fun r => .put r (opSrc imm z)
  | .pop => .ok (.pop x (join16 y z))
  | .resume => if x = 0 ∧ y = 0 ∧ z = 0 then .ok .resume else .error (.reserved op)
  | .save => if y = 0 ∧ z = 0 then .ok (.save ⟨x⟩) else .error (.reserved op)
  | .unsave => if x = 0 ∧ y = 0 then .ok (.unsave ⟨z⟩) else .error (.reserved op)
  | .sync =>
    if h : x = 0 ∧ y = 0 ∧ z.toNat < 8 then .ok (.sync ⟨z.toNat, h.2.2⟩)
    else .error (.reserved op)
  | .swym => .ok (.swym x y z)
  | .get => special op y z fun r => .get ⟨x⟩ r
  | .trip => .ok (.trip x y z)

def encodeInstr : Instr → InstrWord
  | .trap x y z => ⟨encodeOp .trap, x, y, z⟩
  | .fp op x y z => ⟨encodeOp (.fp op), x.idx, y.idx, z.idx⟩
  | .round op x r z => ⟨encodeOp (.round op), x.idx, r.toUInt8, z.idx⟩
  | .flot op x r z => ⟨encodeOp (.flot op (srcImm z)), x.idx, r.toUInt8, srcByte z⟩
  | .alu op x y z => ⟨encodeOp (.alu op (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .neg u x y z => ⟨encodeOp (.neg u (srcImm z)), x.idx, y, srcByte z⟩
  | .branch p c d x yz => ⟨encodeOp (.branch p c d), x.idx, hi16 yz, lo16 yz⟩
  | .select zero c x y z => ⟨encodeOp (.select zero c (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .load w u x y z => ⟨encodeOp (.load w u (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .store w u x y z => ⟨encodeOp (.store w u (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .mem op x y z => ⟨encodeOp (.mem op (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .range op x y z => ⟨encodeOp (.range op (srcImm z)), x, y.idx, srcByte z⟩
  | .go x y z => ⟨encodeOp (.go (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .pushgo x y z => ⟨encodeOp (.pushgo (srcImm z)), x.idx, y.idx, srcByte z⟩
  | .wyde op pos x yz => ⟨encodeOp (.wyde op pos), x.idx, hi16 yz, lo16 yz⟩
  | .jmp d xyz => ⟨encodeOp (.jmp d), hi24 xyz, hi16 (lo24 xyz), lo16 (lo24 xyz)⟩
  | .pushj d x yz => ⟨encodeOp (.pushj d), x.idx, hi16 yz, lo16 yz⟩
  | .geta d x yz => ⟨encodeOp (.geta d), x.idx, hi16 yz, lo16 yz⟩
  | .put r z => ⟨encodeOp (.put (srcImm z)), r.toUInt8, 0, srcByte z⟩
  | .pop x yz => ⟨encodeOp .pop, x, hi16 yz, lo16 yz⟩
  | .resume => ⟨encodeOp .resume, 0, 0, 0⟩
  | .save x => ⟨encodeOp .save, x.idx, 0, 0⟩
  | .unsave z => ⟨encodeOp .unsave, 0, 0, z.idx⟩
  | .sync z => ⟨encodeOp .sync, 0, 0, UInt8.ofNat z.val⟩
  | .swym x y z => ⟨encodeOp .swym, x, y, z⟩
  | .get x r => ⟨encodeOp .get, x.idx, 0, r.toUInt8⟩
  | .trip x y z => ⟨encodeOp .trip, x, y, z⟩

end MMIX.ISA
