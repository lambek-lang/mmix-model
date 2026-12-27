import MMIX.Arith.BitMatrix
import MMIX.Arith.FloatOps
import MMIX.Sem.Lifecycle

namespace MMIX.Sem
open ISA Arith

namespace Exec

def normal (pc : UInt64) (events : EventMask := .none) (tripY tripZ : UInt64 := 0) :
    StepProg InstrOutcome :=
  .ret (.normal pc events {} tripY tripZ)

/-- Write an already allocated destination. -/
def writeX (pc : UInt64) (x : Reg) (v : UInt64) (ev : EventMask := .none)
    (tripY tripZ : UInt64 := 0) : StepProg InstrOutcome := do
  request (.writeReg x v)
  normal pc ev tripY tripZ

/-- The extra operand, when present, is read before Z and Y. -/
def aluInput : AluOp → Option OrdSpecial
  | .DIVU => some .rD
  | .MUX => some .rM
  | .MUL | .MULU | .DIV | .ADD | .ADDU | .SUB | .SUBU | .IIADDU | .IVADDU
  | .VIIIADDU | .XVIADDU | .CMP | .CMPU | .SL | .SLU | .SR | .SRU
  | .OR | .ORN | .NOR | .XOR | .AND | .ANDN | .NAND | .NXOR | .BDIF
  | .WDIF | .TDIF | .ODIF | .SADD | .MOR | .MXOR => none

structure AluResult where
  val : UInt64
  events : EventMask := .none
  special : Option (OrdSpecial × UInt64) := none

def evalAlu (op : AluOp) (a b aux : UInt64) : AluResult :=
  let simple (f : UInt64 → UInt64 → UInt64) : AluResult := { val := f a b }
  let signed (f : UInt64 → UInt64 → ArithResult UInt64) : AluResult :=
    let r := f a b
    { val := r.val, events := r.events }
  match op with
  | .MUL => signed mulS
  | .MULU =>
    let (lo, hi) := mulU a b
    { val := lo, special := some (.rH, hi) }
  | .DIV =>
    let r := divS a b
    { val := r.val.1, events := r.events, special := some (.rR, r.val.2) }
  | .DIVU =>
    let (q, r) := divU aux a b
    { val := q, special := some (.rR, r) }
  | .ADD => signed addS
  | .ADDU => simple addU
  | .SUB => signed subS
  | .SUBU => simple subU
  | .IIADDU => simple (scaleAddU 2)
  | .IVADDU => simple (scaleAddU 4)
  | .VIIIADDU => simple (scaleAddU 8)
  | .XVIADDU => simple (scaleAddU 16)
  | .CMP => simple cmpS
  | .CMPU => simple cmpU
  | .SL => signed slS
  | .SLU => simple slU
  | .SR => simple srS
  | .SRU => simple srU
  | .OR => simple OR
  | .ORN => simple ORN
  | .NOR => simple NOR
  | .XOR => simple XOR
  | .AND => simple AND
  | .ANDN => simple ANDN
  | .NAND => simple NAND
  | .NXOR => simple NXOR
  | .BDIF => simple bdif
  | .WDIF => simple wdif
  | .TDIF => simple tdif
  | .ODIF => simple odif
  | .MUX => simple (mux aux)
  | .SADD => simple sadd
  | .MOR => simple mor
  | .MXOR => simple mxor

def aluValues (pc : UInt64) (op : AluOp) (x : Reg) (a b aux : UInt64) :
    StepProg InstrOutcome := do
  request (.ensureDest x)
  let r := evalAlu op a b aux
  match r.special with
  | none => pure ()
  | some (k, v) => request (.writeSp k v)
  writeX pc x r.val r.events a b

def execAlu (pc : UInt64) (op : AluOp) (x y : Reg) (z : OpSrc) :
    StepProg InstrOutcome := do
  let aux ← match aluInput op with
    | none => pure 0
    | some k => request (.readSp k)
  let (a, b) ← readYZ y z
  aluValues pc op x a b aux

private def activeMode (mode : RoundMode) : StepProg ActiveRound := do
  if mode == .current then request .readRound else pure (ActiveRound.resolve mode .near)

def floatValues (pc : UInt64) (op : FloatOp) (x : Reg) (a b eps : UInt64) :
    StepProg InstrOutcome := do
  request (.ensureDest x)
  let r ← match op with
    | .FCMP => pure (fcmp a b)
    | .FUN => pure («fun» a b)
    | .FEQL => pure (feql a b)
    | .FADD => pure (fadd a b (← activeMode .current))
    | .FSUB => pure (fsub a b (← activeMode .current))
    | .FMUL => pure (fmul a b (← activeMode .current))
    | .FCMPE => pure (fcmpe a b eps)
    | .FUNE => pure (fune a b eps)
    | .FEQLE => pure (feqle a b eps)
    | .FDIV => pure (fdiv a b (← activeMode .current))
    | .FREM => pure (frem a b)
  writeX pc x r.val r.events a b

private def execFloat (pc : UInt64) (op : FloatOp) (x y z : Reg) :
    StepProg InstrOutcome := do
  let eps ← match op with
    | .FCMPE | .FUNE | .FEQLE => request (.readSp .rE)
    | .FCMP | .FUN | .FEQL | .FADD | .FSUB | .FMUL | .FDIV | .FREM => pure 0
  let (a, b) ← readYZ y (.reg z)
  floatValues pc op x a b eps

def roundFn : RoundOp → UInt64 → ActiveRound → ArithResult UInt64
  | .FIX => fix | .FIXU => fixu | .FSQRT => fsqrt | .FINT => fint

def flotFn : FlotOp → UInt64 → ActiveRound → ArithResult UInt64
  | .FLOT => flot | .FLOTU => flotu | .SFLOT => sflot | .SFLOTU => sflotu

def roundedValue (pc : UInt64) (x : Reg) (mode : RoundMode) (v : UInt64)
    (op : UInt64 → ActiveRound → ArithResult UInt64) : StepProg InstrOutcome := do
  request (.ensureDest x)
  let r := op v (← activeMode mode)
  writeX pc x r.val r.events mode.toUInt8.toUInt64 v

def selectValues (pc : UInt64) (c : Cond) (x : Reg) (test val old : UInt64) :
    StepProg InstrOutcome := do
  request (.ensureDest x)
  writeX pc x (if evalCond c test then val else old)

def wydeValues (pc : UInt64) (op : WydeOp) (x : Reg) (old shifted : UInt64) :
    StepProg InstrOutcome := do
  request (.ensureDest x)
  writeX pc x (evalWydeCore op old shifted)

def readAddr (w : Width) (y : Reg) (z : OpSrc) : StepProg UInt64 := do
  let (a, b) ← readYZ y z
  return alignAddr w (a + b)

def loadValue (w : Width) (unsigned : Bool) (v : UInt64) : UInt64 :=
  match w with
  | .octa => v
  | .byte | .wyde | .tetra => if unsigned then zeroExtend w v else signExtend w v

def execLoad (pc : UInt64) (w : Width) (unsigned : Bool) (x y : Reg) (z : OpSrc) :
    StepProg InstrOutcome := do
  let addr ← readAddr w y z
  request (.ensureDest x)
  let v ← request (.load w addr)
  writeX pc x (loadValue w unsigned v)

def execStore (pc : UInt64) (w : Width) (unsigned : Bool) (x y : Reg) (z : OpSrc) :
    StepProg InstrOutcome := do
  let v ← request (.readReg x)
  let addr ← readAddr w y z
  let events := if unsigned then EventMask.none else checkSignedStore w v
  request (.store w addr v)
  normal pc events (alignAddr .octa addr) v

private def execMem (pc : UInt64) (op : MemOp) (x y : Reg) (z : OpSrc) :
    StepProg InstrOutcome :=
  match op with
  | .LDSF => do
    let addr ← readAddr .tetra y z
    request (.ensureDest x)
    let v ← request (.load .tetra addr)
    writeX pc x (loadSF v.toUInt32)
  | .STSF => do
    let v ← request (.readReg x)
    let addr ← readAddr .tetra y z
    let r := storeSF v (← activeMode .current)
    request (.store .tetra addr r.val.toUInt64)
    normal pc r.events (alignAddr .octa addr) v
  | .LDHT => do
    let addr ← readAddr .tetra y z
    request (.ensureDest x)
    let v ← request (.load .tetra addr)
    writeX pc x (v <<< 32)
  | .STHT => do
    let v ← request (.readReg x)
    let addr ← readAddr .tetra y z
    request (.store .tetra addr (v >>> 32))
    normal pc
  | .LDUNC => execLoad pc .octa true x y z
  | .STUNC => execStore pc .octa true x y z
  | .LDVTS => do
    let _ ← readYZ y z
    request (.ensureDest x)
    .fault .privilegedInstruction
  | .CSWAP => do
    -- Flags 0x3a/0x39 make X both a source and a destination.
    let v ← request (.readReg x)
    let addr ← readAddr .octa y z
    request (.ensureDest x)
    let old ← request (.load .octa addr)
    let p ← request (.readSp .rP)
    if old = p then
      request (.store .octa addr v)
      writeX pc x 1
    else
      request (.writeSp .rP old)
      writeX pc x 0

def getSpecial (s : SpecialReg) : StepProg UInt64 :=
  match s.classify with
  | .ordinary r => request (.readSp r)
  | .ware r => request (.readWareSp r)
  | .rG => request .getRG
  | .rL => request .getRL
  | .rA => request .readRA

def putSpecial (s : SpecialReg) (v : UInt64) : StepProg Unit :=
  match s.classify with
  | .ordinary r => request (.writeSp r v)
  | .ware r =>
    match r with
    | .rN | .rO | .rS => .fault (.invalidSpecialWrite s v)
    | .rC | .rI | .rT | .rTT | .rK | .rQ | .rU | .rV => .fault .privilegedInstruction
  | .rG => request (.setRG v)
  | .rL => request (.shrinkRL v)
  | .rA => request (.writeRA v)

/-- PUSHJ and PUSHGO both have X_is_dest_bit. For X ≥ G allocation
is inert and the window request uses the old L as the hole. -/
def push (pc target : UInt64) (x : Reg) : StepProg InstrOutcome := do
  request (.ensureDest x)
  request (.pushWindow x)
  request (.writeSp .rJ pc)
  normal target

end Exec
open Exec

/-- Execute one structurally legal instruction. The fall-through PC is
also the link address. Relative displacements start at loc itself. -/
def execInstr (loc : UInt64) (instr : Instr) : StepProg InstrOutcome :=
  let pc := loc + 4
  match instr with
  | .trap x y z => do
    let (yv, zv) ← readYZ ⟨y⟩ (.reg ⟨z⟩)
    if x ≠ 0 then .fault .privilegedInstruction
    else match Syscall.decode y with
      | none => .fault .privilegedInstruction
      | some call => return .trap call z loc pc yv zv
  | .trip _ y z => do
    let (yv, zv) ← readYZ ⟨y⟩ (.reg ⟨z⟩)
    return .trip pc yv zv
  | .resume => .ret .resume
  | .fp op x y z => execFloat pc op x y z
  | .round op x mode z => do roundedValue pc x mode (← readZ (.reg z)) (roundFn op)
  | .flot op x mode z => do roundedValue pc x mode (← readZ z) (flotFn op)
  | .alu op x y z => execAlu pc op x y z
  | .neg unsigned x y z => do
    let v ← readZ z
    request (.ensureDest x)
    if unsigned then writeX pc x (negU y v) .none y.toUInt64 v
    else
      let r := negS y v
      writeX pc x r.val r.events y.toUInt64 v
  | .branch _ c dir x yz => do
    let v ← request (.readReg x)
    let taken := evalCond c v
    let target := relativeTarget loc dir 16 yz.toUInt64
    return .normal (if taken then target else pc) .none { branchTaken := taken }
  | .select zero c x y z => do
    let old ← if zero then pure 0 else request (.readReg x)
    let (a, b) ← readYZ y z
    selectValues pc c x a b old
  | .load w u x y z => execLoad pc w u x y z
  | .store w u x y z => execStore pc w u x y z
  | .mem op x y z => execMem pc op x y z
  | .range op x y z => do
    let (a, b) ← readYZ y z
    match op with
    | .STCO => request (.store .octa (alignAddr .octa (a + b)) x.toUInt64)
    | .PRELD | .PREGO | .SYNCD | .PREST | .SYNCID => pure ()
    normal pc
  | .go x y z => do
    let (a, b) ← readYZ y z
    let target := a + b
    request (.ensureDest x)
    writeX target x pc
  | .pushgo x y z => do
    let (a, b) ← readYZ y z
    push pc (a + b) x
  | .wyde op pos x yz => do
    let old ← match op with
      | .SET => pure 0
      | .INC | .OR | .ANDN => request (.readReg x)
    wydeValues pc op x old (wydeShift pos yz)
  | .jmp dir xyz => normal (relativeTarget loc dir 24 xyz.toNat.toUInt64)
  | .pushj dir x yz => push pc (relativeTarget loc dir 16 yz.toUInt64) x
  | .geta dir x yz => do
    request (.ensureDest x)
    writeX pc x (relativeTarget loc dir 16 yz.toUInt64)
  | .put s z => do
    putSpecial s (← readZ z)
    normal pc
  | .pop x yz => do
    -- The POP body reads rJ after restoring the return values. Its
    -- earlier third-operand copy in b is overwritten with rO for tracing.
    request (.popWindow x)
    let j ← request (.readSp .rJ)
    normal (j + 4 * yz.toUInt64)
  | .save x => do
    request (.ensureDest x)
    let g ← request .getRG
    if x.idx.toUInt64 < g then .fault .illegalInstruction
    else
      request (.saveCtx x)
      normal pc
  | .unsave z => do
    -- This request owns the source read and the entire context restore.
    request (.unsaveCtx z)
    normal pc
  | .sync z => if z.val ≥ 4 then .fault .privilegedInstruction else normal pc
  | .swym .. => normal pc
  | .get x s => do
    request (.ensureDest x)
    writeX pc x (← getSpecial s)

def fetchAndExec (loc : UInt64) : StepProg (Cost × InstrOutcome) := do
  let raw ← request (.fetchTetra loc)
  let word := decodeWord raw
  match parseInstr word with
  | .error e => .fault (.decode e)
  | .ok instr =>
    let out ← execInstr loc instr
    return (out.cost instr, out)

/-! Request equations make the ordering observable independently of
either register-stack representation, including when operands alias. -/

theorem exec_get_rL (loc : UInt64) (x : Reg) :
    execInstr loc (.get x .rL) =
      .ask (.ensureDest x) fun _ =>
      .ask .getRL fun l =>
      .ask (.writeReg x l) fun _ => .ret (.normal (loc + 4) .none {}) := rfl

theorem exec_fcmpe (loc : UInt64) (x y z : Reg) :
    execInstr loc (.fp .FCMPE x y z) =
      .ask (.readSp .rE) fun eps =>
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask (.ensureDest x) fun _ =>
      let r := fcmpe a b eps
      .ask (.writeReg x r.val) fun _ => .ret (.normal (loc + 4) r.events {} a b) := rfl

theorem exec_ldsf (loc : UInt64) (x y z : Reg) :
    execInstr loc (.mem .LDSF x y (.reg z)) =
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask (.ensureDest x) fun _ =>
      .ask (.load .tetra (alignAddr .tetra (a + b))) fun v =>
      .ask (.writeReg x (loadSF v.toUInt32)) fun _ => .ret (.normal (loc + 4) .none {}) := rfl

theorem exec_stsf (loc : UInt64) (x y z : Reg) :
    execInstr loc (.mem .STSF x y (.reg z)) =
      .ask (.readReg x) fun v =>
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask .readRound fun mode =>
      let r := storeSF v mode
      .ask (.store .tetra (alignAddr .tetra (a + b)) r.val.toUInt64) fun _ =>
      .ret (.normal (loc + 4) r.events {} (alignAddr .octa (alignAddr .tetra (a + b))) v) := rfl

theorem exec_cs (loc : UInt64) (c : Cond) (x y z : Reg) :
    execInstr loc (.select false c x y (.reg z)) =
      .ask (.readReg x) fun old =>
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask (.ensureDest x) fun _ =>
      .ask (.writeReg x (if evalCond c a then b else old)) fun _ =>
      .ret (.normal (loc + 4) .none {}) := rfl

theorem exec_cswap (loc : UInt64) (x y z : Reg) :
    execInstr loc (.mem .CSWAP x y (.reg z)) =
      .ask (.readReg x) fun v =>
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask (.ensureDest x) fun _ =>
      let addr := alignAddr .octa (a + b)
      .ask (.load .octa addr) fun old =>
      .ask (.readSp .rP) fun p =>
      let done := StepProg.ret (InstrOutcome.normal (loc + 4) .none {})
      if old = p then
        .ask (.store .octa addr v) fun _ => .ask (.writeReg x 1) fun _ => done
      else
        .ask (.writeSp .rP old) fun _ => .ask (.writeReg x 0) fun _ => done := rfl

theorem exec_pushgo (loc : UInt64) (x y z : Reg) :
    execInstr loc (.pushgo x y (.reg z)) =
      .ask (.readReg z) fun b =>
      .ask (.readReg y) fun a =>
      .ask (.ensureDest x) fun _ =>
      .ask (.pushWindow x) fun _ =>
      .ask (.writeSp .rJ (loc + 4)) fun _ => .ret (.normal (a + b) .none {}) := rfl

theorem exec_pop (loc : UInt64) (x : UInt8) (yz : UInt16) :
    execInstr loc (.pop x yz) =
      .ask (.popWindow x) fun _ =>
      .ask (.readSp .rJ) fun j => .ret (.normal (j + 4 * yz.toUInt64) .none {}) := rfl

end MMIX.Sem
