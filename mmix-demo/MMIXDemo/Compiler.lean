import MMIXDemo.CostSpec

namespace MMIXDemo
open MMIX ISA Logic

def reg (i : Nat) : Reg := ⟨i.toUInt8⟩

def literal (i : Nat) (v : UInt64) : List Instr :=
  [.wyde .SET .H (reg i) (v.toNat / 2^48).toUInt16,
   .wyde .INC .MH (reg i) (v.toNat / 2^32).toUInt16,
   .wyde .INC .ML (reg i) (v.toNat / 2^16).toUInt16,
   .wyde .INC .L (reg i) v.toUInt16]

def Bin.opcode : Bin → AluOp
  | .add => .ADDU
  | .sub => .SUBU
  | .mul => .MULU

/-- Evaluate into $i, preserving its prefix. Both arms are pure and total,
so CSZ can select between their results without a branch displacement. -/
def exprCode : Nat → Nat → Expr → List Instr
  | 0, i, e => literal i e.eval
  | k+1, i, e => match e with
    | .const x => literal i x
    | .bin op x y => exprCode k i x ++ exprCode k (i+1) y ++
        [.alu op.opcode (reg i) (reg i) (.reg (reg (i+1)))]
    | .ifz t x y => exprCode k i y ++ exprCode k (i+1) t ++ exprCode k (i+2) x ++
        [.select false .Z (reg i) (reg (i+1)) (.reg (reg (i+2)))]

/-- The entry call uses hole 0. Recursive calls use hole 2, saving n and the link. -/
def calls (n : Nat) : List Instr :=
  literal 1 n.toUInt64 ++
  [.pushj .fwd (reg 0) 2, .jmp .fwd 8,
   .branch false .Z .fwd (reg 0) 6, .get (reg 1) .rJ,
   .alu .SUBU (reg 3) (reg 0) (.imm 1), .pushj .bwd (reg 2) (relBwd16 3),
   .put .rJ (.reg (reg 1)), .alu .ADDU (reg 0) (reg 0) (.reg (reg 2)), .pop 1 0]

def loopCode (n : Nat) : List Instr :=
  literal 1 n.toUInt64 ++
  [.wyde .SET .L (reg 0) 0, .branch false .Z .fwd (reg 1) 4,
   .alu .ADDU (reg 0) (reg 0) (.reg (reg 1)),
   .alu .SUBU (reg 1) (reg 1) (.imm 1), .jmp .bwd (relBwd24 3)]

def compute : Program → List Instr
  | .recSum n e => calls n ++ exprCode levels 1 e ++
      [.alu .ADDU (reg 0) (reg 0) (.reg (reg 1))]
  | .tailSum n => loopCode n
  | .expr e => exprCode levels 0 e

def decimalLoop : List Instr :=
  [.alu .DIVU (reg 0) (reg 0) (.imm 10), .get (reg 2) .rR,
   .alu .ADDU (reg 2) (reg 2) (.imm 48), .alu .SUBU (reg 1) (reg 1) (.imm 1),
   .store .byte true (reg 2) (reg 1) (.imm 0), .branch true .NZ .bwd (reg 0) (relBwd16 5),
   .alu .ADDU (reg 255) (reg 1) (.imm 0), .trap 0 7 1,
   .wyde .SET .L (reg 255) 0, .trap 0 0 0]

/-- Fill the 22-byte data buffer backwards, starting with LF and NUL. -/
def printer : List Instr :=
  [.wyde .SET .H (reg 1) 0x2000, .wyde .INC .L (reg 1) 20,
   .wyde .SET .L (reg 2) 0x0a00, .store .wyde true (reg 2) (reg 1) (.imm 0)] ++ decimalLoop

def compileCode (p : Program) := compute p ++ printer

/-- Reserve 32 local slots above the deepest saved frame. The tail loop
needs only the entry window, but its counter must fit in an octa. -/
def ProgramFitsStack : Program → Prop
  | .recSum n _ => 1 + 3*n + 32 ≤ stackCapOctas
  | .tailSum n => n < 2^64
  | .expr _ => True

theorem expr_length (k i : Nat) (e : Expr) :
    (exprCode k i e).length + 1 ≤ 5 * 3^k := by
  induction k generalizing i e with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have pos := Nat.pow_pos (by decide : 0 < 3) (n := k)
    cases e with
    | const => simp [exprCode, literal, Nat.pow_succ]; omega
    | bin op x y =>
      have := ih i x
      have := ih (i+1) y
      simp only [exprCode, List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]
      omega
    | ifz t x y =>
      have := ih i y
      have := ih (i+1) t
      have := ih (i+2) x
      simp only [exprCode, List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]
      omega

/-- At most one expression, 13 entry and recursive instructions,
one final addition and 14 instructions in the printer. -/
theorem code_length (p : Program) : (compileCode p).length ≤ 5 * 3^levels + 27 := by
  cases p with
  | tailSum => simp [compileCode, compute, loopCode, literal, printer, decimalLoop, levels]
  | recSum n e =>
    have := expr_length levels 1 e
    simp [compileCode, compute, calls, literal, printer, decimalLoop]; omega
  | expr e =>
    have := expr_length levels 0 e
    simp [compileCode, compute, printer, decimalLoop]; omega

end MMIXDemo
