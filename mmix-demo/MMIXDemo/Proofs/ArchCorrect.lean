import MMIX
import MMIXDemo.Lang
import MMIXDemo.CostSpec
import MMIXDemo.Compiler

namespace MMIXDemo
open MMIX ISA Sem Arith Logic

def AdmitsStdout {ω : Type} (W : World ω) (env : ω) (bs : List UInt8) : Prop :=
  ∃ r w, W.step env (.fputs 1 bs) r w

def Result (p : Program) : Post := fun tr code cost =>
  (∃ reply, tr = [.io (.fputs 1 (expectedStdout p)) reply, .halt (expectedExit p)]) ∧
  code = expectedExit p ∧ cost = p.exactCost

variable {ω : Type} {W : World ω} {env : ω} {Q : Post}
  {a b : ArchState} {c d : Cost} {pc j : UInt64} {m : Mem}
  {S : List SavedFrame} {vs : List UInt64} {xs ys : List Instr}

/-- Window state required at an instruction boundary. The 32-slot reserve
allows all expression temporaries regardless of the initial global threshold. -/
structure Here (a : ArchState) (m : Mem) (pc : UInt64) (S : List SavedFrame)
    (vs : List UInt64) (j : UInt64) : Prop where
  memory : a.mem = m
  location : a.pc = pc
  stack : a.regs.stack = S
  locals : a.regs.locals = vs
  link : a.ordSp.get .rJ = j
  high : a.ordSp.get .rD = 0
  room : savedDepth S + 32 ≤ stackCapOctas

private theorem Here.code (h : Here a m pc S vs j) {i : Instr} (e : CodeAt m pc i) :
    CodeAt a.mem a.pc i := by rwa [h.memory, h.location]

private theorem idx {i : Nat} (hi : i < 32) : (reg i).idx.toNat = i := by
  simp [reg, Nat.toUInt8, Nat.mod_eq_of_lt (show i < 256 by omega)]

private theorem Here.read (h : Here a m pc S vs j) {i : Nat} (hi : i < 32) :
    a.regs.readReg (reg i) = vs[i]?.getD 0 := by
  have := a.regs.hG_lo
  rw [ArchRegs.readReg, idx hi, ite_eq_right (by omega), h.locals]

private theorem Here.dest (h : Here a m pc S vs j) {i : Nat} (hi : i < 32) (v : UInt64) :
    ∃ r, a.regs.ensureDest (reg i) = .ok r ∧ ∃ t, r.writeReg (reg i) v = .ok t ∧
      t.stack = S ∧ t.locals = putLocal vs i v := by
  have room := h.room
  rw [← h.stack] at room
  have g := a.regs.hG_lo
  have cap := a.regs.hCap
  obtain ⟨r, al, wr⟩ := ArchRegs.ensureDest_then_writeReg_local (r := a.regs) (x := reg i) v
    (by rw [idx hi]; omega) (by rw [idx hi]; omega)
  exact ⟨r, al, _, wr, h.stack, by rw [ArchRegs.locals_setLocal, h.locals, idx hi]⟩

private theorem Here.wyde (h : Here a m pc S vs j) {op pos i y}
    (e : CodeAt m pc (.wyde op pos (reg i) y)) (hi : i < 32) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (pc+4) S
      (putLocal vs i (evalWyde op pos (vs[i]?.getD 0) y)) j := by
  obtain ⟨r,al,t,wr,st,loc⟩ := h.dest hi (evalWyde op pos (vs[i]?.getD 0) y)
  rw [← h.read hi] at wr
  exact ⟨_, .one (archStep_wyde (h.code e) al wr), h.memory,
    congrArg (· + 4) h.location, st, loc, h.link, h.high, h.room⟩

private theorem Here.bin (h : Here a m pc S vs j) (op : Bin) {i y z v}
    (e : CodeAt m pc (.alu op.opcode (reg i) (reg y) z)) (hi : i < 32) (hy : y < 32)
    (hz : src a z = v) :
    ∃ b, Steps archStep a b ⟨op.oops,0⟩ ∧ Here b m (pc+4) S
      (putLocal vs i (op.eval (vs[y]?.getD 0) v)) j := by
  obtain ⟨r,al,t,wr,st,loc⟩ := h.dest hi (op.eval (vs[y]?.getD 0) v)
  have val : (aluResult a op.opcode (reg y) z).val = op.eval (vs[y]?.getD 0) v := by
    unfold aluResult
    rw [hz, h.read hy]
    cases op <;> rfl
  rw [← val] at wr
  have step := archStep_alu (h.code e) al wr
  cases op
  all_goals
    refine ⟨_, .one step, h.memory, congrArg (· + 4) h.location, st, loc, ?_, ?_, h.room⟩
    all_goals first | exact h.link | exact h.high

private theorem Here.literal (h : Here a m pc S vs j) {i : Nat} {v : UInt64}
    (e : BlockAt m pc (MMIXDemo.literal i v)) (hi : i < 32) :
    ∃ b, Steps archStep a b ⟨4,0⟩ ∧ Here b m (BlockAt.after pc (MMIXDemo.literal i v)) S
      (putLocal vs i v) j := by
  obtain ⟨_,s₁,h₁⟩ := h.wyde e.head hi
  obtain ⟨_,s₂,h₂⟩ := h₁.wyde (e.at_index 1 (by simp [MMIXDemo.literal])) hi
  erw [BlockAt.step_pc pc 1] at h₂
  obtain ⟨_,s₃,h₃⟩ := h₂.wyde (e.at_index 2 (by simp [MMIXDemo.literal])) hi
  erw [BlockAt.step_pc pc 2] at h₃
  obtain ⟨_,s₄,h₄⟩ := h₃.wyde (e.at_index 3 (by simp [MMIXDemo.literal])) hi
  refine ⟨_, ((s₁.trans s₂).trans s₃).trans s₄, ?_⟩
  simp only [get_putLocal, ↓reduceIte, evalWyde_literal64, putLocal_putLocal, BlockAt.step_pc pc 3] at h₄
  exact h₄

private theorem Here.select (h : Here a m pc S vs j) {i : Nat}
    (e : CodeAt m pc (.select false .Z (reg i) (reg (i+1)) (.reg (reg (i+2)))))
    (hi : i+2 < 32) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (pc+4) S
      (putLocal vs i (if vs[i+1]?.getD 0 = 0 then vs[i+2]?.getD 0 else vs[i]?.getD 0)) j := by
  obtain ⟨_,al,_,wr,st,loc⟩ := h.dest (show i < 32 by omega)
    (if vs[i+1]?.getD 0 = 0 then vs[i+2]?.getD 0 else vs[i]?.getD 0)
  rw [← h.read hi, ← h.read (show i+1 < 32 by omega), ← h.read (show i < 32 by omega)] at wr
  have step := archStep_select (h.code e) al (t := _) (by
    simp only [src, evalCond, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]; exact wr)
  exact ⟨_, .one step, h.memory, congrArg (· + 4) h.location,
    st, loc, h.link, h.high, h.room⟩

/-- Expression evaluation is a local update with an untouched register prefix. -/
private theorem expression (k i : Nat) (e : Expr) (h : Here a m pc S vs j)
    (code : BlockAt m pc (exprCode k i e)) (fit : i+2*k < 32) :
    ∃ b us, Steps archStep a b ⟨exprCost k e,0⟩ ∧
      Here b m (BlockAt.after pc (exprCode k i e)) S us j ∧
      us[i]?.getD 0 = e.eval ∧ ∀ l < i, us[l]?.getD 0 = vs[l]?.getD 0 := by
  induction k generalizing i e a pc vs with
  | zero =>
    rw [exprCode] at code
    obtain ⟨_,s,t⟩ := h.literal code (by omega)
    exact ⟨_,_,s,t, by rw [get_putLocal, ite_eq_left rfl],
      fun l hl => by rw [get_putLocal, ite_eq_right (by omega)]⟩
  | succ k ih =>
    cases e with
    | const v =>
      rw [exprCode] at code
      obtain ⟨_,s,t⟩ := h.literal code (by omega)
      exact ⟨_,_,s,t, by rw [get_putLocal, ite_eq_left rfl, Expr.eval],
        fun l hl => by rw [get_putLocal, ite_eq_right (by omega)]⟩
    | bin op x y =>
      rw [exprCode] at code
      obtain ⟨cxy,c⟩ := code.split
      obtain ⟨cx,cy⟩ := cxy.split
      obtain ⟨_,_,s₁,h₁,v₁,f₁⟩ := ih i x h cx (by omega)
      obtain ⟨_,_,s₂,h₂,v₂,f₂⟩ := ih (i+1) y h₁ cy (by omega)
      rw [BlockAt.after_append] at c
      obtain ⟨_,s₃,h₃⟩ := h₂.bin op c.head (by omega) (by omega)
        ((h₂.read (by omega)).trans v₂)
      rw [exprCost, exprCode, BlockAt.after_append, BlockAt.after_append]
      refine ⟨_,_,(s₁.trans s₂).trans s₃, h₃, ?_, ?_⟩
      · rw [get_putLocal, ite_eq_left rfl, f₂ _ (by omega), v₁, Expr.eval]
      · intro l hl
        rw [get_putLocal, ite_eq_right (by omega), f₂ _ (by omega), f₁ _ hl]
    | ifz t x y =>
      rw [exprCode] at code
      obtain ⟨ctxy,c⟩ := code.split
      obtain ⟨cyt,cx⟩ := ctxy.split
      obtain ⟨cy,ct⟩ := cyt.split
      rw [BlockAt.after_append] at cx
      rw [BlockAt.after_append, BlockAt.after_append] at c
      obtain ⟨_,_,s₁,h₁,v₁,f₁⟩ := ih i y h cy (by omega)
      obtain ⟨_,_,s₂,h₂,v₂,f₂⟩ := ih (i+1) t h₁ ct (by omega)
      obtain ⟨_,_,s₃,h₃,v₃,f₃⟩ := ih (i+2) x h₂ cx (by omega)
      obtain ⟨_,s₄,h₄⟩ := h₃.select c.head (by omega)
      rw [exprCost, exprCode, BlockAt.after_append, BlockAt.after_append, BlockAt.after_append]
      refine ⟨_,_,((s₁.trans s₂).trans s₃).trans s₄, h₄, ?_, ?_⟩
      · rw [get_putLocal, ite_eq_left rfl, f₃ _ (by omega), v₂, v₃, f₃ _ (by omega),
          f₂ _ (by omega), v₁, Expr.eval]
      · intro l hl
        rw [get_putLocal, ite_eq_right (by omega), f₃ _ (by omega), f₂ _ (by omega), f₁ _ hl]

private theorem Here.move (h : Here a m pc S vs j) (p : UInt64) :
    Here {a with pc := p} m p S vs j :=
  ⟨h.memory,rfl,h.stack,h.locals,h.link,h.high,h.room⟩

private theorem nonzero {n : Nat} (lt : n+1 < 2^64) : (n+1).toUInt64 ≠ 0 := by
  intro eq
  have := congrArg UInt64.toNat eq
  simp [Nat.toUInt64] at this
  omega

private theorem dec (n : Nat) : (n+1).toUInt64 - 1 = n.toUInt64 := by
  rw [Nat.toUInt64, UInt64.ofNat_add]
  exact UInt64.add_sub_cancel _ _

private theorem Here.fall (h : Here a m pc S vs j) {i off}
    (e : CodeAt m pc (.branch false .Z .fwd (reg i) off)) (hi : i < 32)
    (nz : vs[i]?.getD 0 ≠ 0) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (pc+4) S vs j := by
  have t := archStep_branch_notTaken (h.code e) (by rw [h.read hi]; exact decide_eq_false nz)
  rw [h.location] at t
  exact ⟨_, .one t, h.move _⟩

private theorem Here.zero (h : Here a m pc S vs j) {i off}
    (e : CodeAt m pc (.branch false .Z .fwd (reg i) off)) (hi : i < 32)
    (z : vs[i]?.getD 0 = 0) :
    ∃ b, Steps archStep a b ⟨3,0⟩ ∧ Here b m (relativeTarget pc .fwd 16 off.toUInt64) S vs j := by
  have t := archStep_branch_taken (h.code e) (by rw [h.read hi, z]; rfl)
  rw [h.location] at t
  exact ⟨_, .one t, h.move _⟩

private theorem saveLink (x y : UInt64) : putLocal [x] 1 y = [x,y] := rfl
private theorem passArg (x y z : UInt64) : putLocal [x,y] 3 z = [x,y,0,z] := rfl
private theorem setAcc (x y z : UInt64) : putLocal [x,y] 0 z = [z,y] := rfl
private theorem setCount (x y z : UInt64) : putLocal [x,y] 1 z = [x,z] := rfl
private theorem fstReg (x y : UInt64) : ([x,y] : List UInt64)[0]?.getD 0 = x := rfl
private theorem sndReg (x y : UInt64) : ([x,y] : List UInt64)[1]?.getD 0 = y := rfl

/-- All four boundaries of a positive iteration have the entry depth,
including the backward jump. This also holds inside an arbitrary caller. -/
theorem tail_iteration {n count : Nat} {acc : UInt64}
    (code : BlockAt m 0x100 (loopCode count))
    (h : Here a m 0x114 S [acc,(n+1).toUInt64] j) (lt : n+1 < 2^64) :
    ∃ b, Steps archStep a b ⟨4,0⟩ ∧ Here b m 0x114 S [acc + (n+1).toUInt64,n.toUInt64] j ∧
      savedDepth b.regs.stack = savedDepth a.regs.stack := by
  obtain ⟨_,s₁,h₁⟩ := h.fall (code 5 (by simp [loopCode, literal])) (by decide)
    (nonzero lt)
  obtain ⟨_,s₂,h₂⟩ := h₁.bin .add (code 6 (by simp [loopCode, literal])) (by decide) (by decide)
    (h₁.read (i := 1) (by decide))
  obtain ⟨a₃,s₃,h₃⟩ := h₂.bin .sub (code 7 (by simp [loopCode, literal])) (by decide)
    (by decide) (v := 1) rfl
  simp only [setAcc, setCount, fstReg, sndReg, Bin.eval] at h₃
  have h₃ : Here a₃ m 0x120 S [acc + (n+1).toUInt64,(n+1).toUInt64 - 1] j := h₃
  rw [dec] at h₃
  have jump := archStep_tail_jmp_abi (h₃.code (code 8 (by simp [loopCode, literal])))
  have eq := jump.step
  rw [h₃.location] at eq
  refine ⟨_, ((s₁.trans s₂).trans s₃).trans (.one eq), h₃.move _, ?_⟩
  exact jump.depth.trans (by rw [h₃.stack, h.stack])

private theorem tail {count : Nat} (code : BlockAt m 0x100 (loopCode count))
    (n : Nat) (lt : n < 2^64) (acc : UInt64) (h : Here a m 0x114 S [acc,n.toUInt64] j) :
    ∃ b, Steps archStep a b ⟨3 + 4*n,0⟩ ∧ Here b m 0x124 S [acc + sum n,0] j := by
  let I (s : ArchState) (d : Cost) : Prop :=
    ∃ k acc', k ≤ n ∧ Here s m 0x114 S [acc', k.toUInt64] j ∧
      acc' + sum k = acc + sum n ∧ d = ⟨4 * (n - k), 0⟩
  let Exit (s : ArchState) (d : Cost) : Prop :=
    Here s m 0x124 S [acc + sum n, 0] j ∧ d = ⟨3 + 4 * n, 0⟩
  obtain ⟨b, c, steps, hb, hc⟩ := Steps.loop_nat (M := archStep)
    (rank := fun s => (s.regs.locals[1]?.getD 0).toNat) I Exit (by
      rintro s d ⟨k, acc', hle, hs, hsum, rfl⟩
      cases k with
      | zero =>
        right
        obtain ⟨b, step, hb⟩ := hs.zero (code 5 (by simp [loopCode, literal])) (by decide) rfl
        rw [sum, UInt64.add_zero] at hsum
        rw [hsum] at hb
        exact ⟨b, ⟨3, 0⟩, step, hb, Cost.ext (by change 4 * (n - 0) + 3 = 3 + 4 * n; omega) rfl⟩
      | succ k =>
        left
        have hlt : k + 1 < 2 ^ 64 := by omega
        obtain ⟨b, step, hb, _⟩ := tail_iteration code hs hlt
        refine ⟨b, ⟨4, 0⟩, step, ⟨k, acc' + (k + 1).toUInt64, by omega, hb, ?_, ?_⟩, ?_⟩
        · rw [UInt64.add_assoc, ← sum]; exact hsum
        · exact Cost.ext (by change 4 * (n - (k + 1)) + 4 = 4 * (n - k); omega) rfl
        · rw [hb.locals, hs.locals]
          simp [Nat.toUInt64, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)])
    (d := 0) ⟨n, acc, Nat.le_refl _, h, rfl, Cost.ext (by change 0 = 4 * (n - n); simp) rfl⟩
  rw [Cost.zero_add] at hc
  exact ⟨b, hc ▸ steps, hb⟩

private theorem Here.push (h : Here a m pc S vs j) {dir i off}
    (e : CodeAt m pc (.pushj dir (reg i) off)) (f : SavedFrame) (v : UInt64)
    (hi : i ≤ 2) (sz : vs.length = i+2)
    (save : vs.take i = f.saved) (arg : vs.drop (i+1) = [v])
    (room : savedDepth (f :: S) + 32 ≤ stackCapOctas) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (relativeTarget pc dir 16 off.toUInt64) (f :: S) [v] (pc+4) := by
  have ix := idx (show i < 32 by omega)
  have budget : StackBudget S 32 := h.room
  have call : CallFrame a.regs (reg i) S [v] := by
    refine ⟨h.stack, ?_, ?_, budget.call_depth (Rcallee := 1) (by omega) (by decide)⟩
    · rw [h.locals, sz]; change _ + 1 ≤ _; omega
    · rw [h.locals, ix, arg]; rfl
  have sf : CallFrame.frame a.regs (reg i) = f := by
    cases f
    simp only [CallFrame.frame, h.locals, ix, save]
  have step := (archStep_pushj_abi (h.code e) call).1
  rw [h.location] at step
  refine ⟨_, .one step, h.memory,rfl,?_,?_,rfl,h.high,room⟩
  · exact congrArg (· :: S) sf
  · simp only [CallFrame.callee, h.locals, ix, arg]

private theorem Here.pop {f : SavedFrame} {v : UInt64} {rest : List UInt64}
    (h : Here a m pc (f :: S) ([v] ++ rest) j) (e : CodeAt m pc (.pop 1 0))
    (fit : f.saved.length ≤ 2) :
    ∃ b, Steps archStep a b ⟨3,0⟩ ∧ Here b m j S (f.saved ++ [v]) j := by
  obtain ⟨_,step,st,loc,_,_⟩ := archStep_pop_one_abi (h.code e) h.stack
    (v := v) (dead := rest) h.locals (by have := a.regs.hG_lo; omega)
  have := h.room
  rw [savedDepth] at this
  exact ⟨_,.one step,h.memory,by simpa using h.link,st,loc,h.link,h.high,by omega⟩

private theorem Here.getLink (h : Here a m pc S vs j)
    (e : CodeAt m pc (.get (reg 1) .rJ)) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (pc+4) S (putLocal vs 1 j) j := by
  obtain ⟨_,al,_,wr,st,loc⟩ := h.dest (show 1 < 32 by decide) j
  rw [← h.link] at wr
  exact ⟨_, .one (archStep_get_ord (h.code e) rfl al wr), h.memory,
    congrArg (· + 4) h.location,st,loc,h.link,h.high,h.room⟩

private theorem Here.restore (h : Here a m pc S vs j)
    (e : CodeAt m pc (.put .rJ (.reg (reg 1)))) :
    ∃ b, Steps archStep a b ⟨1,0⟩ ∧ Here b m (pc+4) S vs (vs[1]?.getD 0) := by
  have step := archStep_put_ord (k := .rJ) (h.code e) rfl
  rw [src, h.read (by decide)] at step
  exact ⟨_, .one step, h.memory,congrArg (· + 4) h.location,h.stack,h.locals,
    rfl, h.high, h.room⟩

/-- The caller supplies the frame and the continuation address. Each
inductive descent consumes exactly three octas of the remaining budget. -/
private theorem recurse {count : Nat} (code : BlockAt m 0x100 (calls count))
    (n : Nat) (f : SavedFrame) (fit : f.saved.length ≤ 2)
    (room : savedDepth (f :: S) + 3*n + 32 ≤ stackCapOctas)
    (h : Here a m 0x118 (f :: S) [n.toUInt64] j) :
    ∃ b, Steps archStep a b ⟨6+9*n,0⟩ ∧ Here b m j S (f.saved ++ [sum n]) j := by
  induction n generalizing f a S j with
  | zero =>
    obtain ⟨_,s,t⟩ := h.zero (code 6 (by simp [calls,literal])) (by decide) rfl
    obtain ⟨_,u,v⟩ := Here.pop (rest := []) (v := 0) t (code 12 (by simp [calls,literal])) fit
    exact ⟨_,s.trans u,v⟩
  | succ n ih =>
    have lt : n+1 < 2^64 := by unfold stackCapOctas at room; omega
    obtain ⟨_,s₁,h₁⟩ := h.fall (code 6 (by simp [calls,literal])) (by decide) (nonzero lt)
    obtain ⟨_,s₂,h₂⟩ := h₁.getLink (code 7 (by simp [calls,literal]))
    obtain ⟨a₃,s₃,h₃⟩ := h₂.bin .sub (code 8 (by simp [calls,literal])) (by decide) (by decide)
      (v := 1) rfl
    simp only [saveLink, passArg, fstReg, Bin.eval] at h₃
    have h₃ : Here a₃ m 0x124 (f :: S) [(n+1).toUInt64,j,0,(n+1).toUInt64 - 1] j := h₃
    rw [dec] at h₃
    let frame : SavedFrame := ⟨[(n+1).toUInt64,j], by change 2 ≤ 255; decide⟩
    have dep : savedDepth (frame :: f :: S) = savedDepth (f :: S) + 2 + 1 := rfl
    obtain ⟨_,s₄,h₄⟩ := h₃.push (code 9 (by simp [calls,literal])) frame n.toUInt64
      (by decide) rfl rfl rfl (by omega)
    obtain ⟨a₅,s₅,h₅⟩ := ih frame (Nat.le_refl 2) (by omega) h₄
    have h₅ : Here a₅ m 0x128 (f :: S) [(n+1).toUInt64,j,sum n] 0x128 := h₅
    obtain ⟨_,s₆,h₆⟩ := h₅.restore (code 10 (by simp [calls,literal]))
    obtain ⟨_,s₇,h₇⟩ := h₆.bin .add (code 11 (by simp [calls,literal])) (by decide) (by decide)
      (h₆.read (i := 2) (by decide))
    obtain ⟨_,s₈,h₈⟩ := Here.pop (v := sum (n+1)) (rest := [j,sum n]) h₇
      (code 12 (by simp [calls,literal])) fit
    have steps := ((((((s₁.trans s₂).trans s₃).trans s₄).trans s₅).trans s₆).trans s₇).trans s₈
    rw [show 6+9*(n+1) = 4+(6+9*n)+1+1+3 by omega]
    exact ⟨_,steps,h₈⟩

private theorem computation (p : Program) (fit : ProgramFitsStack p)
    (code : BlockAt m 0x100 (compute p)) {x y : UInt64}
    (h : Here a m 0x100 [] [x,y] j) :
    ∃ b us link, Steps archStep a b ⟨p.computeCost,0⟩ ∧
      Here b m (BlockAt.after 0x100 (compute p)) [] us link ∧ us[0]?.getD 0 = p.eval := by
  cases p with
  | expr e =>
    obtain ⟨_,_,s,t,v,_⟩ := expression levels 0 e h code (by decide)
    exact ⟨_,_,_,s,t,v⟩
  | tailSum n =>
    change BlockAt _ _ (loopCode n) at code
    have load := (code.split (xs := literal 1 n.toUInt64) (ys := (loopCode n).drop 4)).1
    obtain ⟨_,s₁,h₁⟩ := h.literal load (by decide)
    obtain ⟨_,s₂,h₂⟩ := h₁.wyde (code 4 (by simp [loopCode,literal])) (by decide)
    rw [setCount,setAcc] at h₂
    obtain ⟨_,s₃,h₃⟩ := tail code n fit 0 h₂
    rw [UInt64.zero_add] at h₃
    rw [Program.computeCost, show 8+4*n = 5+(3+4*n) by omega]
    exact ⟨_,_,_,(s₁.trans s₂).trans s₃,h₃,rfl⟩
  | recSum n e =>
    rw [compute] at code
    obtain ⟨body,last⟩ := code.split
    obtain ⟨cs,ce⟩ := body.split
    have load := (cs.split (xs := literal 1 n.toUInt64) (ys := (calls n).drop 4)).1
    obtain ⟨_,s₁,h₁⟩ := h.literal load (by decide)
    rw [setCount] at h₁
    let main : SavedFrame := ⟨[],by decide⟩
    obtain ⟨_,s₂,h₂⟩ := h₁.push (cs 4 (by simp [calls,literal])) main n.toUInt64
      (by decide) rfl rfl rfl (by change 1+32 ≤ stackCapOctas; decide)
    obtain ⟨_,s₃,h₃⟩ := recurse (S := []) cs n main (by decide) fit h₂
    have jump := archStep_jmp (h₃.code (cs 5 (by simp [calls,literal])))
    rw [h₃.location] at jump
    obtain ⟨_,_,s₄,h₄,v,f⟩ := expression levels 1 e (h₃.move (BlockAt.after 0x100 (calls n))) ce (by decide)
    rw [BlockAt.after_append] at last
    obtain ⟨_,s₅,h₅⟩ := h₄.bin .add last.head (by decide) (by decide)
      ((h₄.read (i := 1) (by decide)).trans v)
    rw [Program.computeCost, compute, BlockAt.after_append, BlockAt.after_append,
      show 13+9*n+exprCost levels e = 5+(6+9*n)+1+exprCost levels e+1 by omega]
    refine ⟨_,_,_,((((s₁.trans s₂).trans s₃).trans (.one jump)).trans s₄).trans s₅,h₅,?_⟩
    rw [get_putLocal, ite_eq_left rfl, f _ (by decide)]
    rfl

/- The printer owns bytes [0,22) at the base of the data segment. -/
def buf (i : Nat) : UInt64 := 0x2000000000000000 + i.toUInt64

private theorem bufInc (i : Nat) : buf (i+1) = buf i + 1 := by
  simp only [buf,Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc]; rfl

private theorem bufVal {i : Nat} (hi : i ≤ 21) :
    (buf i).toNat = 0x2000000000000000+i := by
  simp [buf, Nat.toUInt64, UInt64.toNat_add]; omega

/-- The scan is stable under every memory change outside the completed suffix. -/
private def Suffix (m : Mem) (i : Nat) (bs : List UInt64) : Prop :=
  ∀ t : Mem, (∀ l, i ≤ l → l ≤ 21 → t.readBE .byte (buf l) = m.readBE .byte (buf l)) →
    ∀ acc, scan t .byte (buf i) acc (bs.length+1) = some (acc.reverse ++ bs)

private theorem newline (m : Mem) :
    Suffix (m.writeBE .wyde (buf 20) 0x0a00) 20 [10] := by
  intro t eq acc
  have lf := eq 20 (by decide) (by decide)
  have zero := eq 21 (by decide) (by decide)
  have bytes : m.writeBE .wyde (buf 20) 0x0a00 = (m.set (buf 20) 10).set (buf 21) 0 := rfl
  rw [bytes] at lf zero
  have read (u : Mem) (p : UInt64) : u.readBE .byte p = (u.get p).toUInt64 := by
    change ((u.get p).toNat + 256*0).toUInt64 = _
    simp
  rw [read ((m.set _ _).set _ _), Mem.get_set, ite_eq_right (by decide),
    Mem.get_set, ite_eq_left rfl] at lf
  rw [read ((m.set _ _).set _ _), Mem.get_set, ite_eq_left rfl] at zero
  change scan t .byte (buf 20) acc (1+1) = _
  rw [scan,lf]
  change scan t .byte (buf 21) (10::acc) 1 = _
  rw [scan,zero]
  exact congrArg some (List.reverse_cons ..)

private theorem prepend {i : Nat} {bs : List UInt64} (h : Suffix m (i+1) bs) (hi : i < 20)
    (v : UInt64) (nz : v ≠ 0) (lt : v.toNat < 256) :
    Suffix (m.writeBE .byte (buf i) v) i (v :: bs) := by
  intro t eq acc
  have hd := eq i (by omega) (by omega)
  rw [Mem.readBE_writeBE] at hd
  have byte : zeroExtend .byte v = v := by
    change (v.toNat % 256).toUInt64 = v
    rw [Nat.mod_eq_of_lt lt]; simp
  rw [byte] at hd
  rw [List.length_cons, scan, hd]
  dsimp only
  rw [ite_eq_right nz]
  change scan t .byte (buf i+1) (v::acc) (bs.length+1) = _
  rw [← bufInc, h t _ (v::acc), List.reverse_cons, List.append_assoc]
  · rfl
  intro l lo bound
  rw [eq l (by omega) bound, Mem.writeBE_preserves_disjoint]
  intro x hx y hy e
  have := congrArg UInt64.toNat e
  rw [show x = 0 by change x < 1 at hx; omega, show y = 0 by change y < 1 at hy; omega] at this
  simp only [show UInt64.ofNat 0 = 0 by rfl, UInt64.add_zero, bufVal bound, bufVal (show i ≤ 21 by omega)] at this
  omega

private theorem keepText (code : BlockAt m pc xs) {i : Nat} (hi : i ≤ 20)
    (w : Width) (v : UInt64) : BlockAt (m.writeBE w (buf i) v) pc xs := by
  apply code.write_outside
  intro n hn x hx y hy eq
  obtain ⟨lo,al,_⟩ := code n hn
  have := congrArg UInt64.toNat eq
  rw [UInt64.toNat_add, UInt64.toNat_add (buf i), bufVal (by omega)] at this
  have : w.byteWidth ≤ 8 := by cases w <;> decide
  simp only [UInt64.toNat_ofNat'] at *
  omega

private theorem Here.store (h : Here a m pc S vs j) {w : Width} {i : Nat} {v : UInt64}
    (e : CodeAt m pc (.store w true (reg 2) (reg 1) (.imm 0)))
    (ptr : vs[1]?.getD 0 = buf i) (val : vs[2]?.getD 0 = v)
    (hi : i ≤ 20) (al : (buf i).toNat % w.byteWidth = 0) :
    ∃ b, Steps archStep a b ⟨1,1⟩ ∧ Here b (m.writeBE w (buf i) v) (pc+4) S vs j := by
  have low : (buf i).toNat < stackBase.toNat := by
    rw [bufVal (by omega)]; simp [stackBase]; omega
  have step := archStep_store (h.code e) (by rw [h.read (by decide),ptr]; simp [src]) al low
  rw [h.read (by decide),val] at step
  exact ⟨_,.one step,by simp only [h.memory],congrArg (· + 4) h.location,
    h.stack,h.locals,h.link,h.high,h.room⟩

private theorem Here.divide (h : Here a m pc S vs j) {n : Nat}
    (val : vs[0]?.getD 0 = n.toUInt64) (lt : n < 2^64)
    (e : CodeAt m pc (.alu .DIVU (reg 0) (reg 0) (.imm 10)))
    (f : CodeAt m (pc+4) (.get (reg 2) .rR)) :
    ∃ b, Steps archStep a b ⟨61,0⟩ ∧ Here b m (pc+4+4) S
      (putLocal (putLocal vs 0 (n/10).toUInt64) 2 (n%10).toUInt64) j := by
  have res : aluResult a .DIVU (reg 0) (.imm 10) =
      ⟨(n/10).toUInt64,.none,some (.rR,(n%10).toUInt64)⟩ := by
    change Exec.evalAlu .DIVU (a.regs.readReg (reg 0)) 10 (a.ordSp.get .rD) = _
    rw [h.read (by decide),val,h.high]
    simp [Exec.evalAlu,divU,Nat.toUInt64, Nat.mod_eq_of_lt lt]
  obtain ⟨_,al,_,wr,st,loc⟩ := h.dest (show 0 < 32 by decide) (n/10).toUInt64
  have step := archStep_alu (h.code e) al (by rw [res]; exact wr)
  rw [res] at step
  have aux {b : ArchState} (s : Steps archStep a b ⟨60,0⟩)
      (t : Here b m (pc+4) S (putLocal vs 0 (n/10).toUInt64) j)
      (r : b.ordSp.get .rR = (n%10).toUInt64) :
      ∃ c, Steps archStep a c ⟨61,0⟩ ∧ Here c m (pc+4+4) S
        (putLocal (putLocal vs 0 (n/10).toUInt64) 2 (n%10).toUInt64) j := by
    obtain ⟨_,al',_,wr',st',loc'⟩ := t.dest (show 2 < 32 by decide) (n%10).toUInt64
    rw [← r] at wr'
    exact ⟨_,s.trans (.one (archStep_get_ord (t.code f) rfl al' wr')),t.memory,
      congrArg (· + 4) t.location,st',loc',t.link,t.high,t.room⟩
  exact aux (.one step)
    ⟨h.memory,congrArg (· + 4) h.location,st,loc,h.link,h.high,h.room⟩ rfl

private theorem digitStep {n k : Nat} (h : Here a m pc S vs j) (code : BlockAt m pc decimalLoop)
    (val : vs[0]?.getD 0 = n.toUInt64) (lt : n < 2^64)
    (ptr : vs[1]?.getD 0 = buf (k+1)) (hi : k < 20) :
    let d := (n%10).toUInt64 + 48
    ∃ b us, Steps archStep a b ⟨64,1⟩ ∧
      Here b (m.writeBE .byte (buf k) d) (pc + 4 * (5 : Nat).toUInt64) S us j ∧
      us[0]?.getD 0 = (n/10).toUInt64 ∧ us[1]?.getD 0 = buf k := by
  obtain ⟨_,s₁,h₁⟩ := h.divide val lt code.head (code.at_index 1 (by decide))
  erw [BlockAt.step_pc pc 1] at h₁
  obtain ⟨_,s₂,h₂⟩ := h₁.bin .add (code.at_index 2 (by decide)) (by decide) (by decide) (v := 48) rfl
  erw [BlockAt.step_pc pc 2] at h₂
  obtain ⟨_,s₃,h₃⟩ := h₂.bin .sub (code.at_index 3 (by decide)) (by decide) (by decide) (v := 1) rfl
  simp only [get_putLocal, Bin.eval, show ¬2 = (1 : Nat) by decide, show ¬0 = (1 : Nat) by decide,
    ↓reduceIte, ptr, bufInc, UInt64.add_sub_cancel, BlockAt.step_pc pc 3] at h₃
  obtain ⟨_,s₄,h₄⟩ := h₃.store (code.at_index 4 (by decide))
    (i := k) (v := (n%10).toUInt64 + 48) (by rw [get_putLocal,ite_eq_left rfl])
    (by rw [get_putLocal,ite_eq_right (by decide),get_putLocal,ite_eq_left rfl]) (by omega)
    (Nat.mod_one _)
  erw [BlockAt.step_pc pc 4] at h₄
  refine ⟨_,_,((s₁.trans s₂).trans s₃).trans s₄,h₄,?_,?_⟩
  · simp only [get_putLocal,show ¬1 = (0 : Nat) by decide,show ¬2 = (0 : Nat) by decide,↓reduceIte]
  · rw [get_putLocal,ite_eq_left rfl]

/-- k counts unused positions before the suffix. Each step fills one,
leaving enough room for the quotient and preserving the loop text. -/
private theorem decimal (k n : Nat) (pos : 0 < k) (hi : k ≤ 20)
    (small : n < 10^k) (lt : n < 2^64) (h : Here a m pc S vs j)
    (code : BlockAt m pc decimalLoop) (val : vs[0]?.getD 0 = n.toUInt64)
    (ptr : vs[1]?.getD 0 = buf k) {bs : List UInt64} (suf : Suffix m k bs) :
    let ds := digits k n
    ∃ b t us i, Steps archStep a b ⟨65*ds.length + 2,ds.length⟩ ∧
      Here b t (pc + 4 * (6 : Nat).toUInt64) S us j ∧ BlockAt t pc decimalLoop ∧
      us[1]?.getD 0 = buf i ∧ i ≤ 20 ∧ Suffix t i (ds ++ bs) := by
  induction k generalizing n a m vs bs with
  | zero => omega
  | succ k ih =>
    let d := (n%10).toUInt64 + 48
    obtain ⟨_,_,s,t,v,p⟩ := digitStep h code val lt ptr (by omega)
    have range : 0 < d.toNat ∧ d.toNat < 256 := by
      simp [d,UInt64.toNat_add,Nat.toUInt64]; omega
    have suf' := prepend suf (by omega) d (by intro e; rw [e] at range; exact Nat.lt_irrefl _ range.1) range.2
    have code' := keepText code (show k ≤ 20 by omega) .byte d
    have test := t.code (code'.at_index 5 (by decide))
    have qlt : n/10 < 2^64 := by omega
    rw [digits]
    dsimp only
    by_cases zero : n/10 = 0
    · rw [ite_eq_left zero]
      have step := archStep_branch_notTaken test (by rw [t.read (by decide), v, zero]; rfl)
      rw [t.location, BlockAt.step_pc pc 5] at step
      exact ⟨_,_,_,_,s.trans (.one step),t.move _,code',p,by omega,suf'⟩
    rw [ite_eq_right zero]
    have nz : (n/10).toUInt64 ≠ 0 := by
      intro eq
      have := congrArg UInt64.toNat eq
      simp [Nat.toUInt64] at this
      omega
    have step := archStep_branch_taken test (by rw [t.read (by decide), v]; exact decide_eq_true nz)
    rw [t.location, relativeTarget_bwd16 pc (by decide) (by decide)] at step
    have qsmall : n/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [Nat.pow_succ] at small)
    obtain ⟨_,_,_,_,u,r,c',p',i',end'⟩ := ih (n/10) (by
      cases k with
      | zero => rw [Nat.pow_zero] at qsmall; omega
      | succ => omega) (by omega) qsmall qlt (t.move pc) code' v p suf'
    rw [List.length_append, List.length_cons,List.length_nil,List.append_assoc]
    generalize (digits k (n/10)).length = len at u ⊢
    rw [show 65*(len+1)+2 = 65+(65*len+2) by omega, Nat.add_comm len 1]
    exact ⟨_,_,_,_,(s.trans (.one step)).trans u,r,c',p',i',end'⟩

private theorem globalWrite (r : ArchRegs) (x : UInt64) :
    r.ensureDest (reg 255) = .ok r ∧
    r.writeReg (reg 255) x = .ok (r.putGlobal 255 x) ∧
    (r.putGlobal 255 x).readReg (reg 255) = x := by
  have g : (reg 255).idx.toNat ≥ r.rG.val := Nat.le_of_lt_succ r.rG.isLt
  obtain ⟨al, wr⟩ := ArchRegs.ensureDest_then_writeReg_global (r := r) (x := reg 255) x g
  exact ⟨al, wr, (r.readReg_putGlobal (x := reg 255) x g (reg 255)).trans (ite_eq_left rfl)⟩

private theorem haltZero (p : Program)
    (code : BlockAt a.mem a.pc [.wyde .SET .L (reg 255) 0, .trap 0 0 0])
    (reply : Int64) (cost : c + ⟨1,0⟩ + ⟨5,0⟩ = p.exactCost) :
    Total archStep W (Result p) a env [.io (.fputs 1 (expectedStdout p)) reply] c := by
  obtain ⟨al,wr,val⟩ := globalWrite a.regs 0
  have step := archStep_wyde code.head al wr
  refine .internal step ?_
  have halt := archStep_trap_halt (a := {a with pc := a.pc+4, regs := a.regs.putGlobal 255 0})
    (code.at_index 1 (by decide))
  change (a.regs.putGlobal 255 0).readReg ⟨255⟩ = 0 at val
  dsimp only at halt
  rw [val] at halt
  exact .halted halt ⟨⟨reply,rfl⟩,rfl,cost⟩

private theorem output (p : Program) (world : AdmitsStdout W env (expectedStdout p))
    (code : BlockAt a.mem a.pc
      [.trap 0 7 1,.wyde .SET .L (reg 255) 0,.trap 0 0 0])
    {i : Nat} (ptr : a.regs.readReg (reg 255) = buf i) (hi : i ≤ 20)
    (suf : Suffix a.mem i (digits 20 p.eval.toNat ++ [10]))
    (cost : c + ⟨5,0⟩ + ⟨1,0⟩ + ⟨5,0⟩ = p.exactCost) :
    Total archStep W (Result p) a env [] c := by
  have ok := suf _ (fun _ _ _ => rfl) []
  rw [List.reverse_nil, List.nil_append] at ok
  have step := archStep_trap_fputs code.head ptr (by
    rw [bufVal (by omega),List.length_append]
    have := digits_length 20 p.eval.toNat
    simp [stackBase]; omega) ok
  refine .io step world ?_
  intro r w _
  exact haltZero (a := (Arch.reply (trapState a 7 1) ⟨5,0⟩ r).state) p code.tail r cost

private theorem printResult (p : Program) (world : AdmitsStdout W env (expectedStdout p))
    (h : Here a m (pc + 4 * (6 : Nat).toUInt64) S vs j) (code : BlockAt m pc decimalLoop)
    {i : Nat} (ptr : vs[1]?.getD 0 = buf i) (hi : i ≤ 20)
    (suf : Suffix m i (digits 20 p.eval.toNat ++ [10]))
    (cost : c + ⟨1,0⟩ + ⟨5,0⟩ + ⟨1,0⟩ + ⟨5,0⟩ = p.exactCost) :
    Total archStep W (Result p) a env [] c := by
  have endCode := (code.split (xs := decimalLoop.take 6) (ys := decimalLoop.drop 6)).2
  obtain ⟨al,wr,val⟩ := globalWrite a.regs (buf i)
  have step := archStep_alu (h.code endCode.head) al (by
    change a.regs.writeReg (reg 255) (a.regs.readReg (reg 1) + 0) = _
    rw [h.read (by decide),ptr,UInt64.add_zero]; exact wr)
  refine .internal step (output p world ?_ val hi ?_ cost)
  · dsimp only
    rw [h.memory,h.location]
    exact endCode.tail
  · exact h.memory.symm ▸ suf

private theorem print (p : Program) (world : AdmitsStdout W env (expectedStdout p))
    (h : Here a m pc S vs j) (code : BlockAt m pc printer) (val : vs[0]?.getD 0 = p.eval) :
    Total archStep W (Result p) a env [] ⟨p.computeCost,0⟩ := by
  rw [printer] at code
  obtain ⟨init,body⟩ := code.split
  obtain ⟨_,s₁,h₁⟩ := h.wyde init.head (by decide)
  obtain ⟨_,s₂,h₂⟩ := h₁.wyde (init.at_index 1 (by decide)) (by decide)
  erw [BlockAt.step_pc pc 1] at h₂
  obtain ⟨_,s₃,h₃⟩ := h₂.wyde (init.at_index 2 (by decide)) (by decide)
  simp only [get_putLocal,↓reduceIte,BlockAt.step_pc pc 2] at h₃
  obtain ⟨_,s₄,h₄⟩ := h₃.store (init.at_index 3 (by decide)) (i := 20) (v := 0x0a00)
    (by rw [get_putLocal,ite_eq_right (by decide),get_putLocal,ite_eq_left rfl]; rfl)
    (by rw [get_putLocal,ite_eq_left rfl]; rfl) (by decide) (by decide)
  have body' := keepText body (show 20 ≤ 20 by decide) .wyde 0x0a00
  erw [BlockAt.step_pc pc 3] at h₄
  have lt := p.eval.toNat_lt
  obtain ⟨_,_,_,_,s₅,h₅,c,ptr,hi,suf⟩ := decimal 20 p.eval.toNat (by decide) (by decide)
    (by omega) lt h₄ body'
    (by simp only [get_putLocal,show ¬2 = (0 : Nat) by decide,show ¬1 = (0 : Nat) by decide,
        ↓reduceIte,val]; simp)
    (by rw [get_putLocal,ite_eq_right (by decide),get_putLocal,ite_eq_left rfl]; rfl) (newline m)
  apply ((((s₁.trans s₂).trans s₃).trans s₄).trans s₅).toTotal
  apply printResult p world h₅ c ptr hi suf
  apply Cost.ext
  · change p.computeCost + (4 + (65*_ + 2)) + 1 + 5 + 1 + 5 = p.computeCost + (18 + 65*_)
    omega
  · exact Nat.zero_add (1+(digits 20 p.eval.toNat).length)

/-- Only the entry code and architectural initial conditions are needed.
The data buffer is entirely initialized by the program. -/
theorem demo_arch_total (p : Program) (fit : ProgramFitsStack p)
    (W : World ω) (env : ω) (world : AdmitsStdout W env (expectedStdout p))
    (a : ArchState) (code : BlockAt a.mem 0x100 (compileCode p))
    (entry : a.pc = 0x100)
    (ord : a.ordSp = {}) (empty : a.regs.stack = []) (size : a.regs.locals.length = 2) :
    Total archStep W (Result p) a env [] 0 := by
  obtain ⟨x,y,locals⟩ : ∃ x y, a.regs.locals = [x,y] := by
    match a.regs.locals, size with
    | [x,y], _ => exact ⟨x,y,rfl⟩
  have init : Here a a.mem 0x100 [] [x,y] 0 :=
    ⟨rfl,entry,empty,locals,by rw [ord]; rfl,
      by rw [ord]; rfl,by decide⟩
  obtain ⟨c,out⟩ := code.split
  obtain ⟨_,_,_,s,h,v⟩ := computation p fit c init
  apply s.toTotal
  rw [Cost.zero_add]
  exact print p world h out v

end MMIXDemo
