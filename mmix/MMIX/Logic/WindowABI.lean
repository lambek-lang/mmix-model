import MMIX.Logic.StepLemmas

namespace MMIX.Logic
open ISA Sem

/-- The caller owns a prefix of H live registers, a hole X = H, and
an argument slice. Any suffix after the arguments is also visible. -/
structure CallFrame (r : ArchRegs) (x : Reg) (S : List SavedFrame) (args : List UInt64) : Prop where
  stack : r.stack = S
  live : x.idx.toNat + 1 + args.length ≤ r.locals.length
  slice : (r.locals.drop (x.idx.toNat + 1)).take args.length = args
  depth : savedDepth S + x.idx.toNat + 1 < stackCapOctas

variable {a : ArchState} {r : ArchRegs} {x y : Reg} {z : OpSrc}
  {dir : Dir} {yz : UInt16} {S : List SavedFrame} {args : List UInt64}

namespace CallFrame

theorem fit (h : CallFrame r x S args) : x.idx.toNat + args.length < r.rG.val := by
  have bound := Nat.le_trans h.live r.hL_le
  omega

theorem localHole (h : CallFrame r x S args) : x.idx.toNat < r.rG.val :=
  Nat.lt_of_le_of_lt (Nat.le_add_right ..) h.fit

theorem capacity (h : CallFrame r x S args) :
    savedDepth S + x.idx.toNat + 1 + (r.locals.length - (x.idx.toNat + 1)) ≤ stackCapOctas := by
  have le : x.idx.toNat + 1 ≤ r.locals.length := Nat.le_trans (Nat.le_add_right ..) h.live
  rw [Nat.add_assoc (savedDepth S) x.idx.toNat 1, Nat.add_assoc, Nat.add_sub_of_le le, ← h.stack]
  exact r.hCap

def frame (r : ArchRegs) (x : Reg) : SavedFrame :=
  ⟨r.locals.take x.idx.toNat, by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_lt_succ x.idx.toNat_lt)⟩

theorem frame_size (h : CallFrame r x S args) : (frame r x).saved.length = x.idx.toNat := by
  have le : x.idx.toNat ≤ r.locals.length :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right ..) h.live)
  rw [frame, List.length_take, Nat.min_eq_left le]

def callee (h : CallFrame r x S args) : ArchRegs :=
  {r with
    stack := frame r x :: S
    locals := r.locals.drop (x.idx.toNat + 1)
    hL_le := by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) r.hL_le
    hDepth := by rw [savedDepth, h.frame_size]; exact h.depth
    hCap := by rw [savedDepth, h.frame_size, List.length_drop]; exact h.capacity}

theorem arguments (h : CallFrame r x S args) : h.callee.locals.take args.length = args :=
  h.slice

private theorem allocated (h : CallFrame r x S args) : r.ensureDest x = .ok r := by
  have n : x.idx.toNat + 1 - r.locals.length = 0 := by have := h.live; omega
  have lt := h.localHole
  simp only [ArchRegs.ensureDest, dite_eq_right (Nat.not_le_of_lt lt), n, Nat.add_zero,
    dite_eq_left r.hCap, List.replicate_zero, List.append_nil]

private theorem push (h : CallFrame r x S args) : r.pushWindow x = .ok h.callee := by
  have lt := h.localHole
  have live := h.live
  simp only [ArchRegs.pushWindow, ite_eq_right (Nat.not_le_of_lt lt),
    ite_eq_right (show ¬(x.idx.toNat < r.rG.val ∧ r.locals.length ≤ x.idx.toNat) by omega)]
  split
  · apply congrArg Except.ok
    simp only [callee, frame, h.stack]
  · rename_i fail
    exfalso
    apply fail
    simp only [savedDepth, List.length_take, List.length_drop,
      Nat.min_eq_left (show x.idx.toNat ≤ r.locals.length by omega), h.stack]
    exact ⟨h.depth, h.capacity⟩

end CallFrame

private theorem runPush (s : ArchState) (x : Reg) (t : ArchRegs)
    (ok : s.regs.pushWindow x = .ok t) :
    runArch (α := Unit) (request (.pushWindow x)) s = .ok () {s with regs := t} := by
  rw [runArch_request, Arch.evalReq, ok]; rfl

theorem archStep_pushj_abi (code : CodeAt a.mem a.pc (.pushj dir x yz))
    (h : CallFrame a.regs x S args) :
    archStep a = .next {a with
      pc := relativeTarget a.pc dir 16 yz.toUInt64
      regs := h.callee, ordSp := a.ordSp.set .rJ (a.pc+4)} ⟨1,0⟩ ∧
    h.callee.locals.take args.length = args := by
  refine ⟨?_, h.arguments⟩
  rw [archStep_of_codeAt code]
  simp only [execInstr, Exec.push, bind, runArch_bind, runEnsure, h.allocated, Arch.update,
    runPush a x _ h.push, runWriteSp, Exec.normal, runArch_ret]
  rfl

theorem archStep_pushgo_abi (code : CodeAt a.mem a.pc (.pushgo x y z))
    (h : CallFrame a.regs x S args) :
    archStep a = .next {a with
      pc := a.regs.readReg y + src a z
      regs := h.callee, ordSp := a.ordSp.set .rJ (a.pc+4)} ⟨3,0⟩ ∧
    h.callee.locals.take args.length = args := by
  refine ⟨?_, h.arguments⟩
  rw [archStep_of_codeAt code]
  simp only [execInstr, Exec.push, bind, runArch_bind, runArch_readYZ, runEnsure, h.allocated,
    Arch.update, runPush a x _ h.push, runWriteSp, Exec.normal, runArch_ret]
  rfl

variable {f : SavedFrame} {m : UInt8} {v : UInt64} {rest dead : List UInt64}

/-- Only the proofs of the register bounds are existentially hidden.
All fields of the successor are determined. -/
def ReturnStepAt (a : ArchState) (S : List SavedFrame) (values : List UInt64) (yz : UInt16) : Prop :=
  ∃ r : ArchRegs, archStep a = .next {a with pc := a.ordSp.get .rJ + 4 * yz.toUInt64, regs := r} ⟨3,0⟩ ∧
    r.stack = S ∧ r.locals = values ∧ r.rG = a.regs.rG ∧ r.globals = a.regs.globals

abbrev ReturnStep (a : ArchState) (S : List SavedFrame) (values : List UInt64) : Prop :=
  ReturnStepAt a S values 0

private theorem pop (code : CodeAt a.mem a.pc (.pop m yz))
    (stack : a.regs.stack = f :: S) (values : List UInt64)
    (eq : ArchRegs.restored f a.regs.locals a.regs.rG.val m.toNat = values) :
    ReturnStepAt a S values yz := by
  have ok : ∃ t, a.regs.popWindow m = .ok t ∧ t.stack = S ∧ t.locals = values ∧
      t.rG = a.regs.rG ∧ t.globals = a.regs.globals := by
    unfold ArchRegs.popWindow
    split
    · simp_all
    · rename_i g fs e
      rw [stack] at e
      cases e
      exact ⟨_, rfl, rfl, eq, rfl, rfl⟩
  obtain ⟨t, h, out⟩ := ok
  refine ⟨t, ?_, out⟩
  have step : runArch (α := Unit) (request (.popWindow m)) a = .ok () {a with regs := t} := by
    rw [runArch_request, Arch.evalReq, h]; rfl
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, step, runReadSp, Exec.normal, runArch_ret]
  rfl

/-- The principal result occupies the last returned callee register.
POP rotates it into the saved hole, ahead of the other results. -/
theorem archStep_pop_multi_abi (code : CodeAt a.mem a.pc (.pop m yz))
    (stack : a.regs.stack = f :: S) (count : m.toNat = rest.length + 1)
    (locals : a.regs.locals = rest ++ [v] ++ dead)
    (fit : f.saved.length + m.toNat ≤ a.regs.rG.val) :
    ReturnStepAt a S (f.saved ++ [v] ++ rest) yz := by
  apply pop code stack
  have returns : ArchRegs.returns a.regs.locals m.toNat = v :: rest := by
    rw [ArchRegs.returns, ite_eq_right (by omega), ArchRegs.principal, ite_eq_left, count,
      Nat.add_sub_cancel, locals]
    · simp only [List.append_assoc]
      rw [List.getElem?_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
      simp [List.take_of_length_le]
    · simp [locals, count]
  rw [ArchRegs.restored, returns, List.take_of_length_le]
  · simp
  · simp only [List.length_append, List.length_cons]
    omega

theorem archStep_pop_one_abi (code : CodeAt a.mem a.pc (.pop 1 yz))
    (stack : a.regs.stack = f :: S) (locals : a.regs.locals = [v] ++ dead)
    (fit : f.saved.length + 1 ≤ a.regs.rG.val) : ReturnStepAt a S (f.saved ++ [v]) yz := by
  simpa using archStep_pop_multi_abi (rest := []) (dead := dead) (v := v)
    code stack rfl (by simpa) fit

/-- The caller prefix must still fit if the callee lowered G. -/
theorem archStep_pop_zero_abi (code : CodeAt a.mem a.pc (.pop 0 yz))
    (stack : a.regs.stack = f :: S) (fit : f.saved.length ≤ a.regs.rG.val) :
    ReturnStepAt a S f.saved yz := by
  apply pop code stack
  simp [ArchRegs.restored, ArchRegs.returns, List.take_of_length_le, fit]

structure TailStep (a b : ArchState) (cost : Cost) : Prop where
  step : archStep a = .next b cost
  stack : b.regs.stack = a.regs.stack
  depth : savedDepth b.regs.stack = savedDepth a.regs.stack
  link : b.ordSp.get .rJ = a.ordSp.get .rJ

theorem archStep_tail_jmp_abi {xyz : BitVec 24}
    (code : CodeAt a.mem a.pc (.jmp dir xyz)) :
    TailStep a {a with pc := relativeTarget a.pc dir 24 xyz.toNat.toUInt64} ⟨1,0⟩ :=
  ⟨archStep_jmp code, rfl, rfl, rfl⟩

theorem archStep_tail_go_abi
    (code : CodeAt a.mem a.pc (.go ⟨255⟩ y z)) :
    TailStep a {a with pc := a.regs.readReg y + src a z, regs := a.regs.putGlobal 255 (a.pc+4)}
      ⟨3,0⟩ := by
  have g : (255 : UInt8).toNat ≥ a.regs.rG.val := Nat.le_of_lt_succ a.regs.rG.isLt
  obtain ⟨alloc, wr⟩ := ArchRegs.ensureDest_then_writeReg_global (r := a.regs) (x := ⟨255⟩) (a.pc+4) g
  exact ⟨archStep_go code alloc wr, rfl, rfl, rfl⟩

theorem archStep_tail_go255_abi
    (code : CodeAt a.mem a.pc (.go ⟨255⟩ y (.imm 0))) :
    TailStep a {a with pc := a.regs.readReg y, regs := a.regs.putGlobal 255 (a.pc+4)} ⟨3,0⟩ := by
  simpa [src] using archStep_tail_go_abi code

/-- Octas available above the saved frames, including the current window. -/
def StackBudget (S : List SavedFrame) (budget : Nat) : Prop :=
  savedDepth S + budget ≤ stackCapOctas

namespace StackBudget
variable {R R₁ R₂ H L Rcallee : Nat}

theorem mono (h : R₁ ≤ R₂) (hb : StackBudget S R₂) : StackBudget S R₁ :=
  Nat.le_trans (Nat.add_le_add_left h _) hb

theorem call_depth (hb : StackBudget S R) (hfit : H + 1 + Rcallee ≤ R)
    (hpos : 0 < Rcallee) : savedDepth S + H + 1 < stackCapOctas := by
  unfold StackBudget at hb
  omega

theorem call_callee (hb : StackBudget S R) (hfit : f.saved.length + 1 + Rcallee ≤ R) :
    StackBudget (f :: S) Rcallee := by
  simpa only [StackBudget, savedDepth, Nat.add_assoc] using mono hfit hb

/-- The caller must cover both the hole and the live window. The suffix
above the hole becomes the callee's window without being charged twice. -/
theorem call_capacity (hb : StackBudget S R) (hfit : H + 1 ≤ R ∧ L ≤ R) :
    savedDepth S + H + 1 + (L - (H + 1)) ≤ stackCapOctas := by
  unfold StackBudget at hb
  omega

theorem tail {b : ArchState} {c : Cost} (ht : TailStep a b c) (hb : StackBudget a.regs.stack R) :
    StackBudget b.regs.stack R := by rwa [ht.stack]

end StackBudget
end MMIX.Logic
