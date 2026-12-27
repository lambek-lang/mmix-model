import MMIX.ISA.CodecLemmas
import MMIX.Sem.ArchHandler
import MMIX.Logic.WpSound

namespace MMIX.Logic
open ISA Sem Arith

def CodeAt (m : Mem) (pc : UInt64) (i : Instr) : Prop :=
  pc.toNat < 0x2000000000000000 ∧ pc.toNat % 4 = 0 ∧
  m.readBE .tetra pc = (encodeWord (encodeInstr i)).toUInt64

def BlockAt (m : Mem) (pc : UInt64) (is : List Instr) : Prop :=
  ∀ k (hk : k < is.length), CodeAt m (pc+4*k.toUInt64) is[k]

/-- Encoded 16-bit backward displacement of `k` tetras (`0 < k ≤ 65536`). -/
def relBwd16 (k : Nat) : UInt16 := (65536 - k).toUInt16

/-- Encoded 24-bit backward displacement of `k` tetras (`0 < k ≤ 16777216`). -/
def relBwd24 (k : Nat) : BitVec 24 := BitVec.ofNat 24 (16777216 - k)

theorem relativeTarget_bwd16 (pc : UInt64) {k : Nat} (hk : 0 < k) (hhi : k ≤ 65536) :
    relativeTarget (pc + 4 * k.toUInt64) .bwd 16 (relBwd16 k).toUInt64 = pc := by
  have sub : (relBwd16 k).toUInt64 - (2 ^ 16 : Nat).toUInt64 = -k.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [relBwd16, Nat.toUInt16, Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_neg, UInt64.size]
    omega
  simp only [relativeTarget, sub, UInt64.mul_neg, UInt64.add_neg_eq_sub, UInt64.add_sub_cancel]

theorem relativeTarget_bwd24 (pc : UInt64) {k : Nat} (hk : 0 < k) (hhi : k ≤ 16777216) :
    relativeTarget (pc + 4 * k.toUInt64) .bwd 24 (relBwd24 k).toNat.toUInt64 = pc := by
  have sub : (relBwd24 k).toNat.toUInt64 - (2 ^ 24 : Nat).toUInt64 = -k.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [relBwd24, Nat.toUInt64, UInt64.toNat_sub, UInt64.toNat_neg, UInt64.size]
    omega
  simp only [relativeTarget, sub, UInt64.mul_neg, UInt64.add_neg_eq_sub, UInt64.add_sub_cancel]

export MMIX (putLocal get_putLocal putLocal_putLocal length_putLocal)

namespace BlockAt
variable {m : Mem} {pc : UInt64} {xs ys : List Instr}

def after (pc : UInt64) (xs : List Instr) : UInt64 := pc + 4 * xs.length.toUInt64

theorem after_nil (pc : UInt64) : after pc [] = pc := by simp [after]

theorem step_pc (pc : UInt64) (k : Nat) :
    pc + 4 * k.toUInt64 + 4 = pc + 4 * (k + 1).toUInt64 := by
  simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc]
  rfl

theorem after_cons (pc : UInt64) (i : Instr) (xs : List Instr) :
    after pc (i :: xs) = after (pc + 4) xs := by
  rw [after, List.length_cons, ← step_pc, after, UInt64.add_assoc, UInt64.add_comm _ 4,
    ← UInt64.add_assoc]

theorem after_append (pc : UInt64) (xs ys : List Instr) :
    after pc (xs ++ ys) = after (after pc xs) ys := by
  simp only [after, List.length_append, Nat.toUInt64, UInt64.ofNat_add, UInt64.mul_add,
    UInt64.add_assoc]

theorem nil : BlockAt m pc [] := fun _ h => nomatch h

theorem codeAt_of_getElem (h : BlockAt m pc xs) (i : Nat) (hi : i < xs.length) :
    CodeAt m (pc+4*i.toUInt64) xs[i] := h i hi

theorem at_index (h : BlockAt m pc xs) (k : Nat) (hk : k < xs.length) :
    CodeAt m (pc + 4 * k.toUInt64) xs[k] := h.codeAt_of_getElem k hk

theorem codeAt_zero (h : BlockAt m pc xs) (hk : 0 < xs.length) : CodeAt m pc xs[0] := by
  simpa using h.at_index 0 hk

theorem split (h : BlockAt m pc (xs ++ ys)) :
    BlockAt m pc xs ∧ BlockAt m (after pc xs) ys := by
  constructor
  · intro i hi
    have := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this
  intro i hi
  have := h (xs.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa only [Nat.add_sub_cancel_left, after, Nat.toUInt64, UInt64.ofNat_add, UInt64.mul_add,
    UInt64.add_assoc] using this

theorem head {i : Instr} (h : BlockAt m pc (i :: xs)) : CodeAt m pc i :=
  h.codeAt_zero (Nat.zero_lt_succ _)

theorem tail {i : Instr} (h : BlockAt m pc (i :: xs)) : BlockAt m (pc + 4) xs := by
  simpa [after] using (split (xs := [i]) (ys := xs) h).2

theorem append (a : BlockAt m pc xs) (b : BlockAt m (pc+4*xs.length.toUInt64) ys) :
    BlockAt m pc (xs ++ ys) := by
  intro i hi
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt]; exact a i lt
  rw [List.getElem_append_right (by omega)]
  rw [List.length_append] at hi
  have t := b (i-xs.length) (by omega)
  rw [UInt64.add_assoc, ← UInt64.mul_add, show xs.length.toUInt64 + (i-xs.length).toUInt64 =
      i.toUInt64 by simp only [Nat.toUInt64, ← UInt64.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_gt lt)]] at t
  exact t

theorem cons {i : Instr} (a : CodeAt m pc i) (b : BlockAt m (pc+4) xs) :
    BlockAt m pc (i :: xs) := by
  apply append (xs := [i]) _ (by simpa using b)
  intro k hk
  have : k = 0 := by simp at hk; omega
  subst k; simpa

theorem of_agreesOn {F : UInt64 → Prop} {n : Mem} (h : BlockAt m pc xs) (eq : Mem.AgreesOn F n m)
    (cover : ∀ i < xs.length, ∀ j < 4, F (pc + 4 * i.toUInt64 + UInt64.ofNat j)) :
    BlockAt n pc xs := by
  intro i hi
  obtain ⟨lt, al, code⟩ := h i hi
  exact ⟨lt, al, (eq.readBE .tetra _ (cover i hi)).trans code⟩

/-- Modular byte disjointness also covers stores wrapping at the word boundary. -/
theorem write_outside (h : BlockAt m pc xs) (w : Width) (p v : UInt64)
    (out : ∀ i < xs.length, ∀ j < 4, ∀ k < w.byteWidth,
      pc+4*i.toUInt64+UInt64.ofNat j ≠ p+UInt64.ofNat k) :
    BlockAt (m.writeBE w p v) pc xs := by
  intro i hi
  obtain ⟨lt, al, eq⟩ := h i hi
  exact ⟨lt, al, (Mem.writeBE_preserves_disjoint m w .tetra p (pc+4*i.toUInt64) v (out i hi)).trans eq⟩
end BlockAt

variable {a : ArchState} {i : Instr}

theorem runArch_bind {α β} (p : StepProg α) (k : α → StepProg β) (s : ArchState) :
    runArch (p.bind k) s =
      match runArch p s with
      | .ok x t => runArch (k x) t
      | .fault e t => .fault e t
      | .unsupported e t => .unsupported e t := by
  simp only [runArch]
  rw [runProg_bind]
  cases runProg archAlgebra p s <;> rfl

theorem runArch_ret {α} (x : α) (s : ArchState) : runArch (.ret x) s = .ok x s := rfl

theorem runArch_request (q : Req) (s : ArchState) :
    runArch (request q) s = Arch.evalReq q s :=
  runProg_request archAlgebra q s

def finish (i : Instr) : Outcome ArchState InstrOutcome → Boundary ArchState
  | .fault e t => .fault e t
  | .unsupported e _ => .unsupported e
  | .ok out t => Arch.retire t (out.cost i) out

theorem archStep_of_codeAt (code : CodeAt a.mem a.pc i) :
    archStep a = finish i (runArch (execInstr a.pc i) a) := by
  obtain ⟨lt, al, eq⟩ := code
  have fetch : runArch (request (.fetchTetra a.pc)) a =
      .ok (encodeWord (encodeInstr i)) a := by
    rw [runArch_request, Arch.evalReq, ite_eq_right, alignAddr_of_aligned _ _ al, eq]
    · simp
    · exact Nat.not_le_of_lt lt ∘ UInt64.le_iff_toNat_le.mp
  rw [archStep]
  simp only [fetchAndExec, bind, pure, runArch_bind, fetch, decodeWord_encodeWord,
    parseInstr_encodeInstr, runArch_ret]
  cases runArch (execInstr a.pc i) a with
  | ok out t => rfl
  | _ => rfl

/-- Bridge request-level `WpProg` to machine-level `WpStep` for normal
non-trapping instructions. -/
theorem wpStep_of_wpProg_normal {ω : Type} {W : World ω} {w : ω} {P : StepPost ArchState ω}
    (code : CodeAt a.mem a.pc i)
    (h : WpProg archAlgebra (execInstr a.pc i) (fun out t =>
      match out with
      | .normal pc ev facts _ _ =>
        P (.running { t with pc, rA := t.rA.logEvents ev } w) [] (instructionCost i facts)
      | .trap .. | .trip .. | .resume => False) a) :
    WpStep archStep W P a w := by
  obtain ⟨out, t, hrun, hp⟩ := wpProg_iff.mp h
  rw [WpStep, archStep_of_codeAt code]
  have hrun' : runArch (execInstr a.pc i) a = .ok out t := hrun
  rw [hrun']
  cases out with
  | normal pc ev facts y z => exact hp
  | trap | trip | resume => exact False.elim hp

def src (a : ArchState) : OpSrc → UInt64
  | .imm v => v.toUInt64
  | .reg x => a.regs.readReg x

theorem runArch_readZ (a : ArchState) (z : OpSrc) : runArch (readZ z) a = .ok (src a z) a := by
  cases z <;> rfl

theorem runArch_readYZ (a : ArchState) (y : Reg) (z : OpSrc) :
    runArch (readYZ y z) a = .ok (a.regs.readReg y, src a z) a := by cases z <;> rfl

variable {x y : Reg} {z : OpSrc} {dir : Dir} {yz : UInt16} {xyz : BitVec 24}
  {r t : ArchRegs}

theorem archStep_jmp (code : CodeAt a.mem a.pc (.jmp dir xyz)) :
    archStep a = .next {a with pc := relativeTarget a.pc dir 24 xyz.toNat.toUInt64} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]; rfl

theorem runEnsure (s : ArchState) (x : Reg) :
    runArch (α := Unit) (request (.ensureDest x)) s =
    Arch.update s (s.regs.ensureDest x) := runArch_request _ _

theorem runWrite (s : ArchState) (x : Reg) (v : UInt64) :
    runArch (α := Unit) (request (.writeReg x v)) s =
    Arch.update s (s.regs.writeReg x v) := runArch_request _ _

theorem archStep_go (code : CodeAt a.mem a.pc (.go x y z))
    (alloc : a.regs.ensureDest x = .ok r) (wr : r.writeReg x (a.pc+4) = .ok t) :
    archStep a = .next {a with pc := a.regs.readReg y + src a z, regs := t} ⟨3,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readYZ, runEnsure, runWrite,
    Arch.update, alloc, Exec.writeX, wr, Exec.normal, runArch_ret]
  rfl

theorem archStep_geta (code : CodeAt a.mem a.pc (.geta dir x yz))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (relativeTarget a.pc dir 16 yz.toUInt64) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runEnsure, runWrite,
    Arch.update, alloc, Exec.writeX, wr, Exec.normal, runArch_ret]
  rfl

theorem runRead (s : ArchState) (x : Reg) :
    runArch (α := UInt64) (request (.readReg x)) s = .ok (s.regs.readReg x) s := rfl

theorem runReadSp (s : ArchState) (k : OrdSpecial) :
    runArch (α := UInt64) (request (.readSp k)) s = .ok (s.ordSp.get k) s := rfl

theorem runWriteSp (s : ArchState) (k : OrdSpecial) (v : UInt64) :
    runArch (α := Unit) (request (.writeSp k v)) s =
    .ok () {s with ordSp := s.ordSp.set k v} := rfl

variable {prob zero u : Bool} {c : Cond} {op : WydeOp} {pos : WydePos} {b : UInt8}

theorem archStep_branch_taken
    (code : CodeAt a.mem a.pc (.branch prob c dir x yz))
    (test : evalCond c (a.regs.readReg x) = true) :
    archStep a = .next {a with pc := relativeTarget a.pc dir 16 yz.toUInt64}
      (if prob then ⟨1,0⟩ else ⟨3,0⟩) := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, pure, runArch_bind, runRead, test, runArch_ret, ↓reduceIte]
  cases prob <;> rfl

theorem archStep_branch_notTaken
    (code : CodeAt a.mem a.pc (.branch prob c dir x yz))
    (test : evalCond c (a.regs.readReg x) = false) :
    archStep a = .next {a with pc := a.pc+4} (if prob then ⟨3,0⟩ else ⟨1,0⟩) := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, pure, runArch_bind, runRead, test, runArch_ret, Bool.false_eq_true,
    ↓reduceIte]
  cases prob <;> rfl

theorem archStep_select (code : CodeAt a.mem a.pc (.select zero c x y z))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (if evalCond c (a.regs.readReg y) then src a z
      else if zero then 0 else a.regs.readReg x) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  cases zero <;> simp only [execInstr, Exec.selectValues, bind, pure, runArch_bind, runRead, runArch_readYZ,
    runEnsure, runWrite, Arch.update, alloc, Exec.writeX, Exec.normal, runArch_ret,
    Bool.false_eq_true, ↓reduceIte] at wr ⊢ <;> simp only [wr] <;> rfl

theorem archStep_wyde (code : CodeAt a.mem a.pc (.wyde op pos x yz))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (evalWyde op pos (a.regs.readReg x) yz) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  cases op <;> simp only [execInstr, Exec.wydeValues, bind, pure, runArch_bind, runRead,
    runEnsure, runWrite, Arch.update, alloc, Exec.writeX, Exec.normal, runArch_ret,
    evalWyde, evalWydeCore] at wr ⊢ <;> simp only [wr] <;> rfl

def negResult (u : Bool) (b : UInt8) (v : UInt64) : ArithResult UInt64 :=
  if u then ⟨negU b v, .none⟩ else negS b v

theorem archStep_neg (code : CodeAt a.mem a.pc (.neg u x b z))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (negResult u b (src a z)).val = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t,
      rA := a.rA.logEvents (negResult u b (src a z)).events} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  cases u <;> simp only [execInstr, bind, runArch_bind, runArch_readZ, negResult,
    runEnsure, runWrite, Arch.update, alloc, Exec.writeX, Exec.normal, runArch_ret,
    Bool.false_eq_true, ↓reduceIte] at wr ⊢ <;> simp only [wr] <;> rfl

/-- Operands and epsilon come from the original window, even when X aliases a source. -/
def fpResult (a : ArchState) (op : FloatOp) (y z : Reg) : ArithResult UInt64 :=
  let u := a.regs.readReg y
  let v := a.regs.readReg z
  let eps := a.ordSp.get .rE
  let mode := a.rA.round
  match op with
  | .FCMP => fcmp u v
  | .FUN => «fun» u v
  | .FEQL => feql u v
  | .FADD => fadd u v mode
  | .FSUB => fsub u v mode
  | .FMUL => fmul u v mode
  | .FCMPE => fcmpe u v eps
  | .FUNE => fune u v eps
  | .FEQLE => feqle u v eps
  | .FDIV => fdiv u v mode
  | .FREM => frem u v

private theorem runReadRound (s : ArchState) :
    runArch (α := ActiveRound) (request .readRound) s = .ok s.rA.round s := rfl

private theorem runFp (a : ArchState) (op : FloatOp) (x y z : Reg) :
    runArch (execInstr a.pc (.fp op x y z)) a =
      runArch (do
        request (.ensureDest x)
        let mode' ← request .readRound
        let res := fpResult {a with rA := {a.rA with round := mode'}} op y z
        Exec.writeX (a.pc+4) x res.val res.events (a.regs.readReg y) (a.regs.readReg z)) a := by
  cases op <;> rfl

theorem archStep_fp {op : FloatOp} {z : Reg}
    (code : CodeAt a.mem a.pc (.fp op x y z)) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (fpResult a op y z).val = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, rA := a.rA.logEvents (fpResult a op y z).events}
      (instructionCost (.fp op x y z) {}) := by
  rw [archStep_of_codeAt code, runFp]
  simp only [runEnsure, alloc, runReadRound, Arch.update, Exec.writeX, bind, runArch_bind, runWrite, wr, Exec.normal, runArch_ret]
  rfl

private theorem runRounded (a : ArchState) (x : Reg) (mode : RoundMode) (v : UInt64)
    (f : UInt64 → ActiveRound → ArithResult UInt64) :
    runArch (Exec.roundedValue (a.pc+4) x mode v f) a =
      runArch (do
        request (.ensureDest x)
        let mode' ← request .readRound
        let res := f v (ActiveRound.resolve mode mode')
        Exec.writeX (a.pc+4) x res.val res.events mode.toUInt8.toUInt64 v) a := by
  cases mode <;> rfl

theorem archStep_round {op : RoundOp} {mode : RoundMode}
    (code : CodeAt a.mem a.pc (.round op x mode y)) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (Exec.roundFn op (a.regs.readReg y) (ActiveRound.resolve mode a.rA.round)).val = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, rA := a.rA.logEvents
        (Exec.roundFn op (a.regs.readReg y) (ActiveRound.resolve mode a.rA.round)).events}
      (instructionCost (.round op x mode y) {}) := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readZ, src, runRounded, runEnsure, alloc, runReadRound,
    Arch.update, Exec.writeX, runWrite, wr, Exec.normal, runArch_ret]
  rfl

theorem archStep_flot {op : FlotOp} {mode : RoundMode}
    (code : CodeAt a.mem a.pc (.flot op x mode z)) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (Exec.flotFn op (src a z) (ActiveRound.resolve mode a.rA.round)).val = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, rA := a.rA.logEvents
        (Exec.flotFn op (src a z) (ActiveRound.resolve mode a.rA.round)).events} ⟨4,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readZ, runRounded, runEnsure, alloc, runReadRound,
    Arch.update, Exec.writeX, runWrite, wr, Exec.normal, runArch_ret]
  rfl

variable {sp : SpecialReg} {k : OrdSpecial}

theorem archStep_put_ord (code : CodeAt a.mem a.pc (.put sp z))
    (ord : sp.classify = .ordinary k) :
    archStep a = .next {a with pc := a.pc+4, ordSp := a.ordSp.set k (src a z)} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readZ, Exec.putSpecial, ord, runWriteSp,
    Exec.normal, runArch_ret]
  rfl

theorem archStep_get_ord (code : CodeAt a.mem a.pc (.get x sp))
    (ord : sp.classify = .ordinary k) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (a.ordSp.get k) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, Exec.getSpecial, ord, runReadSp, runEnsure,
    runWrite, Arch.update, alloc, Exec.writeX, wr, Exec.normal, runArch_ret]
  rfl

/-- `ensureDest x` grows `rL` before `GET $X, rL` reads it. -/
theorem archStep_get_rL (code : CodeAt a.mem a.pc (.get x .rL))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x r.locals.length.toUInt64 = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  simp only [exec_get_rL, runArch, runProg_ask, archAlgebra, Arch.evalReq, Arch.update,
    alloc, wr, runProg_ret]
  rfl

theorem archStep_get_rG (code : CodeAt a.mem a.pc (.get x .rG))
    (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x r.rG.val.toUInt64 = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  have get (s : ArchState) : runArch (Exec.getSpecial .rG) s = .ok s.regs.rG.val.toUInt64 s := rfl
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runEnsure, alloc, Arch.update, get,
    Exec.writeX, runWrite, wr, Exec.normal, runArch_ret]
  rfl

theorem archStep_put_rL (code : CodeAt a.mem a.pc (.put .rL z)) :
    archStep a = .next {a with pc := a.pc+4, regs := a.regs.shrinkRL (src a z)} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  cases z <;> rfl

theorem archStep_put_rG (code : CodeAt a.mem a.pc (.put .rG z))
    (ok : a.regs.setRG (src a z) = some t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  have put : runArch (Exec.putSpecial .rG (src a z)) a = .ok () {a with regs := t} := by
    change runArch (request (.setRG (src a z))) a = _
    rw [runArch_request, Arch.evalReq, ok]
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readZ, put, Exec.normal, runArch_ret]
  rfl

theorem archStep_get_rA (code : CodeAt a.mem a.pc (.get x .rA))
    (alloc : a.regs.ensureDest x = .ok r) (wr : r.writeReg x a.rA.toUInt64 = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,0⟩ := by
  have get (s : ArchState) : runArch (Exec.getSpecial .rA) s = .ok s.rA.toUInt64 s := rfl
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runEnsure, alloc, Arch.update, get,
    Exec.writeX, runWrite, wr, Exec.normal, runArch_ret]
  rfl

theorem archStep_put_rA {st : ArithStatus} (code : CodeAt a.mem a.pc (.put .rA z))
    (value : src a z = st.toUInt64) :
    archStep a = .next {a with pc := a.pc+4, rA := st} ⟨1,0⟩ := by
  have put : runArch (Exec.putSpecial .rA (src a z)) a = .ok () {a with rA := st} := by
    change runArch (request (.writeRA (src a z))) a = _
    rw [runArch_request, Arch.evalReq, value, ← st.toUInt64_toWare, WareStatus.ofUInt64?_toUInt64]
    rfl
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readZ, put, Exec.normal, runArch_ret]
  rfl

theorem archStep_swym {x y z : UInt8} (code : CodeAt a.mem a.pc (.swym x y z)) :
    archStep a = .next {a with pc := a.pc+4} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]; rfl

theorem archStep_sync {z : Fin 8} (code : CodeAt a.mem a.pc (.sync z))
    (user : z.val < 4) : archStep a = .next {a with pc := a.pc+4} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code, execInstr, ite_eq_right (Nat.not_le_of_lt user)]
  rfl

theorem archStep_hint {op : RangeOp} {imm : UInt8}
    (code : CodeAt a.mem a.pc (.range op imm y z)) (hint : op ≠ .STCO) :
    archStep a = .next {a with pc := a.pc+4} ⟨1,0⟩ := by
  rw [archStep_of_codeAt code]
  cases op with
  | STCO => exact absurd rfl hint
  | PRELD | PREGO | SYNCD | PREST | SYNCID => cases z <;> rfl

def aluResult (a : ArchState) (op : AluOp) (y : Reg) (z : OpSrc) :=
  Exec.evalAlu op (a.regs.readReg y) (src a z) (match Exec.aluInput op with
    | none => 0
    | some k => a.ordSp.get k)

def aluSpecial (sp : OrdSpecials) (result : Exec.AluResult) :=
  match result.special with
  | none => sp
  | some (k,v) => sp.set k v

theorem archStep_alu {op : AluOp}
    (code : CodeAt a.mem a.pc (.alu op x y z)) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (aluResult a op y z).val = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, ordSp := aluSpecial a.ordSp (aluResult a op y z)
      rA := a.rA.logEvents (aluResult a op y z).events}
      (instructionCost (.alu op x y z)) := by
  rw [archStep_of_codeAt code]
  cases hin : Exec.aluInput op <;>
    simp only [execInstr, Exec.execAlu, Exec.aluValues, bind, pure, runArch_bind, runArch_ret, hin,
      runReadSp, runArch_readYZ, runEnsure, alloc, Arch.update, Exec.writeX, Exec.normal,
      aluResult, aluSpecial] at wr ⊢
  all_goals
    generalize Exec.evalAlu op _ _ _ = v at wr ⊢
    cases hs : v.special with
    | none => simp only [runArch_bind, runArch_ret, runWrite, wr, Arch.update, finish, Arch.retire, InstrOutcome.cost]
    | some kv =>
      cases kv
      simp only [runArch_bind, runArch_ret, runWrite, runWriteSp, wr, Arch.update, finish, Arch.retire, InstrOutcome.cost]

variable {w : Width} {p : UInt64}

private theorem access (w : Width) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) :
    ¬p ≥ userLimit ∧ ¬p.toNat + w.byteWidth > stackBase.toNat := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le]
  cases w <;> simp [stackBase, userLimit, Width.byteWidth] at al lo ⊢ <;> omega

private theorem readAddr_eq (a : ArchState) (w : Width) (y : Reg) (z : OpSrc)
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % w.byteWidth = 0) :
    runArch (Exec.readAddr w y z) a = .ok p a := by
  simp only [Exec.readAddr, bind, pure, runArch_bind, runArch_readYZ, eq,
    alignAddr_of_aligned w p al, runArch_ret]

private theorem runLoad (s : ArchState) (w : Width) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) :
    runArch (α := UInt64) (request (.load w p)) s = .ok (s.mem.readBE w p) s := by
  rw [runArch_request, Arch.evalReq, ite_eq_right (access w al lo).1,
    ite_eq_right (access w al lo).2]

private theorem runStore (s : ArchState) (w : Width) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) (v : UInt64) :
    runArch (α := Unit) (request (.store w p v)) s = .ok () {s with mem := s.mem.writeBE w p v} := by
  rw [runArch_request, Arch.evalReq, ite_eq_right (access w al lo).1,
    ite_eq_right (access w al lo).2]

private theorem loadAs (code : CodeAt a.mem a.pc i)
    (w : Width) (convert : UInt64 → UInt64)
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (convert (a.mem.readBE w p)) = .ok t)
    (body : execInstr a.pc i = (do
      let addr ← Exec.readAddr w y z
      request (.ensureDest x)
      let v ← request (.load w addr)
      Exec.writeX (a.pc+4) x (convert v))) (cost : instructionCost i = ⟨1,1⟩) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,1⟩ := by
  rw [archStep_of_codeAt code, body]
  simp only [bind, runArch_bind, readAddr_eq a w y z eq al, runEnsure, alloc, Arch.update,
    runLoad _ w al lo, Exec.writeX, runWrite, wr, Exec.normal, runArch_ret, finish, Arch.retire,
    InstrOutcome.cost, cost, ArithStatus.logEvents_none]

theorem archStep_load (code : CodeAt a.mem a.pc (.load w u x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (Exec.loadValue w u (a.mem.readBE w p)) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,1⟩ :=
  loadAs code w (Exec.loadValue w u) eq al lo alloc wr rfl rfl

theorem archStep_loadSF (code : CodeAt a.mem a.pc (.mem .LDSF x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 4 = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (loadSF (a.mem.readBE .tetra p).toUInt32) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,1⟩ :=
  loadAs code .tetra (fun v => loadSF v.toUInt32) eq al lo alloc wr rfl rfl

theorem archStep_loadHT (code : CodeAt a.mem a.pc (.mem .LDHT x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 4 = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (a.mem.readBE .tetra p <<< 32) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,1⟩ :=
  loadAs code .tetra (· <<< 32) eq al lo alloc wr rfl rfl

theorem archStep_loadUnc (code : CodeAt a.mem a.pc (.mem .LDUNC x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r)
    (wr : r.writeReg x (a.mem.readBE .octa p) = .ok t) :
    archStep a = .next {a with pc := a.pc+4, regs := t} ⟨1,1⟩ :=
  loadAs code .octa id eq al lo alloc wr rfl rfl

theorem archStep_store (code : CodeAt a.mem a.pc (.store w u x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % w.byteWidth = 0)
    (lo : p.toNat < stackBase.toNat) :
    archStep a = .next {a with
      pc := a.pc+4, mem := a.mem.writeBE w p (a.regs.readReg x)
      rA := a.rA.logEvents (if u then .none else checkSignedStore w (a.regs.readReg x))}
      ⟨1,1⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, Exec.execStore, bind, runArch_bind, runRead, readAddr_eq a w y z eq al,
    runStore a w al lo, Exec.normal, runArch_ret]
  rfl

theorem archStep_storeSF (code : CodeAt a.mem a.pc (.mem .STSF x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 4 = 0)
    (lo : p.toNat < stackBase.toNat) :
    let res := storeSF (a.regs.readReg x) a.rA.round
    archStep a = .next {a with
      pc := a.pc+4, mem := a.mem.writeBE .tetra p res.val.toUInt64
      rA := a.rA.logEvents res.events} ⟨1,1⟩ := by
  have body : execInstr a.pc (.mem .STSF x y z) = (do
      let v ← request (.readReg x)
      let addr ← Exec.readAddr .tetra y z
      let res := storeSF v (← request .readRound)
      request (.store .tetra addr res.val.toUInt64)
      Exec.normal (a.pc+4) res.events (alignAddr .octa addr) v) := rfl
  rw [archStep_of_codeAt code, body]
  simp only [bind, runArch_bind, runRead, readAddr_eq a .tetra y z eq al, runReadRound,
    runStore a .tetra al lo, Exec.normal, runArch_ret]
  rfl

theorem archStep_storeHT (code : CodeAt a.mem a.pc (.mem .STHT x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 4 = 0)
    (lo : p.toNat < stackBase.toNat) :
    archStep a = .next {a with pc := a.pc+4, mem := a.mem.writeBE .tetra p (a.regs.readReg x >>> 32)}
      ⟨1,1⟩ := by
  have body : execInstr a.pc (.mem .STHT x y z) = (do
      let v ← request (.readReg x)
      let addr ← Exec.readAddr .tetra y z
      request (.store .tetra addr (v >>> 32))
      Exec.normal (a.pc+4)) := rfl
  rw [archStep_of_codeAt code, body]
  simp only [bind, runArch_bind, runRead, readAddr_eq a .tetra y z eq al,
    runStore a .tetra al lo, Exec.normal, runArch_ret]
  rfl

theorem archStep_storeUnc (code : CodeAt a.mem a.pc (.mem .STUNC x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) :
    archStep a = .next {a with pc := a.pc+4, mem := a.mem.writeBE .octa p (a.regs.readReg x)}
      ⟨1,1⟩ := by
  have body : execInstr a.pc (.mem .STUNC x y z) = Exec.execStore (a.pc+4) .octa true x y z := rfl
  rw [archStep_of_codeAt code, body]
  simp only [Exec.execStore, bind, runArch_bind, runRead, readAddr_eq a .octa y z eq al,
    runStore a .octa al lo, Exec.normal, runArch_ret]
  rfl

theorem archStep_storeConst {imm : UInt8}
    (code : CodeAt a.mem a.pc (.range .STCO imm y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) :
    archStep a = .next {a with pc := a.pc+4, mem := a.mem.writeBE .octa p imm.toUInt64} ⟨1,1⟩ := by
  rw [archStep_of_codeAt code]
  simp only [execInstr, bind, runArch_bind, runArch_readYZ, Exec.normal, runArch_ret]
  rw [eq, alignAddr_of_aligned .octa p al, runStore a .octa al lo]
  rfl

private theorem runCswap (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) (alloc : a.regs.ensureDest x = .ok r) :
    runArch (execInstr a.pc (.mem .CSWAP x y z)) a =
      runArch (if a.mem.readBE .octa p = a.ordSp.get .rP then do
          request (.store .octa p (a.regs.readReg x))
          Exec.writeX (a.pc+4) x 1
        else do
          request (.writeSp .rP (a.mem.readBE .octa p))
          Exec.writeX (a.pc+4) x 0) {a with regs := r} := by
  have body : execInstr a.pc (.mem .CSWAP x y z) = (do
      let v ← request (.readReg x)
      let addr ← Exec.readAddr .octa y z
      request (.ensureDest x)
      let old ← request (.load .octa addr)
      let expected ← request (.readSp .rP)
      if old = expected then
        request (.store .octa addr v)
        Exec.writeX (a.pc+4) x 1
      else
        request (.writeSp .rP old)
        Exec.writeX (a.pc+4) x 0) := rfl
  simp only [body, bind, runArch_bind, runRead, readAddr_eq a .octa y z eq al,
    runEnsure, alloc, Arch.update, runLoad _ .octa al lo, runReadSp]

theorem archStep_cswap_eq (code : CodeAt a.mem a.pc (.mem .CSWAP x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) (same : a.mem.readBE .octa p = a.ordSp.get .rP)
    (alloc : a.regs.ensureDest x = .ok r) (wr : r.writeReg x 1 = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, mem := a.mem.writeBE .octa p (a.regs.readReg x)} ⟨2,2⟩ := by
  rw [archStep_of_codeAt code, runCswap eq al lo alloc, ite_eq_left same]
  simp only [bind, runArch_bind, runStore _ .octa al lo, Exec.writeX, runWrite, wr,
    Arch.update, Exec.normal, runArch_ret]
  rfl

theorem archStep_cswap_ne (code : CodeAt a.mem a.pc (.mem .CSWAP x y z))
    (eq : a.regs.readReg y + src a z = p) (al : p.toNat % 8 = 0)
    (lo : p.toNat < stackBase.toNat) (diff : a.mem.readBE .octa p ≠ a.ordSp.get .rP)
    (alloc : a.regs.ensureDest x = .ok r) (wr : r.writeReg x 0 = .ok t) :
    archStep a = .next {a with
      pc := a.pc+4, regs := t, ordSp := a.ordSp.set .rP (a.mem.readBE .octa p)} ⟨2,2⟩ := by
  rw [archStep_of_codeAt code, runCswap eq al lo alloc, ite_eq_right diff]
  simp only [bind, runArch_bind, runWriteSp, Exec.writeX, runWrite, wr, Arch.update,
    Exec.normal, runArch_ret]
  rfl

/-- The state captured by the TRAP reply continuation. -/
def trapState (a : ArchState) (y z : UInt8) : ArchState :=
  let sp := (a.ordSp.set .rWW (a.pc+4)).set .rXX (2^63 + (y.toUInt64*256 + z.toUInt64))
  {a with
    pc := a.pc+4
    ordSp := (sp.set .rYY (a.regs.readReg ⟨y⟩)).set .rZZ (a.regs.readReg ⟨z⟩)}

theorem archStep_trap_halt (code : CodeAt a.mem a.pc (.trap 0 0 0)) :
    archStep a = .halt (a.regs.readReg ⟨255⟩)
      {trapState a 0 0 with
        ordSp := (trapState a 0 0).ordSp.set .rBB (a.regs.readReg ⟨255⟩)} ⟨5,0⟩ := by
  rw [archStep_of_codeAt code]
  rfl

private theorem scan_more (m : Mem) (width : Width) (p : UInt64) (acc : List UInt64) {vs : List UInt64}
    (l n : Nat) (le : l ≤ n) (ok : scan m width p acc l = some vs) :
    scan m width p acc n = some vs := by
  induction l generalizing p acc n with
  | zero => contradiction
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan] at ok ⊢
      dsimp only at ok ⊢
      split at ok
      · rw [ite_eq_left ‹_›]; exact ok
      · rw [ite_eq_right ‹_›]; exact ih _ _ _ (by omega) ok

variable {fd : UInt8} {n : UInt64}

private theorem scan_ok {m : Mem} {width : Width} {len : Nat} {vs : List UInt64}
    (ok : scan m width p [] len = some vs)
    (bound : p.toNat + width.byteWidth * len ≤ stackBase.toNat)
    (s : ArchState) (errAddr : UInt64) (k : List UInt64 → Boundary ArchState) :
    scanBounded s m stackBase (.unsupported .stackSegment) width p errAddr k = k vs := by
  have lt : ¬p ≥ userLimit := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
    have le : stackBase.toNat < userLimit.toNat := by decide
    omega
  have le : len ≤ (stackBase.toNat - p.toNat) / width.byteWidth := by
    have pos : 0 < width.byteWidth := by cases width <;> decide
    rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm]
    omega
  simp only [scanBounded, ite_eq_right lt, scan_more m width p [] len _ le ok]

theorem archStep_trap_fputs {vs : List UInt64} {len : Nat}
    (code : CodeAt a.mem a.pc (.trap 0 7 fd)) (ptr : a.regs.readReg ⟨255⟩ = p)
    (bound : p.toNat + len ≤ stackBase.toNat) (ok : scan a.mem .byte p [] len = some vs) :
    archStep a = .io (.fputs fd (vs.map UInt64.toUInt8))
      (Arch.reply (trapState a 7 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 7 fd) ⟨5,0⟩ .fputs a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra, trapState, ptr,
    scan_ok ok (by rwa [Width.byteWidth, Nat.one_mul])]

/-- The two octabytes are fetched from a tetra-aligned descriptor.
The second word can be a mode, a byte count or a wyde count. -/
structure PairAt (a : ArchState) (p n : UInt64) : Prop where
  descriptor : (alignAddr .tetra (a.regs.readReg ⟨255⟩)).toNat + 16 ≤ stackBase.toNat
  pointer : a.mem.readBE .octa (alignAddr .tetra (a.regs.readReg ⟨255⟩)) = p
  count : a.mem.readBE .octa (alignAddr .tetra (a.regs.readReg ⟨255⟩) + 8) = n

structure BufferAt (a : ArchState) (p n : UInt64) : Prop extends PairAt a p n where
  bound : p.toNat + n.toNat ≤ stackBase.toNat

private theorem pair_ok (h : PairAt a p n) (y z : UInt8)
    (k : UInt64 → UInt64 → Boundary ArchState) :
    Arch.pairedPair (trapState a y z) (a.regs.readReg ⟨255⟩) k = k p n := by
  have le : stackBase.toNat < userLimit.toNat := by decide
  have d := h.descriptor
  have desc : fitsBuffer (alignAddr .tetra (a.regs.readReg ⟨255⟩)) 16 = true :=
    decide_eq_true (by omega)
  simp only [Arch.pairedPair, trapState, desc, d, h.pointer, h.count, ↓reduceIte]

private theorem checkBuf_ok {len : Nat} (bound : p.toNat + len ≤ stackBase.toNat)
    (s : ArchState) (user : Bool) (k : Boundary ArchState) :
    Arch.checkBuf s user p len k = k := by
  have le : stackBase.toNat < userLimit.toNat := by decide
  have valid : bufferValid user p len = true := by
    cases user <;> simp [bufferValid, fitsUserBuffer, fitsBuffer, UInt64.lt_iff_toNat_lt] <;> omega
  simp only [Arch.checkBuf, valid, bound, ↓reduceIte]

theorem archStep_trap_fopen {mode : UInt64} {vs : List UInt64} {len : Nat}
    (code : CodeAt a.mem a.pc (.trap 0 1 fd)) (h : PairAt a p mode)
    (bound : p.toNat + len ≤ stackBase.toNat) (ok : scan a.mem .byte p [] len = some vs) :
    archStep a = .io (.fopen fd (vs.map UInt64.toUInt8) mode)
      (Arch.reply (trapState a 1 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 1 fd) ⟨5,0⟩ .fopen a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra]
  erw [pair_ok h 1 fd]
  simp only [trapState, scan_ok ok (by rwa [Width.byteWidth, Nat.one_mul])]

theorem archStep_trap_fclose (code : CodeAt a.mem a.pc (.trap 0 2 fd)) :
    archStep a = .io (.fclose fd) (Arch.reply (trapState a 2 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  rfl

theorem archStep_trap_fgets (code : CodeAt a.mem a.pc (.trap 0 4 fd))
    (h : BufferAt a p n) :
    archStep a = .io (.fgets fd n) (fun r =>
      Arch.receive (trapState a 4 fd) ⟨5,0⟩ p n.toNat r.1 r.2) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 4 fd) ⟨5,0⟩ .fgets a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra]
  erw [pair_ok h.toPairAt 4 fd]
  exact checkBuf_ok h.bound _ _ _

theorem archStep_trap_fgetws (code : CodeAt a.mem a.pc (.trap 0 5 fd))
    (h : PairAt a p n) (b : (alignAddr .wyde p).toNat + 2*n.toNat ≤ stackBase.toNat) :
    archStep a = .io (.fgetws fd n) (fun r =>
      Arch.receive (trapState a 5 fd) ⟨5,0⟩ (alignAddr .wyde p) (2*n.toNat)
        (r.1.flatMap fun x => encodeBE .wyde x.toUInt64) r.2) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 5 fd) ⟨5,0⟩ .fgetws a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra]
  erw [pair_ok h 5 fd]
  exact checkBuf_ok b _ _ _

theorem archStep_trap_fwrite (code : CodeAt a.mem a.pc (.trap 0 6 fd))
    (h : BufferAt a p n) :
    archStep a = .io (.fwrite fd (readBuffer a.mem p [] n.toNat))
      (Arch.reply (trapState a 6 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 6 fd) ⟨5,0⟩ .fwrite a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra]
  erw [pair_ok h.toPairAt 6 fd]
  rw [checkBuf_ok h.bound]
  exact congrArg (fun bs => Boundary.io (.fwrite fd bs) (Arch.reply (trapState a 6 fd) ⟨5,0⟩))
    (ite_eq_left h.bound)

theorem archStep_trap_fread (code : CodeAt a.mem a.pc (.trap 0 3 fd))
    (h : BufferAt a p n) :
    archStep a = .io (.fread fd n) (fun r =>
      Arch.receive (trapState a 3 fd) ⟨5,0⟩ p n.toNat r.1 r.2) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 3 fd) ⟨5,0⟩ .fread a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra]
  erw [pair_ok h.toPairAt 3 fd]
  exact checkBuf_ok h.bound _ _ _

theorem archStep_trap_fputws {vs : List UInt64} {len : Nat}
    (code : CodeAt a.mem a.pc (.trap 0 8 fd)) (ptr : alignAddr .wyde (a.regs.readReg ⟨255⟩) = p)
    (bound : p.toNat + 2*len ≤ stackBase.toNat) (ok : scan a.mem .wyde p [] len = some vs) :
    archStep a = .io (.fputws fd (vs.map UInt64.toUInt16))
      (Arch.reply (trapState a 8 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  change Arch.invoke (trapState a 8 fd) ⟨5,0⟩ .fputws a.pc fd = _
  simp only [Arch.invoke, invokeSyscall, Arch.syscallAlgebra, trapState, ptr,
    scan_ok ok bound]

theorem archStep_trap_fseek (code : CodeAt a.mem a.pc (.trap 0 9 fd)) :
    archStep a = .io (.fseek fd (a.regs.readReg ⟨255⟩).toInt64)
      (Arch.reply (trapState a 9 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  rfl

theorem archStep_trap_ftell (code : CodeAt a.mem a.pc (.trap 0 10 fd)) :
    archStep a = .io (.ftell fd) (Arch.reply (trapState a 10 fd) ⟨5,0⟩) := by
  rw [archStep_of_codeAt code]
  rfl

section OutputLoop

variable {ω : Type} {W : World ω} {env : ω}

private theorem update_mem {s t : ArchState} {x : Unit} {regs : Except UnsupportedKind ArchRegs}
    (ok : Arch.update s regs = .ok x t) : t.mem = s.mem := by
  cases regs <;> cases ok
  rfl

/-- Frame memory through the allocation and write requests of SETH. -/
private theorem wpSetH {P : StepPost ArchState ω}
    (code : CodeAt a.mem a.pc (.wyde .SET .H ⟨255⟩ yz))
    (next : ∀ b : ArchState, b.mem = a.mem → b.pc = a.pc+4 →
      b.regs = a.regs.putGlobal 255 (wydeShift .H yz) → P (.running b env) [] ⟨1,0⟩) :
    WpStep archStep W P a env := by
  have g : (255 : UInt8).toNat ≥ a.regs.rG.val := Nat.le_of_lt_succ a.regs.rG.isLt
  obtain ⟨al, wr⟩ := ArchRegs.ensureDest_then_writeReg_global (r := a.regs) (x := ⟨255⟩)
    (wydeShift .H yz) g
  have h : WpProg archAlgebra (execInstr a.pc (.wyde .SET .H ⟨255⟩ yz)) (fun out s =>
      out = .normal (a.pc+4) .none {} ∧ s.regs = a.regs.putGlobal 255 (wydeShift .H yz)) a := by
    refine wpProg_iff.mpr ⟨_, {a with regs := a.regs.putGlobal 255 (wydeShift .H yz)},
      ?_, rfl, rfl⟩
    change runArch _ a = _
    simp only [execInstr, Exec.wydeValues, bind, pure, runArch_bind, runArch_ret, runEnsure,
      al, Arch.update, Exec.writeX, evalWydeCore, runWrite, wr, Exec.normal]
    rfl
  apply wpStep_of_wpProg_normal code
  refine wpProg_mono (wpProg_frame (F := fun s => s.mem = a.mem) h rfl ?_) ?_
  · refine ⟨?_, fun _ => ⟨?_, fun _ => True.intro⟩⟩
    all_goals
      intro ans s t ok mem
      exact (update_mem ok).trans mem
  rintro _ s ⟨⟨rfl, regs⟩, mem⟩
  exact next _ mem rfl regs

private theorem readCounter (r : ArchRegs) (v : UInt64) :
    (r.putGlobal 255 v).readReg ⟨254⟩ = r.readReg ⟨254⟩ :=
  (r.readReg_putGlobal (x := ⟨255⟩) v (Nat.le_of_lt_succ r.rG.isLt) ⟨254⟩).trans
    (ite_eq_right (by decide))

private theorem wpDecrement {P : StepPost ArchState ω}
    (code : CodeAt a.mem a.pc (.alu .SUBU ⟨254⟩ ⟨254⟩ (.imm 1)))
    (g : a.regs.rG.val ≤ 254) (pos : 0 < (a.regs.readReg ⟨254⟩).toNat)
    (next : ∀ b : ArchState, b.mem = a.mem → b.pc = a.pc+4 →
      b.regs.rG.val ≤ 254 → (b.regs.readReg ⟨254⟩).toNat = (a.regs.readReg ⟨254⟩).toNat - 1 →
      P (.running b env) [] ⟨1,0⟩) : WpStep archStep W P a env := by
  let v := a.regs.readReg ⟨254⟩ - 1
  obtain ⟨al, wr⟩ := ArchRegs.ensureDest_then_writeReg_global (r := a.regs) (x := ⟨254⟩) v g
  rw [WpStep, archStep_alu code al wr]
  dsimp only
  have e := a.regs.readReg_putGlobal (x := ⟨254⟩) v g ⟨254⟩
  rw [ite_eq_left rfl] at e
  exact next {a with pc := a.pc+4, regs := a.regs.putGlobal 254 v} rfl rfl g
    ((congrArg UInt64.toNat e).trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr pos)))

private theorem wpOutput {P : StepPost ArchState ω} {vs : List UInt64} {len : Nat}
    (code : CodeAt a.mem a.pc (.trap 0 7 1))
    (ptr : a.regs.readReg ⟨255⟩ = p)
    (bound : p.toNat + len ≤ stackBase.toNat) (ok : scan a.mem .byte p [] len = some vs)
    (progress : ∃ r v, W.step env (.fputs 1 (vs.map UInt64.toUInt8)) r v)
    (next : ∀ b : ArchState, b.mem = a.mem → b.pc = a.pc+4 →
      b.regs.rG = a.regs.rG → b.regs.readReg ⟨254⟩ = a.regs.readReg ⟨254⟩ →
      ∀ r v, P (.running b v) [.io (.fputs 1 (vs.map UInt64.toUInt8)) r] ⟨5,0⟩) :
    WpStep archStep W P a env := by
  rw [WpStep, archStep_trap_fputs code ptr bound ok]
  exact ⟨progress, fun r v _ =>
    next (Arch.reply (trapState a 7 1) ⟨5,0⟩ r).state rfl rfl rfl
      (readCounter a.regs r.toUInt64) r v⟩

/-- Enter at BNZ with the repeat count in global $254. Each iteration reloads
the data-segment pointer because Fputs replaces $255 with its reply.
Stop at the fall-through address before executing the suffix. -/
theorem fputs_loop_totalTo {count len : Nat} {vs : List UInt64} {rest : List Instr}
    (entry : a.pc = 0x10c) (global : a.regs.rG.val ≤ 254)
    (counter : (a.regs.readReg ⟨254⟩).toNat = count)
    (code : BlockAt a.mem 0x100
      (.alu .SUBU ⟨254⟩ ⟨254⟩ (.imm 1) :: .wyde .SET .H ⟨255⟩ 0x2000 :: .trap 0 7 1 ::
       .branch false .NZ .bwd ⟨254⟩ (relBwd16 3) :: rest))
    (bound : 0x2000000000000000 + len ≤ stackBase.toNat)
    (ok : scan a.mem .byte 0x2000000000000000 [] len = some vs)
    (progress : ∀ u, ∃ r v, W.step u (.fputs 1 (vs.map UInt64.toUInt8)) r v) :
    TotalTo archStep W (fun s _ tr c => s.mem = a.mem ∧ s.pc = 0x110 ∧
      ∃ rs : List Int64, rs.length = count ∧
        tr = rs.map (IoEvent.io (.fputs 1 (vs.map UInt64.toUInt8))) ∧
        c = ⟨10*count+1,0⟩) a env [] 0 := by
  let I (s : ArchState) (_ : ω) (tr : List IoEvent) (c : Cost) :=
    s.mem = a.mem ∧ s.pc = 0x10c ∧ s.regs.rG.val ≤ 254 ∧
    ∃ rs : List Int64, tr = rs.map (IoEvent.io (.fputs 1 (vs.map UInt64.toUInt8))) ∧
      c = ⟨10*rs.length,0⟩ ∧ rs.length + (s.regs.readReg ⟨254⟩).toNat = count
  refine TotalTo.loop_nat (fun s _ => (s.regs.readReg ⟨254⟩).toNat) I _ ?_
    ⟨rfl, entry, global, [], rfl, rfl, by simpa⟩
  rintro s u _ _ ⟨mem, pc, g, rs, rfl, rfl, sum⟩
  rw [← mem] at code ok
  have test : CodeAt s.mem s.pc (.branch false .NZ .bwd ⟨254⟩ (relBwd16 3)) := by
    rw [pc]
    exact code.at_index 3 (by simp only [List.length_cons]; omega)
  by_cases zero : s.regs.readReg ⟨254⟩ = 0
  · have done : rs.length = count := by simpa [zero] using sum
    refine .internal (archStep_branch_notTaken test (by rw [zero]; rfl)) (.done (.inr ?_))
    exact ⟨mem, congrArg (· + 4) pc, rs, done, rfl,
      congrArg (fun n => (⟨10*n+1,0⟩ : Cost)) done⟩
  have pos : 0 < (s.regs.readReg ⟨254⟩).toNat :=
    Nat.pos_of_ne_zero (fun e => zero (UInt64.toNat_inj.mp e))
  have back : relativeTarget 0x10c .bwd 16 (relBwd16 3).toUInt64 = 0x100 :=
    relativeTarget_bwd16 (k := 3) 0x100 (by decide) (by decide)
  refine .internal (archStep_branch_taken test (decide_eq_true zero)) ?_
  rw [pc, back]
  apply TotalTo.step
  apply wpDecrement (a := {s with pc := 0x100}) code.head g pos
  intro b mb pb gb dec
  rw [List.append_nil]
  apply TotalTo.step
  apply wpSetH (a := b) (yz := 0x2000)
    (by rw [mb, pb]; exact code.at_index 1 (by simp only [List.length_cons]; omega))
  intro t mt pt rt
  rw [List.append_nil]
  have ptr : t.regs.readReg ⟨255⟩ = 0x2000000000000000 := by
    rw [rt]
    exact (b.regs.readReg_putGlobal (x := ⟨255⟩) _ (Nat.le_of_lt_succ b.regs.rG.isLt) ⟨255⟩).trans
      (ite_eq_left rfl)
  have inst : CodeAt t.mem t.pc (.trap 0 7 1) := by
    rw [mt, mb, pt, pb]
    exact code.at_index 2 (by simp only [List.length_cons]; omega)
  apply TotalTo.ofWpStep
  apply wpOutput inst ptr bound (by rw [mt, mb]; exact ok) (progress u)
  intro x mx px gx reg reply v
  have dec' : (x.regs.readReg ⟨254⟩).toNat = (s.regs.readReg ⟨254⟩).toNat - 1 := by
    rw [reg, rt, readCounter]
    exact dec
  refine Or.inl ⟨⟨mx.trans (mt.trans (mb.trans mem)), ?_, ?_, rs ++ [reply],
    by rw [List.map_append]; rfl, ?_, ?_⟩, ?_⟩
  · exact px.trans (congrArg (· + 4) (pt.trans (congrArg (· + 4) pb)))
  · rw [gx, rt]; exact gb
  · refine Cost.ext ?_ rfl
    rw [List.length_append]
    exact (Nat.mul_succ 10 rs.length).symm
  · rw [List.length_append, List.length_singleton, dec']
    omega
  · rw [dec']
    omega

/-- Compose the output loop with the final Halt instruction. -/
theorem fputs_loop_total {count len : Nat} {vs : List UInt64}
    (entry : a.pc = 0x10c) (global : a.regs.rG.val ≤ 254)
    (counter : (a.regs.readReg ⟨254⟩).toNat = count)
    (code : BlockAt a.mem 0x100
      [.alu .SUBU ⟨254⟩ ⟨254⟩ (.imm 1), .wyde .SET .H ⟨255⟩ 0x2000, .trap 0 7 1,
       .branch false .NZ .bwd ⟨254⟩ (relBwd16 3), .trap 0 0 0])
    (bound : 0x2000000000000000 + len ≤ stackBase.toNat)
    (ok : scan a.mem .byte 0x2000000000000000 [] len = some vs)
    (progress : ∀ u, ∃ r v, W.step u (.fputs 1 (vs.map UInt64.toUInt8)) r v) :
    Total archStep W (fun tr exit c => ∃ rs : List Int64, rs.length = count ∧
      tr = rs.map (IoEvent.io (.fputs 1 (vs.map UInt64.toUInt8))) ++ [.halt exit] ∧
      c = ⟨10*count+6,0⟩) a env [] 0 := by
  refine (fputs_loop_totalTo entry global counter code bound ok progress).toTotal ?_
  rintro s u _ _ ⟨mem, pc, rs, done, rfl, rfl⟩
  have inst : CodeAt s.mem s.pc (.trap 0 0 0) := by rw [mem, pc]; exact code.at_index 4 (by decide)
  exact .halted (archStep_trap_halt inst) ⟨rs, done, rfl, rfl⟩

end OutputLoop
end MMIX.Logic
