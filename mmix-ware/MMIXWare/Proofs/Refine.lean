import MMIXWare.Proofs.HandlerSim

namespace MMIXWare
open MMIX Sem Logic

variable {a : ArchState} {w : WareState} {m n : Mem}

private theorem readBuffer_eq (h : UserEq m n) (p : UInt64) (acc : List UInt8) (k : Nat)
    (b : p.toNat + k ≤ stackBase.toNat) :
    readBuffer m p acc k = readBuffer n p acc k := by
  induction k generalizing acc p with
  | zero => rfl
  | succ k ih =>
    rw [readBuffer, readBuffer, h p (by omega), ih]
    simp [UInt64.toNat_add, stackBase] at b ⊢
    omega

/-- A successful bounded scan encounters its terminator in the common
region. Increasing the target's fuel cannot change that first zero. -/
private theorem scan_eq (h : UserEq m n) (width : Width) (p : UInt64) (acc : List UInt64) (k l : Nat)
    (b : p.toNat + width.byteWidth * k ≤ stackBase.toNat) (le : k ≤ l) {bs : List UInt64}
    (ok : scan m width p acc k = some bs) : scan n width p acc l = some bs := by
  induction k generalizing p acc l with
  | zero => simp [scan] at ok
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [Nat.mul_succ] at b
      rw [scan, h.readBE width p (by omega)] at ok
      rw [scan]
      dsimp only at ok ⊢
      split at ok
      · rename_i e
        rw [ite_eq_left e]; exact ok
      · rename_i e
        rw [ite_eq_right e]
        refine ih _ _ _ ?_ (by omega) ok
        simp [UInt64.toNat_add, Nat.toUInt64, stackBase] at b ⊢
        omega

private theorem reply_refines (h : ArchRefines a w) (cost : Cost) (v : Int64) :
    ArchRefines (Arch.reply a cost v).state (reply w cost v).state ∧
    (Arch.reply a cost v).cost = (reply w cost v).cost := by
  have g : (255 : UInt8).toNat ≥ w.ring.rG := by
    rw [h.ring.globals.rg]
    exact Nat.le_of_lt_succ a.regs.rG.isLt
  refine ⟨⟨h.pc, congrArg (fun sp : OrdSpecials => sp.set .rBB v.toUInt64) h.ord,
    h.ra, h.round, h.pending, h.mem, ?_⟩, rfl⟩
  simp only [Arch.reply, reply, Ring.writeReg, ite_eq_left g]
  exact ring_putGlobal_refines h.ring (by decide : 255 < 256) _

private theorem receive_refines (h : ArchRefines a w) (cost : Cost) (p : UInt64)
    (len : Nat) (b : p.toNat + len ≤ stackBase.toNat) (bs : List UInt8) (v : Int64) :
    ArchRefines (Arch.receive a cost p len bs v).state (receive w cost p len bs v).state ∧
    (Arch.receive a cost p len bs v).cost = (receive w cost p len bs v).cost := by
  have le : p.toNat + (bs.take len).length ≤ stackBase.toNat := by
    rw [List.length_take]
    omega
  have rel : ArchRefines {a with mem := a.mem.writeBytes p (bs.take len)}
      {w with mem := w.mem.writeBytes p (bs.take len)} :=
    ⟨h.pc, h.ord, h.ra, h.round, h.pending, h.mem.writeBytes _ _,
      ring_user_writeBytes_preserves h.ring _ _ le⟩
  exact reply_refines rel cost v

theorem arch_ware_syscallSim :
    SyscallAlgebraSim ArchRefines Arch.syscallAlgebra wareSyscallAlgebra := by
  constructor
  · intro a w h
    exact ring_readReg_eq h.ring ⟨255⟩
  · intro a w h v
    exact ⟨h.pc, congrArg (fun sp : OrdSpecials => sp.set .rBB v) h.ord,
      h.ra, h.round, h.pending, h.mem, h.ring⟩
  · intro a w h loc cost
    exact .unsupported
  · intro a w h cost v
    exact reply_refines h cost v
  · intro a w h b ka kw sim
    simp only [Arch.syscallAlgebra, wareSyscallAlgebra, Arch.pairedPair, paired, argPair]
    split
    · split
      · rename_i bound
        let p := alignAddr .tetra b
        have b₁ : p.toNat + Width.octa.byteWidth ≤ stackBase.toNat := by
          change p.toNat + 8 ≤ _
          unfold p
          omega
        have b₂ : (p+8).toNat + Width.octa.byteWidth ≤ stackBase.toNat := by
          unfold p
          simp [UInt64.toNat_add, stackBase, Width.byteWidth] at bound ⊢
          omega
        rw [h.mem.readBE _ _ b₁, h.mem.readBE _ _ b₂]
        exact sim _ _
      · exact .unsupported
    · exact .fault
  · intro a w h user p len ka kw sim
    simp only [Arch.syscallAlgebra, wareSyscallAlgebra, Arch.checkBuf] at sim ⊢
    split
    · split
      · rename_i bound
        have le : p.toNat + len ≤ userLimit.toNat :=
          Nat.le_trans bound (by decide : stackBase.toNat ≤ userLimit.toNat)
        apply sim
        · rw [readBounded, readBounded, ite_eq_left bound, ite_eq_left le]
          exact readBuffer_eq h.mem p [] len bound
        · exact fun c => receive_refines h c p len bound
      · exact .unsupported
    · exact .fault
  · intro a w h width p errAddr ka kw sim
    simp only [Arch.syscallAlgebra, wareSyscallAlgebra, scanBounded]
    split
    · exact .fault
    · cases ok : scan a.mem width p [] ((stackBase.toNat - p.toNat) / width.byteWidth) with
      | none => exact .unsupported
      | some vs =>
        have small : p.toNat ≤ stackBase.toNat := by
          apply Nat.le_of_not_gt
          intro gt
          rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt gt), Nat.zero_div, scan] at ok
          contradiction
        have limit : stackBase.toNat ≤ userLimit.toNat := by decide
        have eq := scan_eq h.mem width p [] ((stackBase.toNat - p.toNat) / width.byteWidth)
          ((userLimit.toNat - p.toNat) / width.byteWidth)
          (by have := Nat.mul_div_le (stackBase.toNat - p.toNat) width.byteWidth; omega)
          (Nat.div_le_div_right (Nat.sub_le_sub_right limit _)) ok
        rw [eq]
        exact sim vs

theorem trap_refines (h : ArchRefines a w) (call : Syscall) (fd : UInt8)
    (loc pc y z : UInt64) (cost : Cost) :
    BoundaryRel ArchRefines (handleTrapArch a call fd loc pc y z cost)
      (handleTrap w call fd loc pc y z cost) := by
  simp only [handleTrapArch, handleTrap, h.ord, Arch.invoke, invoke, invokeWith,
    ring_readReg_eq h.ring]
  apply invokeSyscall_refines arch_ware_syscallSim
  exact ⟨rfl, rfl, h.ra, h.round, h.pending, h.mem, h.ring⟩

theorem step_refines (a : ArchState) (w : WareState) (h : ArchRefines a w) :
    BoundaryRel ArchRefines (archStep a) (wareStep w) := by
  simp only [archStep, wareStep, execute, h.pending, h.pc]
  have sim := run_refines (fetchAndExec w.pc) a w h
  generalize runArch (fetchAndExec w.pc) a = src at sim ⊢
  generalize runWare (fetchAndExec w.pc) w = dst at sim ⊢
  cases src with
  | unsupported => exact .unsupported
  | fault =>
    cases dst <;> simp only [OutcomeRel] at sim
    · cases sim; exact .fault
  | ok pair t =>
    cases dst with
    | fault | unsupported => exact False.elim sim
    | ok pair' u =>
      simp only [OutcomeRel] at sim
      obtain ⟨rfl, rel⟩ := sim
      obtain ⟨cost, out⟩ := pair
      have retired : ArchRefines t (retire u cost) :=
        ⟨rel.pc, rel.ord, rel.ra, rel.round, rel.pending, rel.mem, rel.ring⟩
      cases out with
      | normal pc ev _ _ _ =>
        have off : u.rA.enables.bits = 0 := by rw [rel.ra]; rfl
        simp only [arithmetic, retire, off, true_or, ↓reduceIte]
        exact .next ⟨rfl, rel.ord, by
          change u.rA.logEventsNoTrip ev = (t.rA.logEvents ev).toWare
          rw [rel.ra, Arith.ArithStatus.logEvents_toWare],
          rel.round, rel.pending, rel.mem, rel.ring⟩
      | trap call fd loc pc y z =>
        simp only [finishTrap, h.pending]
        exact trap_refines retired call fd loc pc y z cost
      | trip | resume => exact .unsupported

variable {ω : Type} {W : World ω} {Q : Post} {env env' : ω} {tr : List IoEvent} {c : Cost}

theorem total_refines (h : ArchRefines a w) (run : Total archStep W Q a env tr c) :
    Total wareStep W Q w env tr c :=
  total_of_refines step_refines h run

theorem totalTo_refines {P : ArchState → ω → List IoEvent → Cost → Prop}
    (h : ArchRefines a w) (run : TotalTo archStep W P a env tr c) :
    TotalTo wareStep W (fun b v l d => ∃ a', ArchRefines a' b ∧ P a' v l d) w env tr c :=
  totalTo_of_refines step_refines h run

theorem partial_refines (h : ArchRefines a w) (safe : Partial archStep W Q a env) :
    Partial wareStep W Q w env :=
  partial_of_refines step_refines h safe

/-- A successful prefix determines a matching concrete run, using the
same world transitions. Failed or unsupported endpoints cannot be extended. -/
private theorem replay (h : ArchRefines a w) {l cfg}
    (run : Runs archStep W (.running a env) l cfg) :
    match cfg with
    | .running .. | .halted .. =>
      ∃ dst, Runs wareStep W (.running w env) l dst ∧ ConfigRel ArchRefines cfg dst
    | .failed .. | .unsupported .. => True := by
  induction run with
  | refl => exact ⟨_, .refl, .running h⟩
  | snoc _ step ih =>
    cases step with
    | fault | unsupported => exact True.intro
    | next ha | halt ha =>
      obtain ⟨_, concrete, rel⟩ := ih
      cases rel with
      | @running _ y _ hr =>
        have sim := step_refines _ y hr
        rw [ha] at sim
        generalize hb : wareStep y = out at sim
        cases sim <;> rename_i hr' <;> first
          | exact ⟨_, concrete.snoc (.next hb), .running hr'⟩
          | exact ⟨_, concrete.snoc (.halt hb), .halted hr'⟩
    | @io _ _ _ _ r _ ha hw =>
      obtain ⟨_, concrete, rel⟩ := ih
      cases rel with
      | @running _ y _ hr =>
        have sim := step_refines _ y hr
        rw [ha] at sim
        generalize hb : wareStep y = out at sim
        cases sim with
        | io hk =>
          dsimp only
          rw [(hk r).2]
          exact ⟨_, concrete.snoc (.io hb hw), .running (hk r).1⟩

theorem arch_refines_ware (h : ArchRefines a w) {a' code}
    (run : Runs archStep W (.running a env) (tr, c) (.halted a' env' code)) :
    ∃ w', Runs wareStep W (.running w env) (tr, c) (.halted w' env' code) ∧ ArchRefines a' w' := by
  obtain ⟨_, concrete, rel⟩ := replay h run
  cases rel with
  | halted hr => exact ⟨_, concrete, hr⟩

end MMIXWare
