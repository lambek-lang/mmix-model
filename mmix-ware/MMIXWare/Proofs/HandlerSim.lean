import MMIXWare.Proofs.RingLemmas
import MMIX.Logic.WpSound

namespace MMIXWare
open MMIX Sem Logic

variable {a : ArchState} {w : WareState}

theorem ArchRefines.regs (h : ArchRefines a w) {b r} (hr : RingRefines b r w.mem) :
    ArchRefines {a with regs := b} {w with ring := r} :=
  ⟨h.pc, h.ord, h.ra, h.round, h.pending, h.mem, hr⟩

private theorem update_refines (h : ArchRefines a w) {o : Except UnsupportedKind ArchRegs}
    {p : Ring × Mem}
    (sim : ∀ b, o = .ok b → RingRefines b p.1 p.2 ∧ UserEq w.mem p.2) :
    OutcomeRel ArchRefines (Arch.update a o) (updateRing w p) := by
  cases o with
  | error _ => exact True.intro
  | ok b =>
    obtain ⟨hr, hm⟩ := sim b rfl
    exact ⟨rfl, h.pc, h.ord, h.ra, h.round, h.pending, h.mem.trans hm, hr⟩

private theorem fetch_bound (p : UInt64) (h : ¬ p ≥ 0x2000000000000000) :
    (alignAddr .tetra p).toNat + Width.tetra.byteWidth ≤ stackBase.toNat := by
  rw [alignAddr_eq, UInt64.toNat_and]
  apply Nat.le_trans (Nat.add_le_add_right Nat.and_le_left _)
  simp [stackBase, Width.byteWidth, GE.ge, UInt64.le_iff_toNat_le] at h ⊢
  omega

theorem evalReq_refines (q : Req) (a : ArchState) (w : WareState) (h : ArchRefines a w) :
    OutcomeRel ArchRefines (archAlgebra.eval q a) (wareAlgebra.eval q w) := by
  cases q <;> simp only [archAlgebra, wareAlgebra, Arch.evalReq, evalReq]
  case readReg => exact ⟨ring_readReg_eq h.ring _, h⟩
  case ensureDest => exact update_refines h fun _ => ring_ensureDest_refines h.ring
  case pushWindow => exact update_refines h fun _ => ring_pushWindow_refines h.ring
  case writeReg x v =>
    cases ok : a.regs.writeReg x v with
    | error _ => exact True.intro
    | ok _ => exact ⟨rfl, h.regs (ring_writeReg_refines h.ring ok)⟩
  case popWindow x =>
    cases ok : a.regs.popWindow x with
    | error _ => exact True.intro
    | ok _ => exact ⟨rfl, h.regs (ring_popWindow_refines h.ring ok)⟩
  case getRL => exact ⟨congrArg Nat.toUInt64 h.ring.rl.symm, h⟩
  case getRG => exact ⟨congrArg Nat.toUInt64 h.ring.globals.rg.symm, h⟩
  case shrinkRL => exact ⟨rfl, h.regs (ring_shrinkRL_refines h.ring _)⟩
  case setRG v =>
    have rel := ring_setRG_refines h.ring v
    generalize a.regs.setRG v = x at rel ⊢
    generalize w.ring.setRG v = y at rel ⊢
    cases rel with
    | none => exact rfl
    | some hr => exact ⟨rfl, h.regs hr⟩
  case readSp => exact ⟨by rw [h.ord], h⟩
  case writeSp => exact ⟨rfl, h.pc, by simp only [h.ord], h.ra, h.round, h.pending, h.mem, h.ring⟩
  case readRound => exact ⟨h.round.symm, h⟩
  case readRA => exact ⟨by rw [h.ra, Arith.ArithStatus.toUInt64_toWare], h⟩
  case writeRA v =>
    cases Arith.WareStatus.ofUInt64? v with
    | none => exact rfl
    | some st =>
      dsimp only
      split
      · exact True.intro
      · rename_i off
        have en : st.enables = .none := congrArg Arith.EventMask.mk (Decidable.not_not.mp off)
        exact ⟨rfl, h.pc, h.ord, by
          change st = ⟨st.round, .none, st.sticky⟩
          rw [← en], rfl, h.pending, h.mem, h.ring⟩
  case readWareSp => exact True.intro
  case saveCtx => exact True.intro
  case unsaveCtx => exact True.intro
  case fetchTetra =>
    split
    · exact rfl
    · exact ⟨congrArg UInt64.toUInt32 (h.mem.readBE _ _ (fetch_bound _ ‹_›)), h⟩
  case load =>
    split
    · exact rfl
    split
    · exact True.intro
    · exact ⟨h.mem.readBE _ _ (by omega), h⟩
  case store =>
    split
    · exact rfl
    split
    · exact True.intro
    · exact ⟨rfl, h.pc, h.ord, h.ra, h.round, h.pending, h.mem.writeBytes _ _,
        ring_user_writeBE_preserves h.ring _ _ _ (by omega)⟩

theorem run_refines {α : Type} (p : StepProg α) (a : ArchState) (w : WareState)
    (h : ArchRefines a w) : OutcomeRel ArchRefines (runArch p a) (runWare p w) :=
  runProg_refines evalReq_refines p a w h

end MMIXWare
