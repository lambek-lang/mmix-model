import MMIXDemo.Compiler
import MMIXWare.Mmo.Emit

namespace MMIXDemo
open MMIX ISA Logic MMIXWare

def compileImage (p : Program) : CanonicalImage :=
  { segments := [⟨0x100, (compileCode p).map fun i => encodeWord (encodeInstr i)⟩]
    rG := ⟨255, by decide⟩
    hG_lo := by decide
    postGlobals := #[0x100]
    hPost := by decide }

private theorem earlier (ts : List UInt32) (m : Mem) (p q : UInt64)
    (lo : q.toNat + 4 ≤ p.toNat) (hi : p.toNat + 4*ts.length ≤ 0x2000000000000000) :
    (writeTetras m p ts).readBE .tetra q = m.readBE .tetra q := by
  induction ts generalizing m p with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons] at hi
    have e : (p+4).toNat = p.toNat+4 := by simp [UInt64.toNat_add]; omega
    rw [writeTetras, ih _ _ (by omega) (by omega), Mem.writeBE_preserves_disjoint]
    intro i hi' j hj eq
    have := congrArg UInt64.toNat eq
    simp [UInt64.toNat_add, UInt64.toNat_ofNat', Width.byteWidth] at this hi' hj
    omega

theorem compileImage_wf (p : Program) : CanonicalImageWF (compileImage p) := by
  have := code_length p; simp [levels] at this
  refine ⟨?_, by simp [compileImage], ?_⟩
  · simp [compileImage, Segment.WF, poolBase]; omega
  · change (writeTetras Mem.empty 0x100 _).readBE .tetra 0xf0 = 0
    rw [earlier _ _ _ _ (by decide) (by simp; omega)]
    rfl

private theorem installed (xs : List Instr) (m : Mem) (pc : UInt64)
    (al : pc.toNat % 4 = 0) (hi : pc.toNat + 4*xs.length ≤ 0x2000000000000000) :
    BlockAt (writeTetras m pc (xs.map fun i => encodeWord (encodeInstr i))) pc xs := by
  induction xs generalizing m pc with
  | nil => exact BlockAt.nil
  | cons i xs ih =>
    rw [List.length_cons] at hi
    have e : (pc+4).toNat = pc.toNat+4 := by simp [UInt64.toNat_add]; omega
    rw [List.map_cons, writeTetras]
    apply BlockAt.cons _ (ih _ _ (by omega) (by omega))
    refine ⟨by omega, al, ?_⟩
    rw [earlier _ _ _ _ (by omega) (by rw [List.length_map]; omega), Mem.readBE_writeBE]
    generalize encodeWord _ = t
    apply UInt64.toNat_inj.mp
    have := t.toNat_lt
    simp [zeroExtend, Width.byteWidth, Nat.toUInt64]

theorem image_code (p : Program) {m : Mem}
    (eq : ∀ q : UInt64, q.toNat < poolBase.toNat → m.get q = (compileImage p).toMem.get q) :
    BlockAt m 0x100 (compileCode p) := by
  have b : BlockAt (compileImage p).toMem 0x100 (compileCode p) :=
    installed _ Mem.empty 0x100 (by decide) (by have := code_length p; simp [levels] at this; simp; omega)
  apply b.of_agreesOn (F := fun q => q.toNat < poolBase.toNat) eq
  intro k hk j hj
  have lt := (b k hk).1
  generalize 0x100 + 4*k.toUInt64 = q at lt ⊢
  simp [poolBase, UInt64.toNat_add, UInt64.toNat_ofNat']
  omega

end MMIXDemo
