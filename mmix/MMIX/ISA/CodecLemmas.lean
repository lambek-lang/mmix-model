import MMIX.ISA.Parse

/-! The opcode bijection and the partial isomorphism on legal words. -/
namespace MMIX.ISA
open Codec

@[simp] theorem classifyOp_encodeOp (c : OpClass) : classifyOp (encodeOp c) = c := by
  cases c with
  | trap | pop | resume | save | unsave | sync | swym | get | trip => rfl
  | fp a | round a | jmp a | pushj a | geta a | go a | pushgo a | put a =>
    cases a <;> rfl
  | flot a b | alu a b | neg a b | mem a b | range a b | wyde a b =>
    cases a <;> cases b <;> rfl
  | branch a b d | select a b d | load a b d | store a b d =>
    cases a <;> cases b <;> cases d <;> rfl

-- Quantify over nibbles to keep the kernel's finite check shallow.
private theorem encodeOp_classifyRow :
    ∀ hi lo : Fin 16,
      let op : Opcode := ⟨UInt8.ofNat (16 * hi.val + lo.val)⟩
      encodeOp (classifyOp op) = op := by
  decide +kernel

@[simp] theorem encodeOp_classifyOp (op : Opcode) : encodeOp (classifyOp op) = op := by
  have hi : op.byte.toNat / 16 < 16 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr op.byte.toNat_lt
  have h := encodeOp_classifyRow ⟨_, hi⟩ ⟨op.byte.toNat % 16, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.div_add_mod, UInt8.ofNat_toNat] at h
  exact h

private theorem opSrc_split (z : OpSrc) : opSrc (srcImm z) (srcByte z) = z := by
  cases z <;> rfl

private theorem srcImm_opSrc (imm : Bool) (z : UInt8) : srcImm (opSrc imm z) = imm := by
  cases imm <;> rfl

private theorem srcByte_opSrc (imm : Bool) (z : UInt8) : srcByte (opSrc imm z) = z := by
  cases imm <;> rfl

private theorem sync_byte (z : Fin 8) : (UInt8.ofNat z.val).toNat = z.val := by
  exact Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (by decide : 8 < 256))

@[simp] theorem parseInstr_encodeInstr (i : Instr) : parseInstr (encodeInstr i) = .ok i := by
  cases i <;> simp only [encodeInstr, parseInstr, classifyOp_encodeOp, opSrc_split,
    join16_split, join24_split, rounded, special, RoundMode.ofUInt8?_toUInt8,
    SpecialReg.ofUInt8?_toUInt8, sync_byte, Fin.isLt, and_self, ↓reduceIte, ↓reduceDIte]

theorem encodeInstr_of_parse {w : InstrWord} {i : Instr} (h : parseInstr w = .ok i) :
    encodeInstr i = w := by
  obtain ⟨op, x, y, z⟩ := w
  rw [parseInstr] at h
  rw [← encodeOp_classifyOp op]
  generalize classifyOp op = c at h ⊢
  cases c with
  | round | flot =>
    simp only [rounded] at h
    split at h <;> cases h
    rename_i hr
    simp only [encodeInstr, srcImm_opSrc, srcByte_opSrc, RoundMode.toUInt8_ofUInt8? hr]
  | put | get =>
    simp only [special] at h
    split at h
    · split at h <;> cases h
      rename_i hr
      simp only [encodeInstr, srcImm_opSrc, srcByte_opSrc, ‹y = 0›, SpecialReg.toUInt8_ofUInt8? hr]
    · cases h
  | save | unsave =>
    dsimp only at h
    split at h <;> cases h
    rename_i hp
    simp only [encodeInstr, hp.1, hp.2]
  | resume | sync =>
    dsimp only at h
    split at h <;> cases h
    rename_i hp
    simp only [encodeInstr, hp.1, hp.2.1, hp.2.2, UInt8.ofNat_toNat]
  | _ =>
    cases h
    simp only [encodeInstr, srcImm_opSrc, srcByte_opSrc, hi16_join16, lo16_join16,
      hi24_join24, lo24_join24]

end MMIX.ISA
