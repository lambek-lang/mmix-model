namespace MMIX.ISA

/-- Raw MMIX opcode byte. Individual instruction families decode
algebraically from its nibbles and low modifier bits in `Parse`. -/
structure Opcode where
  byte : UInt8
  deriving DecidableEq, Repr

namespace Opcode

abbrev toUInt8 (op : Opcode) : UInt8 := op.byte
abbrev ofUInt8 (b : UInt8) : Opcode := ⟨b⟩

abbrev TRAP   : Opcode := ⟨0x00⟩
abbrev RESUME : Opcode := ⟨0xf9⟩

@[simp] theorem ofUInt8_toUInt8 (op : Opcode) : ofUInt8 op.toUInt8 = op := rfl
@[simp] theorem toUInt8_ofUInt8 (b : UInt8) : (ofUInt8 b).toUInt8 = b := rfl

end Opcode
end MMIX.ISA
