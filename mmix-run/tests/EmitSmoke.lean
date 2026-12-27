import MMIXWare.Mmo.Emit

/-! Run with `lake env lean --run mmix-run/tests/EmitSmoke.lean /tmp/smoke.mmo`,
then `python3 mmix-run/tests/diff_mmix.py /tmp/smoke.mmo`. -/
open MMIX ISA MMIXWare

private def program : List Instr :=
  [.pushj .fwd ⟨1⟩ 2, .trap 0 0 0,
   .load .octa true ⟨255⟩ ⟨254⟩ (.imm 0), .trap 0 6 1, .pop 0 0]

-- $254 points to a pointer to a Fwrite descriptor. Its eight payload
-- bytes start with the lopcode escape, forcing a quoted data tetra.
private def image : CanonicalImage :=
  {segments := [
     ⟨0x100, program.map fun i => encodeWord (encodeInstr i)⟩,
     ⟨0x2000000000000000, [0x20000000, 8, 0x20000000, 24, 0, 8, 0x984d340a, 0x6f6b210a]⟩]
   rG := ⟨254, by decide⟩
   hG_lo := by decide
   postGlobals := #[0x2000000000000000, 0x100]
   hPost := by decide}

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output file")
  IO.FS.writeBinFile path (MMIXWare.emit image)
