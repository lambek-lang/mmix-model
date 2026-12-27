import MMIXDemo

open MMIXDemo

-- Observe the concrete handler only in the test harness. Count octas,
-- since a single POP can bring back a whole frame.
private def stackProbe (bytes : ByteArray) (limit : Nat) : IO (Nat × Nat × Nat) := do
  let .ok initial := MMIXWare.loadBytes bytes ⟨[]⟩ | throw (IO.userError "load failed")
  let mut s := initial
  let mut peak := 0
  let mut stores := 0
  let mut loads := 0
  for _ in [:limit] do
    let saved := (s.ring.rO - MMIX.stackBase).toNat / 8
    peak := max peak (saved + s.ring.rL)
    match MMIXWare.wareStep s with
    | .next t _ =>
      stores := stores + (t.ring.rS.toNat - s.ring.rS.toNat) / 8
      loads := loads + (s.ring.rS.toNat - t.ring.rS.toNat) / 8
      s := t
    | .io .. => return (peak, stores, loads)
    | .fault .. | .unsupported .. | .halt .. => throw (IO.userError "failed before Fputs")
  throw (IO.userError "no Fputs within cost bound")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for (name, p) in [("demoDeepRec", demoDeepRec), ("demoTailLoop", demoTailLoop),
                    ("demoExpr", demoExpr)] do
    let base := System.FilePath.mk dir / name
    let bytes := MMIXWare.emit (compileImage p)
    IO.FS.writeBinFile (base.withExtension "mmo") bytes
    IO.FS.writeBinFile (base.withExtension "stdout") ⟨(expectedStdout p).toArray⟩
    let c := p.exactCost
    let (peak, stores, loads) ← stackProbe bytes c.υ
    IO.println s!"{name} {expectedExit p} {c.υ} {c.μ} {peak} {stores} {loads}"
