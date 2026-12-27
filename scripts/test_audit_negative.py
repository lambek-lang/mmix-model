#!/usr/bin/env python3
"""Build bad modules in isolation, then require a specific audit error for each."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
LEAN = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT,
                                    text=True, timeout=10).strip()) / "bin/lean"


class Case(NamedTuple):
    source: str
    message: str
    header: str = ""


# A bad fixture must elaborate on its own. In particular Choice hides its
# axiom in a proof field of a computable definition, not a noncomputable one.
CASES = {
    "Sorry": Case("theorem bad : False := by sorry", "forbidden axiom sorryAx"),
    "Axiom": Case("axiom bad : False", "forbidden axiom Axiom.bad"),
    "NativeDecide": Case(
        "set_option trustEvalAsAxioms true in\ntheorem bad : 1 + 1 = 2 := by native_decide",
        "forbidden axiom",
    ),
    "Choice": Case(
        "def bad : {n : Nat // True} := ⟨0, Classical.choice ⟨True.intro⟩⟩",
        "forbidden axiom Classical.choice",
    ),
    "Unsafe": Case("unsafe def bad (x : Nat) := x", "is unsafe"),
    "Partial": Case("partial def bad (x : Nat) : Nat := bad x", "partial"),
    "Replacement": Case(
        "def other : Nat := 1\n@[implemented_by other] def bad : Nat := 0",
        "uses implemented_by",
    ),
    "Uncompiled": Case("noncomputable def bad : Nat := 0", "is noncomputable"),
    "RuntimeQuot": Case(
        "def bad (x : Quot (@Eq Nat)) : Nat := Quot.lift id (fun _ _ h => h) x",
        "uses runtime Quot",
    ),
    # Passing Squash.mk higher-order keeps Quot.mk out of bad's own LCNF body
    # (moving it into a specialized helper that only transitive traversal inspects).
    "TransitiveQuot": Case(
        "def bad (xs : List Nat) : List (Squash Nat) := xs.map Squash.mk",
        "TransitiveQuot.bad uses runtime Quot (via List.mapTR.loop",
    ),
    "External": Case('@[extern "fixture"] opaque bad : Nat → Nat', "replaces compiled code"),
    "Exported": Case("@[export fixture] def bad (x : Nat) := x", "replaces compiled code"),
    "RegularInit": Case("initialize value : Nat ← pure 0", "replaces compiled code"),
    "BuiltinInit": Case("builtin_initialize value : Nat ← pure 0", "replaces compiled code"),
    "Missing": Case("def good := 0", "Missing.Omitted is not imported"),
    "MissingTop": Case("def good := 0", "MissingTop is not imported"),
    "ForbiddenImport": Case("def good := 0", "has forbidden import Lean", header="import Lean"),
    "AuditImport": Case(
        "def good := 0", "must not import MMIX.Proofs.Audit", header="import MMIX.Proofs.Audit",
    ),
    "MMIXWare": Case(
        "def good := 0",
        "MMIXWare.Case must not import MMIX.Proofs.Audit",
        header="import MMIX.Proofs.FakeProved",
    ),
    "DriverDecl": Case("def good := 0", "must be an import-only audit driver"),
}


def lean(cwd, *args):
    return subprocess.run(
        [LEAN, "-j2", "-M2500", *args], cwd=cwd, env={**os.environ, "LEAN_PATH": str(cwd)},
        timeout=30,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def main(tmp):
    # Compile the actual checker from source so the test is independent of
    # cached project artifacts, even when run before the first full build.
    (tmp / "MMIX/Proofs").mkdir(parents=True)
    checker = lean(tmp, "-R", ROOT / "mmix", "-o", "MMIX/Proofs/Audit.olean",
                   ROOT / "mmix/MMIX/Proofs/Audit.lean")
    if checker.returncode:
        raise SystemExit(checker.stdout)
    driver = ["import MMIX.Proofs.Audit"]
    # Simulate a cross-library Proved driver: MMIXWare may import MMIX, so only
    # transitive import checking catches MMIXWare.Case -> MMIX.Proofs.FakeProved -> Audit.
    (tmp / "MMIX/Proofs/FakeProved.lean").write_text("import MMIX.Proofs.Audit\n")
    tresult = lean(tmp, "-o", "MMIX/Proofs/FakeProved.olean",
                   "MMIX/Proofs/FakeProved.lean")
    if tresult.returncode:
        raise SystemExit(f"MMIX.Proofs.FakeProved failed before audit\n{tresult.stdout}")
    driver.append("import MMIX.Proofs.FakeProved")
    for lib, case in CASES.items():
        folder = tmp / lib
        folder.mkdir()
        (folder / "Case.lean").write_text(
            f"{case.header}\nnamespace {lib}\n{case.source}\nend {lib}\n"
        )
        result = lean(tmp, "-o", f"{lib}/Case.olean", f"{lib}/Case.lean")
        if result.returncode:
            raise SystemExit(f"{lib} failed before audit\n{result.stdout}")
        driver.append(f"import {lib}.Case")
    (tmp / "Missing/Omitted.lean").write_text("def omitted := 0\n")
    (tmp / "MissingTop.lean").write_text("def omitted := 0\n")
    expected = {}
    for lib, case in CASES.items():
        # Keep this last so earlier cases still run in an import-only driver.
        if lib == "DriverDecl":
            driver.append("def extra := 0")
        driver.append(f"run_cmd MMIX.Audit.checkLibrary `{lib}")
        expected[len(driver)] = (lib, case.message)
    (tmp / "Check.lean").write_text("\n".join(driver) + "\n")
    result = lean(tmp, "--json", "Check.lean")
    if result.returncode != 1:
        raise SystemExit(f"Unexpected Lean exit {result.returncode}\n{result.stdout}")
    for line in result.stdout.splitlines():
        if not line.startswith("{"):
            raise SystemExit(result.stdout)
        diagnostic = json.loads(line)
        if diagnostic["severity"] != "error":
            continue
        case = expected.pop(diagnostic["pos"]["line"], None)
        if not case or case[1] not in diagnostic["data"]:
            raise SystemExit(f"Unexpected diagnostic\n{line}")
        print(f"PASS {case[0]} — {diagnostic['data']}")
    if expected:
        raise SystemExit(f"Missing rejections {list(expected.values())}")
    print(f"All {len(CASES)} negative audit tests passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        main(Path(root))
