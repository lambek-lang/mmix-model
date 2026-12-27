#!/usr/bin/env python3
"""Compare both simulators directly with the verified Lean specifications."""
import json
from pathlib import Path
import subprocess
import tempfile

from diff_mmix import ROOT, RUN, STATS, WARE, invoke


def check(directory, name, code, upsilon, mu, peak, stores, loads):
    obj = name + ".mmo"
    stdout = (directory / (name + ".stdout")).read_bytes()
    expected = stdout, code, upsilon, mu
    ref = invoke([WARE / "mmix", "-s", obj], directory)
    stats = STATS.search(ref.stdout)
    if not stats:
        raise SystemExit(f"{name}: missing mmix statistics {ref.stderr!r} {ref.stdout!r}")
    c = ref.stdout[:stats.start()], ref.returncode, int(stats[3]), int(stats[2])
    if c != expected:
        raise SystemExit(f"{name}: mmix {c!r}, expected {expected!r}")
    runner = invoke([RUN, "--stats", "--dump-json", obj], directory)
    state = json.loads(runner.stderr.splitlines()[-1])
    lean = runner.stdout, state["exit_code"], state["upsilon"], state["mu"]
    if lean != expected or runner.returncode != code or stats[0] not in runner.stderr:
        raise SystemExit(f"{name}: mmix-run {lean!r}, expected {expected!r}, {runner.stderr!r}")
    if name == "demoDeepRec":
        # The entry hole, 120 saved triples and the last argument.
        if (peak, stores, loads) != (362, 107, 107):
            raise SystemExit(f"{name}: unexpected handler stack {peak}, {stores}, {loads}")
        trace = invoke([WARE / "mmix", "-r", obj], directory)
        # Exclude the initial UNSAVE loads preceding the first spill.
        _, first, rest = trace.stdout.partition(b"rS+=8")
        if (trace.returncode != code or not first or rest.count(first) + 1 != stores
                or rest.count(b"rS-=8, l[") != loads):
            raise SystemExit(f"{name}: stack trace mismatch in mmix")
    elif stores or loads:
        raise SystemExit(f"{name}: unexpected spill or reload")
    print(f"PASS {name}  {stdout!r}  exit {code}  {upsilon}υ {mu}μ  "
          f"peak {peak} octas, {stores} spills, {loads} reloads")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        manifest = subprocess.check_output(
            ["lake", "env", "lean", "-M2500", "--run", "mmix-run/tests/DemoEmit.lean", tmp],
            text=True, cwd=ROOT, timeout=90)
        pending = {"demoDeepRec", "demoTailLoop", "demoExpr"}
        for row in manifest.splitlines():
            name, *observations = row.split()
            pending.remove(name)
            check(Path(tmp), name, *map(int, observations))
        if pending:
            raise SystemExit(f"missing demos: {pending}")


if __name__ == "__main__":
    main()
