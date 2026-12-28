#!/usr/bin/env python3
"""Classified differential runners for curated external MMIX corpora:
  - mmixware-2025 : 5 newer Knuth TAOCP Vol 4 programs (Stanford 2025)
  - gimmix        : Nils-TUD/GIMMIX user-mode ISA/FP/trip/SAVE-UNSAVE suite
                    with full register + memory octabyte snapshot verification
  - checksmix     : jac18281828/checksmix golden benchmarks & examples
                    with independent mathematical EXPECT ground-truth checks
  - mmixbuch      : Das MMIX Buch companion textbook programs (69 .mms)
  - mmixmasters   : MMIXmasters TAOCP archive (42 .mms)
"""
import argparse
from collections import Counter
import concurrent.futures
import json
from pathlib import Path
import re
import tempfile
import time

from diff_mmix import ROOT, Failure, compare

CORPUS_ROOT = ROOT / "third_party/corpus"
KINDS = (
    "pass",
    "semantic_mismatch",
    "unsupported_feature",
    "missing_fixture",
    "timeout",
    "assembler_failure",
)


def _summarize(name: str, results: list[dict], elapsed: float, extra: dict | None = None) -> dict:
    counts = Counter(r["kind"] for r in results)
    total_i = sum(r.get("instructions", 0) for r in results if r["kind"] == "pass")
    total_u = sum(r.get("upsilon", 0) for r in results if r["kind"] == "pass")
    total_m = sum(r.get("mu", 0) for r in results if r["kind"] == "pass")
    report = {
        "suite": name,
        "elapsed_s": round(elapsed, 2),
        "total": len(results),
        "counts": {k: counts[k] for k in KINDS},
        "total_instructions": total_i,
        "total_upsilon": total_u,
        "total_mu": total_m,
        "non_pass": [r for r in results if r["kind"] != "pass"],
    }
    if extra:
        report.update(extra)
    return report


def run_mmixware_2025(jobs: int = 8, verbose: bool = False) -> dict:
    base = CORPUS_ROOT / "mmixware-2025"
    if not base.is_dir():
        raise SystemExit(f"Missing {base}. Run `python3 scripts/fetch_corpus.py --only mmixware-2025`.")
    t0 = time.time()
    files = sorted(base.glob("*.mms"))

    def one(src: Path) -> dict:
        # mtxinv.mms and neri-hack.mms are Knuth interactive debugger loops without Halt.
        secs = 2 if src.name in ("mtxinv.mms", "neri-hack.mms") else 6
        try:
            st = compare(src, seconds=secs, buf_size=1000)
            return {
                "case": src.name,
                "kind": "pass",
                "instructions": st["instructions"],
                "upsilon": st["upsilon"],
                "mu": st["mu"],
                "note": "",
            }
        except Failure as err:
            return {"case": src.name, "kind": err.kind, "note": " ".join(str(err).split())}

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, files))
    for r in results:
        if verbose or r["kind"] != "pass":
            print(f"mmixware-2025/{r['case']:38} {r['kind']:20} {r['note']}", flush=True)
    return _summarize("mmixware-2025", results, time.time() - t0)


def _parse_gimmix_test(test_path: Path) -> tuple[list[str], dict[int, int], dict[str, str]]:
    lines = [ln.strip() for ln in test_path.read_text(errors="replace").splitlines() if ln.strip()]
    if not lines:
        return [], {}, {}
    header = lines[0]
    mem_ranges: list[str] = []
    for part in header.split(","):
        part = part.strip()
        if part.startswith("m:"):
            mem_ranges.append(part[2:].strip())
    exp_regs: dict[int, int] = {}
    exp_mem: dict[str, str] = {}
    for ln in lines[1:]:
        m_reg = re.match(r"^\$(\d+):\s*([0-9A-Fa-f]{16})$", ln)
        if m_reg:
            exp_regs[int(m_reg.group(1))] = int(m_reg.group(2), 16)
            continue
        m_mem = re.match(r"^m\[([0-9A-Fa-f]{16})\]:\s*([0-9A-Fa-f]{16})$", ln)
        if m_mem:
            exp_mem[m_mem.group(1).lower()] = m_mem.group(2).lower()
            continue
        raise ValueError(f"Unrecognized GIMMIX assertion line in {test_path}: {ln!r}")
    return mem_ranges, exp_regs, exp_mem


def run_gimmix(jobs: int = 8, verbose: bool = False) -> dict:
    base = CORPUS_ROOT / "gimmix"
    user_dir = base / "tests/user"
    diff_dir = base / "tests/diff"
    if not user_dir.is_dir():
        raise SystemExit(f"Missing {user_dir}. Run `python3 scripts/fetch_corpus.py --only gimmix`.")

    # All 75 user-mode tests in tests/user/ plus the 2 user-mode regression tests in tests/diff/
    # (the remaining 15 tests/diff/ and 23 tests/kernel/ files exercise privileged kernel ROMs
    # at >=0x8000000000000000 and SYNC 4..7, which lie outside the user-mode target).
    files = sorted(user_dir.glob("*.mms"))
    for name in ("cswap-bug.mms", "trip-bug.mms"):
        p = diff_dir / name
        if p.is_file():
            files.append(p)

    t0 = time.time()

    def one(src: Path) -> dict:
        rel = src.relative_to(base).as_posix()
        tst = src.with_suffix(".test")
        mem_ranges: list[str] = []
        exp_regs: dict[int, int] = {}
        exp_mem: dict[str, str] = {}
        if tst.is_file():
            mem_ranges, exp_regs, exp_mem = _parse_gimmix_test(tst)
        try:
            st = compare(src, seconds=10, buf_size=1000, dump_mem=mem_ranges)
            diffs = []
            if exp_regs:
                actual_regs = {int(k): v for k, v in st.get("registers", {}).items()}
                for r, want in exp_regs.items():
                    got = actual_regs.get(r, 0)
                    if got != want:
                        diffs.append(f"${r}: exp={want:016x} got={got:016x}")
                        if len(diffs) >= 4:
                            break
            if exp_mem:
                actual_mem = st.get("memory", {})
                for addr, want in exp_mem.items():
                    got = actual_mem.get(addr)
                    if got != want:
                        diffs.append(f"m[{addr}]: exp={want} got={got}")
                        if len(diffs) >= 4:
                            break
            if diffs:
                raise Failure("semantic_mismatch", "GIMMIX snapshot mismatch: " + ", ".join(diffs))
            return {
                "case": rel,
                "kind": "pass",
                "instructions": st["instructions"],
                "upsilon": st["upsilon"],
                "mu": st["mu"],
                "reg_assertions": len(exp_regs),
                "mem_assertions": len(exp_mem),
                "note": "",
            }
        except Failure as err:
            return {
                "case": rel,
                "kind": err.kind,
                "reg_assertions": 0,
                "mem_assertions": 0,
                "note": " ".join(str(err).split()),
            }

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, files))
    for r in results:
        if verbose or r["kind"] != "pass":
            print(f"gimmix/{r['case']:44} {r['kind']:20} {r['note']}", flush=True)
    reg_total = sum(r.get("reg_assertions", 0) for r in results)
    mem_total = sum(r.get("mem_assertions", 0) for r in results)
    return _summarize(
        "gimmix",
        results,
        time.time() - t0,
        extra={
            "reg_assertions_verified": reg_total,
            "mem_assertions_verified": mem_total,
            "total_state_assertions_verified": reg_total + mem_total,
        },
    )


def _check_checksmix_expect(expect_path: Path, stdout: bytes, state: dict) -> None:
    exp_exit = None
    exp_lines: list[str] = []
    for raw in expect_path.read_text(errors="replace").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("exit "):
            exp_exit = int(line.split()[1])
        elif line.startswith("line "):
            exp_lines.append(line[5:])
    if exp_exit is not None and state["exit_code"] % 256 != exp_exit:
        raise Failure("semantic_mismatch", f"EXPECT exit {exp_exit} vs {state['exit_code']}")
    if exp_lines:
        got_lines = stdout.decode(errors="replace").splitlines()
        # checksmix EXPECT `line ...` rules assert exact expected output lines (not necessarily grouped in emission order).
        if Counter(got_lines) != Counter(exp_lines):
            raise Failure(
                "semantic_mismatch",
                f"EXPECT stdout mismatch: got {len(got_lines)} lines vs {len(exp_lines)} expected",
            )


def run_checksmix(jobs: int = 8, verbose: bool = False) -> dict:
    base = CORPUS_ROOT / "checksmix"
    if not base.is_dir():
        raise SystemExit(f"Missing {base}. Run `python3 scripts/fetch_corpus.py --only checksmix`.")
    files = sorted((base / "tests/golden").rglob("program.mms")) + sorted((base / "examples").glob("*.mms"))
    t0 = time.time()

    def one(src: Path) -> dict:
        rel = src.relative_to(base).as_posix()
        expect_path = src.parent / "EXPECT"
        cb = (lambda out, st: _check_checksmix_expect(expect_path, out, st)) if expect_path.is_file() else None
        try:
            st = compare(src, seconds=20, buf_size=1000, check_stdout=cb)
            return {
                "case": rel,
                "kind": "pass",
                "expect_verified": bool(cb),
                "instructions": st["instructions"],
                "upsilon": st["upsilon"],
                "mu": st["mu"],
                "note": "",
            }
        except Failure as err:
            return {
                "case": rel,
                "kind": err.kind,
                "expect_verified": False,
                "note": " ".join(str(err).split()),
            }

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, files))
    for r in results:
        if verbose or r["kind"] != "pass":
            print(f"checksmix/{r['case']:41} {r['kind']:20} {r['note']}", flush=True)
    return _summarize(
        "checksmix",
        results,
        time.time() - t0,
        extra={"golden_expect_verified": sum(1 for r in results if r.get("expect_verified"))},
    )


def run_mmixbuch(jobs: int = 8, verbose: bool = False) -> dict:
    base = CORPUS_ROOT / "mmixbuch"
    if not base.is_dir():
        raise SystemExit(f"Missing {base}. Run `python3 scripts/fetch_corpus.py --only mmixbuch`.")
    files = sorted(base.rglob("*.mms"))
    t0 = time.time()

    stdin_fixtures = {
        "Programme/append/rahmen.mms": b"-12345\n",
        "Programme/datenstrukt/einlesen.mms": b"Hallo MMIX\n",
        "Programme/mmix-intro/simple-input.mms": b"Hallo MMIX\n",
        "Programme/mmix-intro/simple-input-is.mms": b"Hallo MMIX\n",
    }
    infinite_demos = {
        "Programme/append/div0endlos.mms",
        "Programme/verzweig/pbnn-fehler.mms",
    }

    def one(src: Path) -> dict:
        rel = src.relative_to(base).as_posix()
        kw: dict = {"seconds": 2 if rel in infinite_demos else 6, "buf_size": 1000}
        if rel in stdin_fixtures:
            kw.update(input_file="stdin.txt", fixtures={"stdin.txt": stdin_fixtures[rel]})
        if rel == "Programme/datenstrukt/argv.mms":
            kw["args"] = ["alpha", "beta", "gamma"]
        if rel == "Programme/betrieb/copy.mms":
            kw.update(args=["in.txt"], fixtures={"in.txt": b"line1\nline2\n"})
        try:
            st = compare(src, **kw)
            return {
                "case": rel,
                "kind": "pass",
                "instructions": st["instructions"],
                "upsilon": st["upsilon"],
                "mu": st["mu"],
                "note": "",
            }
        except Failure as err:
            return {"case": rel, "kind": err.kind, "note": " ".join(str(err).split())}

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, files))
    for r in results:
        if verbose or r["kind"] != "pass":
            print(f"mmixbuch/{r['case']:42} {r['kind']:20} {r['note']}", flush=True)
    return _summarize("mmixbuch", results, time.time() - t0)


def run_mmixmasters(jobs: int = 8, verbose: bool = False) -> dict:
    base = CORPUS_ROOT / "mmixmasters"
    if not base.is_dir():
        raise SystemExit(f"Missing {base}. Run `python3 scripts/fetch_corpus.py --only mmixmasters`.")
    files = sorted(base.rglob("*.mms"))
    t0 = time.time()

    def one(src: Path) -> dict:
        rel = src.relative_to(base).as_posix()
        txt = src.read_text(errors="replace")
        # MMIXmasters brackets test harnesses with `<<<---` / `--->>>` markers.
        cleaned = re.sub(r"(?m)^(<<<---|--->>>)", r"%\1", txt)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / src.name
                p.write_text(cleaned)
                st = compare(p, seconds=6, buf_size=1000)
            return {
                "case": rel,
                "kind": "pass",
                "instructions": st["instructions"],
                "upsilon": st["upsilon"],
                "mu": st["mu"],
                "note": "",
            }
        except Failure as err:
            return {"case": rel, "kind": err.kind, "note": " ".join(str(err).split())}

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, files))
    for r in results:
        if verbose or r["kind"] != "pass":
            print(f"mmixmasters/{r['case']:39} {r['kind']:20} {r['note']}", flush=True)
    return _summarize("mmixmasters", results, time.time() - t0)


RUNNERS = {
    "mmixware-2025": run_mmixware_2025,
    "gimmix": run_gimmix,
    "checksmix": run_checksmix,
    "mmixbuch": run_mmixbuch,
    "mmixmasters": run_mmixmasters,
}


def print_summary(reports: list[dict]) -> None:
    print(f"\n{'suite':16} {'pass':>6} {'mismatch':>9} {'unsup':>6} {'timeout':>8} {'asm_fail':>9} {'total':>6}  notes")
    for r in reports:
        c = r["counts"]
        notes = []
        if "total_state_assertions_verified" in r:
            notes.append(
                f"{r['reg_assertions_verified']:,} reg + {r['mem_assertions_verified']:,} mem octas verified"
            )
        if "golden_expect_verified" in r:
            notes.append(f"{r['golden_expect_verified']} golden EXPECT verified")
        notes.append(f"{r['total_instructions']:,} insns, {r['total_upsilon']:,}υ, {r['total_mu']:,}μ ({r['elapsed_s']:.1f}s)")
        print(
            f"{r['suite']:16} {c['pass']:6} {c['semantic_mismatch']:9} "
            f"{c['unsupported_feature']:6} {c['timeout']:8} {c['assembler_failure']:9} "
            f"{r['total']:6}  {'; '.join(notes)}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", nargs="+", choices=[*RUNNERS.keys(), "all"], default=["all"])
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--json", type=Path)
    opts = parser.parse_args()

    selected = list(RUNNERS.keys()) if "all" in opts.suite else opts.suite
    reports = [RUNNERS[name](jobs=opts.jobs, verbose=opts.verbose) for name in selected]
    print_summary(reports)
    if opts.json:
        opts.json.write_text(json.dumps(reports, indent=2) + "\n")
    bad = sum(r["counts"]["semantic_mismatch"] + r["counts"]["unsupported_feature"] for r in reports)
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
