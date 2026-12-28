#!/usr/bin/env python3
"""Unified CLI entrypoint for the organized MMIX execution & cost test library.

Suites:
  unit          Existing directed & fuzz oracle gates (fuzz_isa, fuzz_fp, fuzz_trips, demo_oracle)
  cost          Exhaustive (υ, μ) opcode/branch/rI/rU probes + Supplement runtime.mms rI assertions
  corpus        Existing Knuth mmixware (49) + mmixsamples (18) differential suite
  supplement    Martin Ruckert's *The MMIX Supplement to TAOCP* (895 expanded cases + rI checks)
  gimmix        Nils-TUD/GIMMIX user-mode suite (77 programs, 27,965 register + memory assertions)
  checksmix     jac18281828/checksmix golden benchmarks (EXPECT ground truth) & examples
  mmixbuch      Das MMIX Buch companion textbook suite (69 programs)
  mmixmasters   MMIXmasters TAOCP archive (42 programs)
  mmixware-2025 Knuth's 5 newer Stanford Vol 4 programs (2025)
  external      Shorthand for: supplement gimmix checksmix mmixbuch mmixmasters mmixware-2025
  all           Every suite above
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

TESTS_DIR = Path(__file__).resolve().parent
ROOT = TESTS_DIR.parents[1]
MANIFEST_PATH = ROOT / "corpus/manifest.json"

sys.path.insert(0, str(TESTS_DIR))
import cost_suite
import external_suites
import supplement_suite

SUITE_GROUPS = {
    "external": ["supplement", "gimmix", "checksmix", "mmixbuch", "mmixmasters", "mmixware-2025"],
    "all": [
        "unit",
        "cost",
        "corpus",
        "supplement",
        "gimmix",
        "checksmix",
        "mmixbuch",
        "mmixmasters",
        "mmixware-2025",
    ],
}


def list_library() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text())
    print("=== Organized MMIX Test Library ===\n")
    print(f"{'corpus':16} {'status':10} {'category':18} {'location':34} title")
    for name, spec in manifest["corpora"].items():
        loc = ROOT / spec["location"]
        status = "ready" if loc.is_dir() else "missing"
        print(f"{name:16} {status:10} {spec['category']:18} {spec['location']:34} {spec['title']}")
    print("\nRun `python3 scripts/fetch_corpus.py` to fetch/refresh missing corpora.")
    print("Run `python3 mmix-run/tests/test_library.py --suite all` to verify execution & cost modelling.")


def run_subprocess_gate(script_name: str) -> dict:
    t0 = time.time()
    p = subprocess.run([sys.executable, str(TESTS_DIR / script_name)], cwd=ROOT)
    return {
        "gate": script_name,
        "ok": p.returncode == 0,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--list", action="store_true", help="list registered corpora and their local status")
    parser.add_argument(
        "--suite",
        nargs="+",
        default=["cost", "external"],
        choices=[
            "unit",
            "cost",
            "corpus",
            "supplement",
            "gimmix",
            "checksmix",
            "mmixbuch",
            "mmixmasters",
            "mmixware-2025",
            "external",
            "all",
        ],
        help="suites to execute (default: cost external)",
    )
    parser.add_argument("--full", action="store_true", help="run slow N=1000/10000 supplement stress tests (90s timeout)")
    parser.add_argument("--jobs", type=int, default=8, help="parallel workers for corpus suites")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--json", type=Path, help="save combined summary JSON report")
    opts = parser.parse_args()

    if opts.list:
        list_library()
        return

    expanded: list[str] = []
    for s in opts.suite:
        for item in SUITE_GROUPS.get(s, [s]):
            if item not in expanded:
                expanded.append(item)

    t_all = time.time()
    summary: dict = {"suites": {}}
    failed_suites: list[str] = []

    if "unit" in expanded:
        print("\n================ [unit] Fuzz & Verified Demo Oracle Gates ================", flush=True)
        unit_results = []
        for script in ("fuzz_isa.py", "fuzz_fp.py", "fuzz_trips.py", "demo_oracle.py"):
            print(f"\n--- {script} ---", flush=True)
            res = run_subprocess_gate(script)
            unit_results.append(res)
            if not res["ok"]:
                failed_suites.append(f"unit/{script}")
        summary["suites"]["unit"] = unit_results

    if "cost" in expanded:
        print("\n================ [cost] Exact (υ, μ), Branch & rI/rU Cost Suite ================", flush=True)
        probes = cost_suite.run_cost_probes(jobs=opts.jobs)
        print(f"Isolated cost-table probes: {probes['passed']}/{probes['total']} PASS ({probes['elapsed_s']:.1f}s)")
        rt = None
        # If supplement is also running right after with --verify-runtime, still report runtime checks cleanly
        if "supplement" not in expanded and supplement_suite.INDEX_PATH.is_file():
            rt = supplement_suite.run_suite(
                seconds=90 if opts.full else 30,
                jobs=opts.jobs,
                verify_runtime=True,
                runtime_only=True,
                verbose=opts.verbose,
            )
            print(
                f"Supplement rI assertions (SRU 40): "
                f"{rt['runtime_assertions_passed']}/{rt['runtime_assertions_total']} PASS ({rt['elapsed_s']:.1f}s)"
            )
        summary["suites"]["cost"] = {"probes": probes, "supplement_runtime": rt}
        rt_bad = 0 if not rt else (
            rt["counts"]["semantic_mismatch"] + rt["counts"]["unsupported_feature"] + rt["counts"]["guest_failure"]
        )
        if probes["failed"] or rt_bad:
            failed_suites.append("cost")

    if "corpus" in expanded:
        print("\n================ [corpus] Knuth mmixware + mmixsamples ================", flush=True)
        res = run_subprocess_gate("corpus_suite.py")
        summary["suites"]["corpus"] = res
        if not res["ok"]:
            failed_suites.append("corpus")

    if "supplement" in expanded:
        print("\n================ [supplement] The MMIX Supplement to TAOCP (+rI checks) ================", flush=True)
        rep = supplement_suite.run_suite(
            seconds=90 if opts.full else 6,
            jobs=opts.jobs,
            verify_runtime=True,
            verbose=opts.verbose,
        )
        supplement_suite.print_summary(rep)
        summary["suites"]["supplement"] = rep
        bad = rep["counts"]["semantic_mismatch"] + rep["counts"]["unsupported_feature"] + rep["counts"]["guest_failure"]
        if bad or not rep["counts"]["pass"]:
            failed_suites.append("supplement")

    ext_names = [n for n in ("gimmix", "checksmix", "mmixbuch", "mmixmasters", "mmixware-2025") if n in expanded]
    if ext_names:
        print("\n================ [external] Curated External MMIX Corpora ================", flush=True)
        ext_reports = []
        for name in ext_names:
            rep = external_suites.RUNNERS[name](jobs=opts.jobs, verbose=opts.verbose)
            ext_reports.append(rep)
            summary["suites"][name] = rep
            if rep["counts"]["semantic_mismatch"] or rep["counts"]["unsupported_feature"]:
                failed_suites.append(name)
        external_suites.print_summary(ext_reports)

    summary["elapsed_s"] = round(time.time() - t_all, 2)
    summary["failed_suites"] = failed_suites

    print(f"\n================ Summary ({summary['elapsed_s']:.1f}s) ================")
    if failed_suites:
        print(f"FAILED SUITES: {', '.join(failed_suites)}")
    else:
        print(f"ALL SELECTED SUITES PASSED ({', '.join(expanded)}) — 0 semantic or cost mismatches.")

    if opts.json:
        opts.json.write_text(json.dumps(summary, indent=2) + "\n")
    if failed_suites:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
