#!/usr/bin/env python3
"""Classified differential runner over Martin Ruckert's *The MMIX Supplement*.

Every .tst specification in third_party/corpus/supplement/expansion_index.json
and every cleanly expanded test case receives an explicit classification with
zero omissions from the denominator:
  - pass                 C mmix and Lean mmix-run agree bit-for-bit on stdout,
                         exit code (0), halt PC, instructions, branch guesses,
                         and exact (υ, μ) cost
  - semantic_mismatch    any divergence between C mmix and Lean mmix-run
  - unsupported_feature  mmix-run reported UnsupportedKind
  - guest_failure        both simulators agreed on a nonzero guest exit code
  - missing_fixture      .tst could not expand due to missing upstream include
  - timeout              execution exceeded the per-case time budget
  - assembler_failure    pinned mmixal rejected the source

With --verify-runtime, patches the latent shift bug in upstream lib/runtime.mms
(`SRU $255,$255,32` -> `SRU $255,$255,40`, reading SUBSUBVERSION instead of the
reserved zero byte of rN) so Knuth/Ruckert's internal rI cycle-count assertions
execute and are verified in both simulators.
"""
import argparse
from collections import Counter, defaultdict
import concurrent.futures
import json
from pathlib import Path
import tempfile
import time

from diff_mmix import ROOT, Failure, compare

SUPP_ROOT = ROOT / "third_party/corpus/supplement"
GEN_ROOT = SUPP_ROOT / "generated"
INDEX_PATH = SUPP_ROOT / "expansion_index.json"

KINDS = (
    "pass",
    "semantic_mismatch",
    "unsupported_feature",
    "guest_failure",
    "missing_fixture",
    "timeout",
    "assembler_failure",
)

# TAOCP Vol 1 §1.3.3 eq. (7) permutation example for Program A & Program B.
PERM_INPUT = b"(a c f g)(b c d)(a e d)(f a d e)(b g f a e)\n"
RUNTIME_MARKER = "do not measure runtimes if SUBSUBVERSION is even"
RUNTIME_BUG = "SRU\t$255,$255,32"
RUNTIME_FIX = "SRU\t$255,$255,40"


def run_case(rel: str, seconds: int, verify_runtime: bool) -> dict:
    src = GEN_ROOT / rel
    sec = Path(rel).parent.as_posix()
    text = src.read_text(errors="replace")
    has_rt = RUNTIME_MARKER in text

    kw: dict = {"seconds": seconds, "buf_size": 1000}
    if rel in ("1.3.3/1-proga.tst.mms", "1.3.3/1-progb.tst.mms"):
        kw.update(input_file="perm.in", fixtures={"perm.in": PERM_INPUT})

    def execute(path: Path) -> dict:
        st = compare(path, **kw)
        # MMIXware tests leave $255 untouched (e.g. Main=#100 or Data_Segment) on
        # success and explicitly SET $255,1 (value mismatch) or 2 (runtime mismatch)
        # on failure, so POSIX exit status (exit_code % 256) is the test verdict.
        if st["exit_code"] % 256 != 0:
            raise Failure("guest_failure", f"guest exit_code={st['exit_code']} (posix={st['exit_code'] % 256})")
        return st

    try:
        if verify_runtime and has_rt:
            patched = text.replace(RUNTIME_BUG, RUNTIME_FIX)
            if patched == text:
                raise Failure("semantic_mismatch", "runtime.mms marker present without SRU 32")
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / src.name
                p.write_text(patched)
                st = execute(p)
        else:
            st = execute(src)
        return {
            "case": rel,
            "section": sec,
            "kind": "pass",
            "runtime_checked": bool(verify_runtime and has_rt),
            "instructions": st["instructions"],
            "upsilon": st["upsilon"],
            "mu": st["mu"],
            "note": "",
        }
    except Failure as err:
        return {
            "case": rel,
            "section": sec,
            "kind": err.kind,
            "runtime_checked": bool(verify_runtime and has_rt),
            "note": " ".join(str(err).split()),
        }


def run_suite(
    section: str | None = None,
    seconds: int = 6,
    jobs: int = 8,
    verify_runtime: bool = False,
    runtime_only: bool = False,
    verbose: bool = False,
) -> dict:
    if not INDEX_PATH.is_file():
        raise SystemExit(
            f"Missing {INDEX_PATH}. Run `python3 scripts/fetch_corpus.py --only supplement` first."
        )
    index = json.loads(INDEX_PATH.read_text())
    records = index["records"]

    cases: list[str] = []
    missing_tsts: list[dict] = []
    for rec in records:
        sec = Path(rec["tst"]).parent.as_posix()
        if section and sec != section and not sec.startswith(section + "."):
            continue
        if rec["status"] != "ok":
            missing_tsts.append(rec)
        for c in rec["cases"]:
            if runtime_only:
                txt = (GEN_ROOT / c).read_text(errors="replace")
                if RUNTIME_MARKER not in txt:
                    continue
            cases.append(c)

    t0 = time.time()
    results: list[dict] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        futs = [ex.submit(run_case, rel, seconds, verify_runtime) for rel in cases]
        for fut in futs:
            res = fut.result()
            results.append(res)
            if verbose or res["kind"] not in ("pass",):
                flag = " [rI]" if res.get("runtime_checked") else ""
                print(
                    f"supplement/{res['case']:42} {res['kind']:20}{flag} {res['note']}",
                    flush=True,
                )

    elapsed = time.time() - t0
    counts = Counter(r["kind"] for r in results)
    if not runtime_only:
        counts["missing_fixture"] += sum(1 for r in missing_tsts if r["status"] == "missing_fixture")

    by_chapter: dict[str, Counter] = defaultdict(Counter)
    for r in results:
        chap = r["section"].split(".")[0]
        by_chapter[f"Ch.{chap}"][r["kind"]] += 1

    rt_checked_pass = sum(1 for r in results if r["kind"] == "pass" and r.get("runtime_checked"))
    rt_checked_total = sum(1 for r in results if r.get("runtime_checked"))
    total_insns = sum(r.get("instructions", 0) for r in results if r["kind"] == "pass")
    total_upsilon = sum(r.get("upsilon", 0) for r in results if r["kind"] == "pass")
    total_mu = sum(r.get("mu", 0) for r in results if r["kind"] == "pass")

    return {
        "suite": "supplement" + ("+runtime" if verify_runtime else ""),
        "elapsed_s": round(elapsed, 2),
        "tst_total": len(records) if not section else sum(
            1 for r in records if Path(r["tst"]).parent.as_posix() == section
            or Path(r["tst"]).parent.as_posix().startswith(section + ".")
        ),
        "tst_missing_or_partial": len(missing_tsts),
        "cases_evaluated": len(results),
        "runtime_assertions_passed": rt_checked_pass,
        "runtime_assertions_total": rt_checked_total,
        "total_instructions": total_insns,
        "total_upsilon": total_upsilon,
        "total_mu": total_mu,
        "counts": {k: counts[k] for k in KINDS},
        "by_chapter": {ch: dict(cnt) for ch, cnt in sorted(by_chapter.items())},
        "non_pass": [r for r in results if r["kind"] != "pass"],
        "missing_tsts": [
            {"tst": r["tst"], "status": r["status"], "error": r["error"]}
            for r in missing_tsts
        ],
    }


def print_summary(report: dict) -> None:
    print(f"\n=== The MMIX Supplement ({report['suite']}) — {report['elapsed_s']:.1f}s ===")
    print(
        f"Evaluated {report['cases_evaluated']} expanded cases "
        f"(from {report['tst_total']} .tst files; {report['tst_missing_or_partial']} upstream partial/missing)"
    )
    if report["runtime_assertions_total"]:
        print(
            f"Internal rI runtime.mms assertions (SRU 40): "
            f"{report['runtime_assertions_passed']}/{report['runtime_assertions_total']} passed"
        )
    print(
        f"Executed {report['total_instructions']:,} instructions, "
        f"{report['total_upsilon']:,} υ, {report['total_mu']:,} μ"
    )
    print(f"\n{'classification':22} {'count':>8}")
    for k in KINDS:
        print(f"{k:22} {report['counts'][k]:8}")
    print(f"{'total':22} {sum(report['counts'].values()):8}")
    if report["by_chapter"]:
        print("\nBy TAOCP chapter (expanded cases):")
        for ch, cnt in report["by_chapter"].items():
            parts = ", ".join(f"{k}={v}" for k, v in sorted(cnt.items()))
            print(f"  {ch:6} {parts}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--section", help="restrict to a TAOCP section prefix (e.g. 5.2.2 or 4)")
    parser.add_argument("--full", action="store_true", help="use 90s timeout to run N=1000/10000 stress cases")
    parser.add_argument("--seconds", type=int, help="explicit per-case timeout in seconds")
    parser.add_argument("--jobs", type=int, default=8, help="parallel worker threads")
    parser.add_argument("--verify-runtime", action="store_true", help="activate runtime.mms rI checks (SRU 40)")
    parser.add_argument("--runtime-only", action="store_true", help="only run cases containing runtime.mms")
    parser.add_argument("--verbose", action="store_true", help="print every passing case")
    parser.add_argument("--json", type=Path, help="write machine-readable JSON report")
    opts = parser.parse_args()

    seconds = opts.seconds if opts.seconds is not None else (90 if opts.full else 6)
    report = run_suite(
        section=opts.section,
        seconds=seconds,
        jobs=opts.jobs,
        verify_runtime=opts.verify_runtime or opts.runtime_only,
        runtime_only=opts.runtime_only,
        verbose=opts.verbose,
    )
    print_summary(report)
    if opts.json:
        opts.json.write_text(json.dumps(report, indent=2) + "\n")
    bad = (
        report["counts"]["semantic_mismatch"]
        + report["counts"]["unsupported_feature"]
        + report["counts"]["guest_failure"]
    )
    if bad or not report["counts"]["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
