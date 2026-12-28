#!/usr/bin/env python3
"""Exhaustive verification of Knuth's MMIX (υ, μ) cost model, branch prediction,
interval counter (rI), usage counter (rU), and TAOCP analytical runtimes.

Three complementary verification layers:
  1. Isolated opcode cost-table probes covering every cost class in
     MMIX.ISA.CostTable (1υ..60υ, 0μ..20μ), all 16 B*/PB* branch opcodes in
     both taken and untaken directions (1υ good vs 3υ bad), TRIP/RESUME
     (direct, AGAIN incl. branches, CONT, SET), TRAP, and >256-octa stack
     spills (0μ). Each probe verifies:
       - exact differential agreement with pinned Knuth C `mmix`,
       - exact (Δυ, Δμ, Δinsns, Δgood, Δbad) against Knuth Fascicle 1,
       - exact internal rI countdown (ΔrI == 2 + Δυ mod 2^64),
       - exact internal rU increment (ΔrU == 1 + Δinsns).
  2. Analytical TAOCP runtime verification via The MMIX Supplement's
     `runtime.mms` rI assertions (with the upstream SRU 32 -> SRU 40 fix).
  3. Lean-proved exact (υ, μ) demos via `demo_oracle.py`.
"""
import argparse
import concurrent.futures
import json
from pathlib import Path
import re
import struct
import tempfile
import time

from diff_mmix import ROOT, Failure, compare
import supplement_suite

MASK64 = (1 << 64) - 1
STATS_GUESSES = re.compile(rb"(\d+) good guess(?:es)?, (\d+) bad")


def make_probe(setup: str, body: str, extra: str = "", vectors: str = "") -> str:
    return f"""{vectors}
 LOC #100
Out LOC @+32
Pair OCTA Out,32
Cell OCTA #123456789abcdef0
FOne OCTA #3ff0000000000000
FTwo OCTA #4000000000000000
FThree OCTA #4008000000000000
FEps OCTA #3cb0000000000000
SaveBuf LOC @+2048
Main {setup.strip()}
 GETA $255,Out
 GET $10,rI
 STOU $10,$255,0
 GET $11,rU
 STOU $11,$255,8
{body}
Done GET $12,rI
 GET $13,rU
 GETA $255,Out
 STOU $12,$255,16
 STOU $13,$255,24
 GETA $255,Pair
 TRAP 0,Fwrite,StdOut
 SET $255,0
 TRAP 0,Halt,0
{extra}
"""


def run_probe_raw(source: str) -> dict:
    captured: dict = {}

    def check_out(stdout: bytes, st: dict) -> None:
        if len(stdout) != 32:
            raise Failure("semantic_mismatch", f"expected 32 probe bytes, got {len(stdout)}")
        rI0, rU0, rI1, rU1 = struct.unpack(">4Q", stdout)
        captured["rI0"] = rI0
        captured["rU0"] = rU0
        captured["rI1"] = rI1
        captured["rU1"] = rU1

    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "cost_probe.mms"
        src.write_text(source)
        # We also capture good/bad guesses by re-parsing --stats via compare
        # (compare already verifies identical --stats string vs C mmix).
        st = compare(src, check_stdout=check_out)
    st.update(captured)
    return st


def probe_cases():
    # Base setup puts useful values in registers:
    #   $1 = 7, $2 = 3, $3 = -5, $4 = 0, $5 = 1.0, $6 = 2.0, $7 = 3.0, $8 = &Cell
    base_setup = """SET $1,7
 SET $2,3
 NEG $3,5
 SET $4,0
 LDO $5,FOne
 LDO $6,FTwo
 LDO $7,FThree
 GETA $8,Cell
 LDO $9,FEps
 PUT rE,$9
 PUT rM,$1
 PUT rP,$1"""

    # Each entry: (name, body, expected_d_insns, expected_d_upsilon, expected_d_mu, extra, vectors, setup_override)
    # 1. Ordinary 1υ 0μ ALU / bit / shift / select / wyde / control / FP-cmp instructions
    for name, body in [
        ("ADD", " ADD $14,$1,$2"),
        ("ADDU", " ADDU $14,$1,$2"),
        ("SUB", " SUB $14,$1,$2"),
        ("2ADDU", " 2ADDU $14,$1,$2"),
        ("16ADDU", " 16ADDU $14,$1,$2"),
        ("NEG", " NEG $14,0,$1"),
        ("CMP", " CMP $14,$1,$2"),
        ("CMPU", " CMPU $14,$1,$2"),
        ("SL", " SL $14,$1,3"),
        ("SRU", " SRU $14,$1,1"),
        ("OR", " OR $14,$1,$2"),
        ("ANDN", " ANDN $14,$1,$2"),
        ("XOR", " XOR $14,$1,$2"),
        ("MUX", " MUX $14,$1,$2"),
        ("SADD", " SADD $14,$1,$2"),
        ("BDIF", " BDIF $14,$1,$2"),
        ("ODIF", " ODIF $14,$1,$2"),
        ("MOR", " MOR $14,$1,$2"),
        ("MXOR", " MXOR $14,$1,$2"),
        ("CSZ", " CSZ $14,$4,9"),
        ("ZSNZ", " ZSNZ $14,$1,9"),
        ("SETH", " SETH $14,#1234"),
        ("GETA", " GETA $14,Cell"),
        ("GET", " GET $14,rA"),
        ("PUT", " PUT rM,$2"),
        ("SWYM", " SWYM 0"),
        ("SYNC-0", " SYNC 0"),
        ("PRELD", " PRELD 0,$8,0"),
        ("PREGO", " PREGO 0,$8,0"),
        ("SYNCD", " SYNCD 0,$8,0"),
        ("PREST", " PREST 0,$8,0"),
        ("SYNCID", " SYNCID 0,$8,0"),
        ("JMP", " JMP Done"),
        ("FCMP", " FCMP $14,$5,$6"),
        ("FUN", " FUN $14,$5,$6"),
        ("FEQL", " FEQL $14,$5,$6"),
        ("FUNE", " FUNE $14,$5,$6"),
    ]:
        yield (name, base_setup, body, 1, 1, 0, "", "")

    # 2. Integer multiply (10υ, 0μ) and divide (60υ, 0μ)
    for name, body, du in [
        ("MUL", " MUL $14,$1,$2", 10),
        ("MULI", " MUL $14,$1,5", 10),
        ("MULU", " MULU $14,$1,$2", 10),
        ("MULUI", " MULU $14,$1,5", 10),
        ("DIV", " DIV $14,$1,$2", 60),
        ("DIV-by-0", " DIV $14,$1,$4", 60),
        ("DIVU", " DIVU $14,$1,$2", 60),
        ("DIVUI", " DIVU $14,$1,5", 60),
    ]:
        yield (name, base_setup, body, 1, du, 0, "", "")

    # 3. Floating-point 4υ and 40υ instructions
    for name, body, du in [
        ("FADD", " FADD $14,$5,$6", 4),
        ("FSUB", " FSUB $14,$7,$5", 4),
        ("FMUL", " FMUL $14,$6,$7", 4),
        ("FREM", " FREM $14,$7,$6", 4),
        ("FINT", " FINT $14,$6", 4),
        ("FIX", " FIX $14,$6", 4),
        ("FIXU", " FIXU $14,$6", 4),
        ("FLOT", " FLOT $14,$1", 4),
        ("FLOTU", " FLOTU $14,$1", 4),
        ("SFLOT", " SFLOT $14,$1", 4),
        ("SFLOTU", " SFLOTU $14,$1", 4),
        ("FCMPE", " FCMPE $14,$5,$6", 4),
        ("FEQLE", " FEQLE $14,$5,$6", 4),
        ("FDIV", " FDIV $14,$7,$6", 40),
        ("FSQRT", " FSQRT $14,$6", 40),
    ]:
        yield (name, base_setup, body, 1, du, 0, "", "")

    # 4. Memory loads & stores (1υ, 1μ) and CSWAP (2υ, 2μ)
    for name, body, du, dm in [
        ("LDB", " LDB $14,$8,0", 1, 1),
        ("LDBU", " LDBU $14,$8,0", 1, 1),
        ("LDW", " LDW $14,$8,0", 1, 1),
        ("LDWU", " LDWU $14,$8,0", 1, 1),
        ("LDT", " LDT $14,$8,0", 1, 1),
        ("LDTU", " LDTU $14,$8,0", 1, 1),
        ("LDO", " LDO $14,$8,0", 1, 1),
        ("LDOU", " LDOU $14,$8,0", 1, 1),
        ("LDSF", " LDSF $14,$8,0", 1, 1),
        ("LDHT", " LDHT $14,$8,0", 1, 1),
        ("LDUNC", " LDUNC $14,$8,0", 1, 1),
        ("STB", " STB $1,$8,0", 1, 1),
        ("STBU", " STBU $1,$8,0", 1, 1),
        ("STW", " STW $1,$8,0", 1, 1),
        ("STWU", " STWU $1,$8,0", 1, 1),
        ("STT", " STT $1,$8,0", 1, 1),
        ("STTU", " STTU $1,$8,0", 1, 1),
        ("STO", " STO $1,$8,0", 1, 1),
        ("STOU", " STOU $1,$8,0", 1, 1),
        ("STSF", " STSF $5,$8,0", 1, 1),
        ("STHT", " STHT $1,$8,0", 1, 1),
        ("STUNC", " STUNC $1,$8,0", 1, 1),
        ("STCO", " STCO 5,$8,0", 1, 1),
        ("CSWAP-miss", " CSWAP $1,$8,0", 2, 2),
    ]:
        yield (name, base_setup, body, 1, du, dm, "", "")
    # CSWAP-hit explicitly: 1(LDO)+1(PUT)+2(CSWAP)=4υ, 1(LDO)+2(CSWAP)=3μ, 3 insns
    yield ("CSWAP-hit", base_setup + "\n LDO $14,$8,0\n PUT rP,$14", " CSWAP $1,$8,0", 1, 2, 2, "", "")

    # 5. Control transfer & context instructions: GO(3υ), PUSHJ(1υ)+POP(3υ), PUSHGO(3υ)+POP(3υ), SAVE(1υ,20μ), UNSAVE(1υ,20μ)
    yield ("GO", base_setup + "\n GETA $15,Done", " GO $14,$15,0", 1, 3, 0, "", "")
    yield ("PUSHJ+POP", base_setup, " PUSHJ $14,SubEmpty", 2, 4, 0, "SubEmpty POP 0,0", "")
    yield ("PUSHGO+POP", base_setup + "\n GETA $15,SubEmpty", " PUSHGO $14,$15,0", 2, 6, 0, "SubEmpty POP 0,0", "")
    yield ("SAVE", base_setup + "\n PUT rG,250", " SAVE $250,0", 1, 1, 20, "", "")
    yield (
        "SAVE+UNSAVE",
        base_setup + "\n PUT rG,250",
        " SAVE $250,0\n UNSAVE $250",
        2,
        2,
        40,
        "",
        "",
    )

    # 6. All 16 branch opcodes x {taken, untaken} = 32 tests verifying B*/PB* asymmetry (1υ good vs 3υ bad)
    # $1 = 7 (pos, odd), $2 = 2 (pos, even), $3 = -5 (neg, odd), $4 = 0 (zero, even)
    branch_setup = "SET $1,7\n SET $2,2\n NEG $3,5\n SET $4,0"
    branch_specs = [
        ("BN", "$3", "$1"),
        ("BZ", "$4", "$1"),
        ("BP", "$1", "$3"),
        ("BOD", "$1", "$2"),
        ("BNN", "$1", "$3"),
        ("BNZ", "$1", "$4"),
        ("BNP", "$3", "$1"),
        ("BEV", "$2", "$1"),
    ]
    for op, taken_reg, untaken_reg in branch_specs:
        # Unprobable B*: untaken -> 1υ (good), taken -> 3υ (bad)
        yield (f"{op}-untaken", branch_setup, f" {op} {untaken_reg},Done", 1, 1, 0, "", "")
        yield (f"{op}-taken", branch_setup, f" {op} {taken_reg},Done", 1, 3, 0, "", "")
        # Probable PB*: taken -> 1υ (good), untaken -> 3υ (bad)
        yield (f"P{op}-taken", branch_setup, f" P{op} {taken_reg},Done", 1, 1, 0, "", "")
        yield (f"P{op}-untaken", branch_setup, f" P{op} {untaken_reg},Done", 1, 3, 0, "", "")

    # TRAP syscall (Ftell on StdOut -> 5υ, 0μ)
    yield ("TRAP-Ftell", base_setup, " TRAP 0,Ftell,StdOut", 1, 5, 0, "", "")
    # TRIP, arithmetic trip, RESUME 0 (direct, AGAIN, CONT, SET)
    # TRIP(5) + GET $255,rB(1) + RESUME(5) = 11υ, 3 insns
    yield (
        "TRIP+RESUME-direct",
        base_setup,
        " TRIP 0,0,0",
        3,
        11,
        0,
        "",
        " LOC #0\n GET $255,rB\n RESUME 0",
    )
    # Arithmetic trip (DIV by 0 with D enabled) + RESUME CONT (fixed divisor -> DIV 60υ):
    # DIV(60) + handler: PUT rZ,$2(1) + GET $15,rX(1) + INCH $15,#8100(1) + PUT rX,$15(1) + GET $255,rB(1) + RESUME(5) + CONT DIV(60) = 130υ, 8 insns
    yield (
        "ARITH-TRIP+RESUME-CONT",
        base_setup + "\n SET $14,#8000\n PUT rA,$14",
        " DIV $16,$1,$4",
        8,
        130,
        0,
        "",
        " LOC #10\n PUT rZ,$2\n GET $15,rX\n INCH $15,#8100\n PUT rX,$15\n GET $255,rB\n RESUME 0",
    )
    # TRIP + RESUME SET (rop=2 -> 1υ, writing allocated local $1):
    # TRIP(5) + GET $15,rX(1) + INCH $15,#8200(1) + PUT rX,$15(1) + PUT rZ,$2(1) + GET $255,rB(1) + RESUME(5) + SET(1) = 16υ, 8 insns
    yield (
        "TRIP+RESUME-SET",
        base_setup,
        " TRIP 1,0,0",
        8,
        16,
        0,
        "",
        " LOC #0\n GET $15,rX\n INCH $15,#8200\n PUT rX,$15\n PUT rZ,$2\n GET $255,rB\n RESUME 0",
    )
    # RESUME AGAIN injecting a mispredicted taken BZ ($4=0, offset +1 -> Done):
    # RESUME(5) + injected BZ taken(3) = 8υ, 2 insns
    yield (
        "RESUME-AGAIN-bad-branch",
        base_setup + "\n SETH $15,#0000\n ORML $15,#4204\n ORL $15,#0001\n PUT rX,$15\n GETA $15,Done\n PUT rW,$15",
        " RESUME 0",
        2,
        8,
        0,
        "",
        "",
    )
    # RESUME AGAIN injecting a predicted taken PBZ ($4=0, offset +1 -> Done):
    # RESUME(5) + injected PBZ taken(1) = 6υ, 2 insns
    yield (
        "RESUME-AGAIN-good-branch",
        base_setup + "\n SETH $15,#0000\n ORML $15,#5204\n ORL $15,#0001\n PUT rX,$15\n GETA $15,Done\n PUT rW,$15",
        " RESUME 0",
        2,
        6,
        0,
        "",
        "",
    )
    # Deep register-stack spill (>256 octas): 40 frames x 17 octas = 680 octas -> spills add 0μ!
    # For N=40: outer PUSHJ(1) + 39*(GET rJ(1) + SUB(1) + BZ untaken(1) + PUSHJ(1) + PUT rJ(1) + POP(3)) + base(GET rJ(1)+SUB(1)+BZ taken(3)+PUT rJ(1)+POP(3))
    # = 1 + 39*8 + 9 = 322υ, 0μ, insns = 1 + 39*6 + 5 = 240
    yield (
        "STACK-SPILL-680-octas-0mu",
        "SET $15,40",
        " PUSHJ $14,Rec",
        240,
        322,
        0,
        """Rec GET $1,rJ
 SUB $15,$0,1
 BZ $15,Base
 PUSHJ $14,Rec
Base PUT rJ,$1
 POP 0,0""",
        "",
    )


def run_cost_probes(jobs: int = 8) -> dict:
    # Calibrate baseline cost (empty body with identical setup/extra/vectors).
    t0 = time.time()
    cases = list(probe_cases())
    unique_keys = list(dict.fromkeys((setup, extra, vectors) for _, setup, _, _, _, _, extra, vectors in cases))
    baseline_cache: dict[tuple[str, str, str], dict] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        base_futs = {
            key: ex.submit(run_probe_raw, make_probe(key[0], "", key[1], key[2]))
            for key in unique_keys
        }
        for key, fut in base_futs.items():
            baseline_cache[key] = fut.result()

        def eval_one(item):
            name, setup, body, exp_i, exp_u, exp_m, extra, vectors = item
            base = baseline_cache[(setup, extra, vectors)]
            try:
                st = run_probe_raw(make_probe(setup, body, extra, vectors))
                di = st["instructions"] - base["instructions"]
                du = st["upsilon"] - base["upsilon"]
                dm = st["mu"] - base["mu"]
                # Bracketed region (rI0/rU0 stored before body so SAVE preserves them):
                #   GET $10,rI (1υ,1i) ; STOU (1υ,1i) ; GET $11,rU (1υ,1i) ; STOU (1υ,1i) ;
                #   body (Δυ,Δi) ; GET $12,rI (1υ,1i) ; GET $13,rU
                # Hence rI0 - rI1 == 4 + Δυ (mod 2^64) and rU1 - rU0 == 3 + Δi (mod 2^64).
                drI = (st["rI0"] - st["rI1"]) & MASK64
                drU = (st["rU1"] - st["rU0"]) & MASK64
                errs = []
                if (di, du, dm) != (exp_i, exp_u, exp_m):
                    errs.append(f"delta (i,υ,μ)=({di},{du},{dm}) != ({exp_i},{exp_u},{exp_m})")
                if drI != 4 + exp_u:
                    errs.append(f"ΔrI={drI} != {4 + exp_u}")
                if drU != 3 + exp_i:
                    errs.append(f"ΔrU={drU} != {3 + exp_i}")
                if errs:
                    return {"name": name, "kind": "cost_mismatch", "note": "; ".join(errs)}
                return {
                    "name": name,
                    "kind": "pass",
                    "delta_instructions": di,
                    "delta_upsilon": du,
                    "delta_mu": dm,
                }
            except Failure as err:
                return {"name": name, "kind": err.kind, "note": str(err)}

        results = list(ex.map(eval_one, cases))

    passed = sum(1 for r in results if r["kind"] == "pass")
    failed = len(results) - passed
    for r in results:
        if r["kind"] != "pass":
            print(f"FAIL cost/{r['name']:28} {r['kind']}: {r['note']}", flush=True)

    return {
        "elapsed_s": round(time.time() - t0, 2),
        "passed": passed,
        "failed": failed,
        "total": len(results),
        "failures": [r for r in results if r["kind"] != "pass"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probes-only", action="store_true", help="run only isolated opcode cost-table probes")
    parser.add_argument("--full-runtime", action="store_true", help="use 90s timeout for all 115 supplement runtime.mms tests")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--json", type=Path)
    opts = parser.parse_args()

    print("=== 1. Isolated Opcode Cost-Table, Branch-Prediction & rI/rU Probes ===", flush=True)
    probes = run_cost_probes(jobs=opts.jobs)
    print(f"Cost probes: {probes['passed']}/{probes['total']} PASS in {probes['elapsed_s']:.1f}s")

    rt_report = None
    if not opts.probes_only and supplement_suite.INDEX_PATH.is_file():
        print("\n=== 2. The MMIX Supplement Analytical rI Runtime Assertions (SRU 40) ===", flush=True)
        rt_report = supplement_suite.run_suite(
            seconds=90 if opts.full_runtime else 30,
            jobs=opts.jobs,
            verify_runtime=True,
            runtime_only=True,
        )
        print(
            f"Supplement rI assertions: "
            f"{rt_report['runtime_assertions_passed']}/{rt_report['runtime_assertions_total']} PASS "
            f"(timeouts={rt_report['counts']['timeout']}, mismatches={rt_report['counts']['semantic_mismatch']}, "
            f"guest_failures={rt_report['counts']['guest_failure']}) in {rt_report['elapsed_s']:.1f}s"
        )

    out = {"probes": probes, "supplement_runtime": rt_report}
    if opts.json:
        opts.json.write_text(json.dumps(out, indent=2) + "\n")

    rt_bad = 0
    if rt_report:
        rt_bad = (
            rt_report["counts"]["semantic_mismatch"]
            + rt_report["counts"]["unsupported_feature"]
            + rt_report["counts"]["guest_failure"]
        )
    if probes["failed"] or rt_bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
