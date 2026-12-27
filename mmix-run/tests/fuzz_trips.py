#!/usr/bin/env python3
"""Exercise MMIX-SIM §§122–127, exporting the handler's view via Fwrite."""
from pathlib import Path
import random
import tempfile

from diff_mmix import RUN, WARE, Failure, assemble, compare, invoke
from fuzz_fp import HALF, INF, NORMAL, ONE, SIGN, TWO, bits
from fuzz_isa import probe


def program(ins, ra, y, z, *, rx=0, handler="", setup=""):
    # Record the vector independently of rA. A missing trip leaves $10 zero.
    vectors = "".join(f" LOC #{16*k:x}\n SET $10,{k+1}\n JMP Handler\n" for k in range(9))
    return probe(f"""GETA $4,Inputs
 LDOU $1,$4,0
 LDOU $2,$4,8
 LDOU $5,$4,16
 LDOU $6,$4,24
 SET $3,#feeb
 SET $10,0
 SET $255,#abcd
 PUT rJ,$3
 PUT rA,$5
 {setup}
 {ins}
After GET $20,rA
 GET $21,rR
 GET $22,rU
 GET $23,rI
 SET $24,$255
 GET $25,rYY
 GET $26,rZZ
 GET $27,rH""", [1, 2, 3, *range(10, 28)], f"""
Inputs OCTA #{y:016x},#{z:016x},#{ra:016x},#{rx:016x}
Handler SET $11,$255
 GET $12,rW
 GET $13,rX
 GET $14,rY
 GET $15,rZ
 GET $16,rB
 GET $17,rA
 GET $18,rJ
 SET $19,$3
 {handler}
 GET $255,rB
 RESUME
{vectors}""")


def inject(rop, raw, y, z, ra=0, events=0):
    rx = (rop << 56) | (events << 40) | raw
    return program("RESUME", ra, y, z, rx=rx, setup="""PUT rX,$6
 PUT rY,$1
 PUT rZ,$2
 PUT rD,$3
 PUT rM,$3
 PUT rE,$3
 GETA $7,After
 PUT rW,$7""")


def cases():
    for name, ins, y, z, ra in [
        ("TRIP", "TRIP 3,$1,$2", 73, 99, 0xffff),
        ("D", "DIV $3,$1,0", SIGN+7, 45, 0x8002),
        ("V-alias", "ADD $1,$1,$2", SIGN-1, 1, 0x4040),
        ("V-255", "MUL $255,$1,2", SIGN-1, 9, 0x4000),
        ("V-neg", "NEG $3,17,$2", 8, SIGN, 0x4000),
        ("V-store", "STW $3,$4,7", 0, 0, 0x4000),
        ("W", "FIX $3,ROUND_DOWN,$2", 0, bits(2**63), 0x2000),
        ("I", "FDIV $3,$1,$2", 0, 0, 0x1000),
        ("O-X", "FMUL $3,$1,$2", INF-1, TWO, 0x900),
        ("U-exact", "FMUL $3,$1,$2", NORMAL, HALF, 0x400),
        ("U-suppressed", "FMUL $3,$1,$2", NORMAL, HALF, 0x100),
        ("U-X", "FMUL $3,$1,$2", 1, HALF, 0x500),
        ("X-log-U", "FMUL $3,$1,$2", 1, HALF, 0x100),
        ("Z", "FDIV $3,$1,$2", ONE, 0, 0x200),
        ("X", "FDIV $3,$1,$2", ONE, bits(3), 0x30100),
        ("X-flot", "FLOT $3,ROUND_UP,$2", 5, SIGN-1, 0x100),
        ("O-store", "STSF $1,$4,5", INF-1, 0, 0x900),
    ]:
        yield name, program(ins, ra, y, z)
    yield "warning", program("TRIP 3,$1,$2", 0, 4, 5).replace(
        "LOC #0\n", "LOC #0\n TRAP 0,Halt,1\n")
    # UNSAVE restores rA, while MMIX-SIM's cur_round retains the mode
    # from PUT rA,0. Compare FIX(1.75) before and after reloading rA.
    yield "save-in-handler", program("DIV $3,$1,$2", 0x38000, 81, 0, handler="""SAVE $255,0
 PUT rB,0
 PUT rA,0
 PUT rW,0
 PUT rX,0
 PUT rY,0
 PUT rZ,0
 PUT rJ,0
 SET $1,7
 UNSAVE $255
 SETH $6,#3ffc
 FIX $1,$6
 GET $7,rA
 PUT rA,$7
 FIX $2,$6""")
    # Change the interrupted instruction's operands before reissuing it.
    yield "trip-again", program("DIV $3,$1,$2", 0x8000, 84, 0, handler="""SET $2,4
 ANDNH $13,#8000
 PUT rX,$13""")
    yield "trip-cont", program("DIV $3,$1,$2", 0x8000, 84, 0, handler="""PUT rZ,4
 INCH $13,#8100
 PUT rX,$13""")
    yield "trip-set", program("TRIP 3,$1,$2", 0x400, 84, 423, handler="""INCH $13,#8200
 INCMH $13,#fb00
 PUT rX,$13""")
    yield "again-branch", inject(0, 0x4a010001, 123, 0)
    yield "again-geta", inject(0, 0xf4030007, 0, 0)
    yield "again-grow", inject(0, 0x230f0180, 17, 0)
    yield "again-halt", inject(0, 0, 0, 0)
    yield "again-trip", inject(0, 0xff030102, 71, 3)
    yield "direct", inject(0x80, 0xf9000000, 17, 7)
    for name, raw, y, z in [
        ("addi", 0x21030101, 71, 400), ("neg", 0x34030002, 700, 1),
        ("cs-false", 0x60030102, 1, 9), ("mux", 0xd8030102, 7, 19),
        ("divu", 0x1e030102, 50, 7), ("wyde", 0xe4030003, 100, 19),
        ("fix", 0x0503ff02, 3, bits(3.75)), ("floti", 0x09030007, 2, SIGN-1),
        ("epsilon", 0x11030102, ONE, ONE+1), ("trap", 0x00000203, 456, 789),
        ("retrip", 0x1d030101, 9, 0),
    ]:
        yield "cont-"+name, inject(1, raw, y, z, 0x8000)
    # SET executes as ORI even for branch/store/floating encodings. Include
    # every priority winner and random old sticky flags and enable subsets.
    yield "set-exact-suppressed", inject(2, 0x80030000, 0, 19, 0x0101, 4)
    yield "set-inexact", inject(2, 0x80030000, 0, 19, 0x0100, 5)
    yield "set-global", inject(2, 0xa2ff0000, 0, 0xdeadbeef, 0xff00, 1)
    rng = random.Random(0x54524950)
    for k in range(8):
        yield f"priority-{k}", inject(2, 0x40030000, 0, k+7, (0xff >> k) << 8, 0xff)
    for i in range(48):
        op = rng.choice([0x14, 0x19, 0x40, 0x80, 0xa2, 0xf8, 0xff])
        yield f"set-{i}", inject(2, op << 24 | 0x030000, 42, rng.getrandbits(64),
                                 rng.randrange(1 << 18), rng.randrange(256))


def rejections():
    for rop in range(3):
        yield f"recursive-{rop}", inject(rop, 0xf9000000, 0, 0)
    for rop in (1, 2):
        yield f"marginal-{rop}", inject(rop, 0x20fe0000, 0, 0)
    for nibble in (4, 5, 8, 9, 10, 11, 15):
        yield f"forbidden-{nibble}", inject(1, nibble << 28 | 0x030000, 0, 0)
    yield "unknown-rop", inject(3, 0, 0, 0)
    yield "bad-round", inject(1, 0x05030000, 0x100, ONE)


def main():
    failed = total = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for reject, suite in [(False, cases()), (True, rejections())]:
            for name, code in suite:
                total += 1
                src = work / (name+".mms")
                src.write_text(code)
                try:
                    if reject:
                        # Stock mmix traces an illegal instruction and stops.
                        # The typed boundary instead reports the fault to the host.
                        obj = assemble(src, work)
                        ref = invoke([WARE/"mmix", "-s", obj.name], work)
                        actual = invoke([RUN, obj.name], work)
                        if b"illegal instruction!" not in ref.stdout:
                            raise AssertionError(ref.stdout[-300:])
                        if actual.returncode != 125 or b".illegalInstruction" not in actual.stderr:
                            raise AssertionError(actual.stderr)
                    else:
                        compare(src, check_stderr=True)
                except (Failure, AssertionError) as err:
                    failed += 1
                    print(f"FAIL {name}: {err}")
    print(f"{total-failed}/{total} passed")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
