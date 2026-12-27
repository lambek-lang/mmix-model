#!/usr/bin/env python3
"""Exercise the actual FP encodings against stock mmix. Each row emits the
result octa and all of rA via Fwrite. diff_mmix checks those bytes and costs.
"""
from itertools import product
from pathlib import Path
import random
import re
import struct
import tempfile

from diff_mmix import Failure, compare


def bits(x):
    return int.from_bytes(struct.pack(">d", x), "big")


SIGN = 1 << 63
INF = 0x7ff0000000000000
QNAN = 0x7ff8123456789abc
SNAN = 0x7ff01234fedcba98
NORMAL = 1 << 52
ONE = bits(1)
HALF = bits(.5)
TWO = bits(2)
EDGE = [0, SIGN, 1, SIGN+1, NORMAL-1, NORMAL, ONE, SIGN+ONE, INF-1,
        INF, SIGN+INF, QNAN, SIGN+QNAN, SNAN, SIGN+SNAN, INF+1]
OPS = ("FCMP FUN FEQL FADD FIX FSUB FIXU FLOT FLOTI FLOTU FLOTUI SFLOT SFLOTI "
       "SFLOTU SFLOTUI FMUL FCMPE FUNE FEQLE FDIV FSQRT FREM FINT").split()
CODES = dict(enumerate(OPS, 1)) | {0x90: "LDSF", 0x91: "LDSFI", 0xb0: "STSF", 0xb1: "STSFI"}


def binary(rng):
    yield from product(EDGE, repeat=2)
    for y, z in [(5, 2), (7, 2), (3, 2), (1, 2), (6, 2), (1e300, 1e-300),
                 (1e-300, 1e300), (1, 3), (1, 2**-53), (1, 2**-54),
                 (1, (1.5 - 2**-52) * 2**-52)]:
        for sy, sz in product((0, SIGN), repeat=2):
            yield bits(y) + sy, bits(z) + sz
    for pair in [(INF-1, 1), (INF-1, TWO), (NORMAL, HALF), (NORMAL, ONE-1),
                 (NORMAL+1, TWO), (1, TWO), (3, 2), (5, 2), (7, 2), (1, HALF)]:
        yield pair
    for _ in range(64):
        yield rng.getrandbits(64), rng.getrandbits(64)


def epsilon(rng):
    # Include the 2^-54 cutoff, both sides of binade boundaries and the
    # distinct infinity thresholds for similarity and approximate equality.
    eps = [0, SIGN, 1, NORMAL-1, SIGN+ONE, SNAN, QNAN, INF, SIGN+INF,
           bits(2**-54)-1, bits(2**-54), bits(2**-53), bits(2**-52),
           bits(.25), HALF-1, HALF, ONE-1, ONE, TWO-1, TWO, bits(2**54)]
    pairs = [(0, SIGN), (0, ONE), (1, 2), (1, SIGN+1), (NORMAL-1, NORMAL),
             (ONE, ONE-1), (ONE, ONE+1), (ONE, TWO), (ONE, SIGN+ONE),
             (ONE, SIGN+1), (ONE, bits(-2**-54)), (ONE, bits(-2**-55)),
             (bits(-2**-55), ONE), (INF, INF), (INF, SIGN+INF), (INF, ONE),
             (0, INF), (QNAN, ONE), (0, SNAN)]
    for e, (y, z) in product(eps, pairs):
        yield y, z, e
    for _ in range(64):
        yield rng.getrandbits(64), rng.getrandbits(64), rng.choice(eps)


def unary(rng):
    values = EDGE + [HALF-1, HALF, HALF+1, bits(1.5), TWO, bits(2.5), bits(3.5),
                     bits(2**52)-1, bits(2**63)-1, bits(2**63), bits(2**63)+1,
                     bits(2**64), bits(2**64)+1, bits(2**118)]
    return values + [v + SIGN for v in values if v < SIGN] + [rng.getrandbits(64) for _ in range(40)]


def short_values(rng):
    # STSF uses a post-rounding U cutoff at short magnitude 0x100000.
    vals = [2**-150, 2**-149, 2**-129 - 2**-150, 2**-129, 2**-126,
            1 + 2**-24, 1 + 3*2**-24, (2 - 2**-23)*2**127, 2**128]
    return EDGE + [bits(x)+s+i for x, s, i in product(vals, (0, SIGN), (-1, 0, 1))] + [
        rng.getrandbits(64) for _ in range(48)]


def inputs(code):
    rng = random.Random(0x7541985)
    if code in (0x11, 0x12, 0x13):
        yield from epsilon(rng)
    elif code in (5, 7, 0x15, 0x17):
        for z in unary(rng):
            yield 0, z, 0
    elif 8 <= code <= 15:
        values = [0, 1, 2**24+1, 2**24+3, 2**53+1, 2**53+3, SIGN-1, SIGN,
                  SIGN+1, 2**64-1] + [rng.getrandbits(64) for _ in range(32)]
        for z in ([0] if code % 2 else values):
            yield 0, z, 0
    elif code in (0x90, 0x91):
        words = [0, 1, 0x7fffff, 0x800000, 0x3f800000, 0x7f7fffff, 0x7f800000,
                 0x7f800001, 0x7f923457, 0x7fcabcde] + [rng.getrandbits(31) for _ in range(32)]
        for w, s in product(words, (0, 1 << 31)):
            yield ((w+s) << 32) + 0xdeadbeef, 0, 0
    elif code in (0xb0, 0xb1):
        for z in short_values(rng):
            yield 0xdeadbeefcafebabe, z, 0
    else:
        for y, z in binary(rng):
            yield y, z, 0


def instruction(code, override):
    # Encode bytes directly so immediate opcodes and every Y are unambiguous.
    # X aliases Z. Memory instructions address the first tetra via offset 3.
    y, z = 4, 5
    if code >= 0x90:
        y, z = 1, 3 if code % 2 else 6
    elif override is not None:
        y = override
        if code in (9, 11, 13, 15):
            z = (255, 0, 1, 127, 128)[override]
    word = f" TETRA #{code:02x}05{y:02x}{z:02x}"
    if code in (0xb0, 0xb1):
        word += "\n LDOU $5,$1,0"  # check the adjacent tetra as well
    return word


def program(code, override, rows):
    data = "\n".join(" OCTA " + ",".join(f"#{n:016x}" for n in row) for row in rows)
    return f""" LOC #100
Main GETA $1,Inputs
 GETA $2,Output
 SET $3,{len(rows)}
 SET $6,3
Loop LDOU $4,$1,0
 LDOU $5,$1,8
 LDOU $7,$1,16
 PUT rE,$7
 LDOU $7,$1,24
 PUT rA,$7
{instruction(code, override)}
 GET $7,rA
 STOU $5,$2,0
 STOU $7,$2,8
 ADDU $1,$1,32
 ADDU $2,$2,16
 SUB $3,$3,1
 PBNZ $3,Loop
 GETA $255,Pair
 TRAP 0,Fwrite,StdOut
 TRAP 0,Halt,0
 LOC (@+7)&-8
Pair OCTA Output,{16*len(rows)}
Output LOC @+{16*len(rows)}
Inputs IS @
{data}
"""


def main():
    total = failures = cases = 0
    with tempfile.TemporaryDirectory() as tmp:
        for code, op in CODES.items():
            modes = range(5) if code in (5, 7, 0x15, 0x17) or 8 <= code <= 15 else [None]
            # Pre-set V to test preservation without masking any FP event.
            rows = [(y, z, eps, (ra << 16) | 0x40)
                    for y, z, eps in inputs(code) for ra in range(4)]
            # Previously sticky X must not make a new exact U visible.
            if op == "FMUL":
                rows.append((NORMAL, HALF, 0, 1))
            if op == "FIXU":
                rows.append((0, bits(2**64), 0, 0x20))
            if op in ("STSF", "STSFI"):
                rows.append((0, bits(2**-149), 0, 1))
            cases += len(rows) * len(modes)
            for mode in modes:
                for start in range(0, len(rows), 256):
                    batch = rows[start:start+256]
                    src = Path(tmp) / f"{op}-{mode}-{start}.mms"
                    src.write_text(program(code, mode, batch))
                    total += 1
                    try:
                        compare(src)
                    except Failure as err:
                        failures += 1
                        print(f"FAIL {src.name}: {err.kind} {err}")
                        offset = re.search(r"stdout\[(\d+):", str(err))
                        if offset:
                            idx = int(offset[1]) // 16
                            if idx < len(batch):
                                print("y z rE rA:", *(f"{v:016x}" for v in batch[idx]))
                        if err.kind == "assembler_failure":
                            raise SystemExit(1)
            print(f"{op:7} {len(rows)*len(modes):5} cases", flush=True)
    print(f"{total-failures}/{total} FP batches passed ({cases} cases)")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
