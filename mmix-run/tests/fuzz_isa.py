#!/usr/bin/env python3
"""Directed MMIXAL probes and reproducible random octa tests.

Each probe exports its result registers as big-endian bytes through Fwrite.
The stock oracle can thus distinguish wrong answers with identical costs.
"""
from pathlib import Path
import random
import tempfile

from diff_mmix import Failure, compare


def probe(body, regs, extra=""):
    regs = list(regs)
    assert 0 < len(regs) <= 32
    stores = "".join(f" STOU ${reg},$255,{8*i}\n" for i, reg in enumerate(regs))
    return f""" LOC #100
Output LOC @+{8*len(regs)}
Pair OCTA Output,{8*len(regs)}
Main {body.strip()}
 GETA $255,Output
{stores} GETA $255,Pair
 TRAP 0,Fwrite,StdOut
 TRAP 0,Halt,0
{extra}
"""


def cases():
    yield "shrink-high-tetra", probe("""SETMH $3,1
 PUT rL,$3
 GET $0,rL""", [0, 3])
    yield "get-rl", probe("GET $5,rL", [5])
    yield "false-cs", probe("CSN $9,$0,9\n GET $0,rL", [9, 0])
    yield "global-threshold", probe("""PUT rG,200
 SET $210,123
 PUT rG,220
 GET $0,rG
 PUT rG,200
 GET $1,rG
 OR $2,$210,0""", [0, 1, 2, 210])
    yield "division", probe("""NEG $0,13
 DIV $2,$0,5
 GET $3,rR
 DIV $4,$0,0
 GET $5,rR
 GET $6,rA
 SETH $0,#8000
 NEG $1,1
 DIV $7,$0,$1
 GET $8,rR
 GET $9,rA
 PUT rD,7
 DIVU $10,$0,7
 GET $11,rR
 PUT rD,3
 DIVU $12,$1,9
 GET $13,rR""", range(2, 14))
    for n in (0, 1, 63, 64, 65, 255):
        yield f"shift-{n}", probe(f"""SETH $0,#8123
 ORL $0,#abcd
 SL $2,$0,{n}
 SLU $3,$0,{n}
 SR $4,$0,{n}
 SRU $5,$0,{n}
 GET $6,rA""", range(2, 7))
    yield "unaligned-cswap", probe("""GETA $0,Cell
 SET $1,#1234
 STW $1,$0,3
 LDW $2,$0,3
 LDT $3,$0,1
 STT $1,$0,7
 LDO $4,$0,3
 STO $1,$0,5
 LDO $5,$0,7
 SET $6,9
 CSWAP $6,$0,3
 GET $7,rP
 SET $8,17
 CSWAP $8,$0,5
 LDO $9,$0,0
 GET $10,rP""", range(2, 11), "Cell OCTA #feedfacecafebabe")
    yield "pop-zero", probe("""SET $4,4
 PUSHJ $2,Sub
 GET $0,rL""", range(5), "Sub SET $0,99\n POP 0,0")
    yield "pop-excess", probe("""PUSHJ $7,Sub
 SET $1,999
 GET $0,rL""", [0, 1, 7, 8, 9], "Sub SET $0,88\n SET $1,99\n POP 5,1")
    yield "pushgo", probe("""GETA $2,Sub
 SET $4,45
 PUSHGO $3,$2,0
 GET $0,rL""", [0, 3, 4], "Sub ADD $1,$0,5\n POP 2,0")
    yield "push-global", probe("""PUSHJ $255,Sub
 GET $0,rL""", [0, 2, 3], "Sub SET $0,12\n SET $1,34\n POP 2,0")
    yield "clamp", probe("""PUT rG,32
 PUSHJ $30,Sub
 GET $0,rL""", [0, 29, 30, 31, 32], """Sub SET $0,121
 SET $1,122
 SET $2,123
 POP 3,0""")
    # 40 calls with 17 octas each. Read the oldest spilled prefix
    # directly, and fold every restored frame into the return value.
    yield "deep-spill", probe("""SET $0,40
 SET $17,40
 PUSHJ $16,Sub
 GET $2,rO
 GET $3,rS""", [0, 2, 3, 16, 250, 251], """Sub GET $1,rJ
 SET $15,$0
 SUB $17,$0,1
 BZ $17,Bottom
 PUSHJ $16,Sub
 ADD $0,$16,$15
 PUT rJ,$1
 POP 1,0
Bottom PUT rG,250
 GET $250,rS
 SETH $2,#6000
 LDOU $251,$2,0
 POP 1,0""")
    yield "clobbered-callee", probe("""SET $199,12
 PUSHJ $200,Sub
 GET $0,rL""", [0, 199, 200, 201, 254], """Sub SET $0,33
 SET $239,44
 POP 240,0""")
    yield "save-unsave", probe("""PUT rG,250
 SET $251,88
 SET $4,123
 PUT rD,$4
 PUT rA,64
 PUSHJ $5,Sub
 GET $0,rD
 GET $1,rA
 GET $2,rS
 GET $3,rG""", [0, 1, 2, 3, 4, 5, 251], """Sub SET $2,99
 SAVE $254,0
 SET $251,0
 PUT rD,0
 PUT rA,0
 PUT rG,240
 UNSAVE 0,$254
 ADD $0,$2,1
 POP 1,0""")
    yield "trap-specials", probe("""SET $7,44
 GETA $255,Text
 TRAP 0,Fputs,StdOut
 GET $2,rWW
 GET $3,rXX
 GET $4,rYY
 GET $5,rZZ
 GET $6,rBB
 GET $8,rU
 GET $9,rI
 GET $10,rC""", range(2, 11), 'Text BYTE "probe",0')
    yield "io-status", probe("""GETA $255,Open
 TRAP 0,Fopen,3
 SET $0,$255
 GETA $255,Text
 TRAP 0,Fputs,3
 SET $1,$255
 GETA $255,Read
 TRAP 0,Fread,3
 SET $2,$255
 NEG $255,3
 TRAP 0,Fseek,3
 SET $3,$255
 TRAP 0,Ftell,3
 SET $4,$255
 GETA $255,Read
 TRAP 0,Fread,3
 SET $5,$255
 GETA $255,Read
 TRAP 0,Fgets,3
 SET $6,$255
 GETA $255,Read
 TRAP 0,Fwrite,3
 SET $7,$255
 GETA $8,Buffer
 LDOU $8,$8,0
 GETA $255,Bad
 TRAP 0,Fopen,3
 SET $9,$255
 TRAP 0,Fclose,3
 SET $10,$255
 GETA $255,Read
 TRAP 0,Fread,3
 SET $11,$255""", range(12), """Open OCTA Path,BinaryReadWrite
Bad OCTA Path,5
Buffer OCTA #ffffffffffffffff
Read OCTA Buffer+1,6
Path BYTE "io.dat",0,0
Text BYTE "abcde",0""")
    yield "loader-data", probe("""GETA $0,Ref
 LDOU $1,$0,0
 LDOU $2,$1,0
 GETA $3,Combine
 LDTU $4,$3,0""", [1, 2, 4], """Ref OCTA Future
 BSPEC 2
 TETRA #98000001
 ESPEC
Future OCTA #980012348123abcd
Combine TETRA #11223344
 LOC Combine
 TETRA #12345678""")
    yield "bootstrap", probe("""LDOU $2,$1,0
 LDOU $3,$1,8
 LDOU $4,$2,0
 LDOU $5,$2,8
 SETH $6,#4000
 LDOU $6,$6,0
 GET $7,rO
 GET $8,rS
 GET $9,rA
 GET $10,rN""", range(11))
    yield "startup-hook", """ LOC #f0
 GO $4,$255,0
 LOC #100
Main SET $255,$4
 TRAP 0,Halt,0
"""
    for bits, inst in [(16, "BZ $2,"), (24, "JMP ")]:
        yield f"fixrx-{bits}", f""" LOC #200
Main {inst}Target
 SET $255,1
 TRAP 0,Halt,0
 LOC #100
Target SET $255,73
 TRAP 0,Halt,0
"""
    rng = random.Random(0x4D4D4958)
    ops = "MOR MXOR SADD MUX BDIF WDIF TDIF ODIF MULU DIVU XOR ANDN".split()
    for i in range(24):
        words = ",".join(f"#{rng.getrandbits(64):016x}" for _ in range(3))
        body = """GETA $2,Inputs
 LDOU $0,$2,0
 LDOU $1,$2,8
 LDOU $2,$2,16
 PUT rM,$2
 PUT rD,$2"""
        for j, op in enumerate(ops, 3):
            body += f"\n {op} ${j},$0,$1"
        yield f"octas-{i}", probe(body+"\n GET $15,rH\n GET $16,rR", range(3, 17), "Inputs OCTA "+words)


def main():
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        for count, (name, code) in enumerate(cases(), 1):
            src = Path(tmp) / (name+".mms")
            src.write_text(code)
            def check(data):
                if name.startswith("fixrx-"):
                    bits = int(name.split("-")[1])
                    assert bytes([0x98, 5, 0, bits, 1]) in data, "missing backward fixrx"
            try:
                state = compare(src, check_object=check)
                if name == "deep-spill":
                    regs = state["registers"]
                    assert regs["250"] > 0x6000000000000000 and regs["251"] == 40
                    assert regs["16"] == 820 and state["rO"] == state["rS"] == 0x6000000000000000
                print(f"PASS {name}")
            except (Failure, AssertionError, KeyError) as err:
                failures += 1
                print(f"FAIL {name}: {err}")
    print(f"{count-failures}/{count} passed")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
