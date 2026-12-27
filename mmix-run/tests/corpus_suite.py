#!/usr/bin/env python3
"""Every source receives one classification. Only demonstrated exclusions are allowed."""
from collections import Counter
import struct
import tempfile
from pathlib import Path

from diff_mmix import ROOT, WARE, Failure, assemble, compare, invoke

SAMPLES = ROOT / "third_party/mmixsamples"
KINDS = ("pass", "semantic_mismatch", "unsupported_feature", "missing_fixture",
         "interactive", "timeout", "assembler_failure")


def run(src):
    kw = {}
    # The harmonic series takes 3.5 million instructions. Five other
    # programs deliberately loop forever under the stock simulator.
    if src.name == "harm.mms":
        kw["seconds"] = 60
    if src.name in ("saddle1.mms", "saddle2.mms", "strcpy.mms", "valid.mms", "traffic.mms"):
        kw["seconds"] = 2
    if src.name == "inout.mms":
        kw["stdin"] = b"a2b5e3426fg0zyw3210pq89r.\n"
    if src.name == "program_m_maximum.mms":
        data = SAMPLES / "data.dat"
        if not data.is_file():
            raise Failure("missing_fixture", str(data))
        kw["stdin"] = data.read_bytes()
    if src.name in ("iotest.mms", "iotest1.mms"):
        kw["stdin"] = b"abc\n\x00A\x00B\x00\n"
    if src.name == "echo.mms":
        kw["args"] = ["short", "12345678", "two words"]
    if src.name == "copy.mms":
        kw.update(args=["input.txt"], fixtures={"input.txt": b"one\ntwo\n"*137})
    if src.name in ("sort.mms", "sortx.mms"):
        data = b"".join(struct.pack(">q", 97*i % 101 - 50) for i in range(100))
        # stdin_chr consumes fixed 255-byte buffers unless a newline intervenes.
        kw.update(stdin=data, fixtures={"sort.dat": data})
    if src.name == "silly.mms":
        kw["check_stderr"] = True
    if src.name == "sim.mms":
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            obj = assemble(WARE / "hello.mms", work)
            invoke([WARE / "mmix", "-Dhello.mmb", obj.name], work)
            kw.update(args=["hello.mmb"], fixtures={"hello.mmb": (work / "hello.mmb").read_bytes()})
    if src.name == "cp.mms":
        kw.update(input_file="input.txt", fixtures={"input.txt": b"binary\0input\nlast"})
    if src.name == "traffic.mms":
        kw["fixtures"] = {"sensor": b"\0\1\0"*20}
    compare(src, **kw)


def main():
    total = Counter()
    rows = []
    for directory in (WARE, SAMPLES):
        counts = Counter()
        for src in sorted(directory.glob("*.mms")):
            try:
                run(src)
                kind, note = "pass", ""
            except Failure as err:
                kind, note = err.kind, " ".join(str(err).split())
            counts[kind] += 1
            print(f"{directory.name}/{src.name:46} {kind:20} {note}", flush=True)
        expected = 49 if directory == WARE else 18
        if counts.total() < expected:
            raise SystemExit(f"Only {counts.total()} of {expected} sources in {directory}")
        rows.append((directory.name, counts))
        total.update(counts)
    print(f"{'classification':22} {'mmixware':>10} {'mmixsamples':>12} {'total':>6}")
    for kind in KINDS:
        print(f"{kind:22} {rows[0][1][kind]:10} {rows[1][1][kind]:12} {total[kind]:6}")
    print(f"{'total':22} {rows[0][1].total():10} {rows[1][1].total():12} {total.total():6}")
    if total["semantic_mismatch"] or total["unsupported_feature"] or not total["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
