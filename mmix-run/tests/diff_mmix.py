#!/usr/bin/env python3
"""Compare a single object (or source) with the pinned stock MMIXware."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
WARE = ROOT / "third_party/mmixware"
RUN = ROOT / ".lake/build/bin/mmix-run"
# show_stats(true) goes to stdout, immediately after the last program byte.
STATS = re.compile(
    rb"  (\d+) instructions?, (\d+) mems?, (\d+) oops?; \d+ good guess(?:es)?, \d+ bad\n"
    rb"  \(halted at location #([0-9a-f]{16})\)\n\Z"
)


class Failure(Exception):
    def __init__(self, kind, message):
        super().__init__(message)
        self.kind = kind


def limits():
    # Bound guest memory and file output, including nonterminating examples.
    resource.setrlimit(resource.RLIMIT_AS, (5 << 30, 5 << 30))
    resource.setrlimit(resource.RLIMIT_FSIZE, (16 << 20, 16 << 20))


def invoke(cmd, cwd, stdin=b"", seconds=6):
    try:
        p = subprocess.run(cmd, input=stdin, cwd=cwd, capture_output=True,
                           timeout=seconds, preexec_fn=limits, env={**os.environ, "LEAN_NUM_THREADS": "2"})
    except subprocess.TimeoutExpired as e:
        raise Failure("timeout", f"{cmd[0].name} exceeded {seconds}s") from e
    if p.returncode < 0:
        raise Failure("semantic_mismatch", f"{cmd[0].name} signal {-p.returncode}: {p.stderr[-300:]!r}")
    return p


def assemble(src, directory, buf_size=250):
    if src.suffix == ".mmo":
        return src
    obj = directory / src.with_suffix(".mmo").name
    # The supplied Makefile calls mmixal with -x and a 250-byte line buffer;
    # larger generated OCTA tables in The MMIX Supplement need -b 1000.
    p = invoke([WARE / "mmixal", "-x", "-b", str(buf_size), "-o", obj, src.resolve()], directory)
    if p.returncode or not obj.is_file():
        raise Failure("assembler_failure", (p.stderr + p.stdout).decode(errors="replace")[:200].strip())
    return obj


def compare(src, args=(), stdin=b"", fixtures=None, seconds=6, check_object=None, input_file=None,
            check_stderr=False, buf_size=250, dump_mem=(), check_stdout=None):
    """Use identical argv and independent copies of every file fixture."""
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        obj = assemble(Path(src), base, buf_size=buf_size)
        if check_object:
            check_object(obj.read_bytes())
        c, lean = base / "c", base / "lean"
        for work in (c, lean):
            work.mkdir()
            (work / obj.name).write_bytes(obj.read_bytes())
            for name, data in (fixtures or {}).items():
                (work / name).write_bytes(data)
        argv = [obj.name, *args]
        c_opts = ["-f"+input_file] if input_file else []
        run_opts = ["--stdin-file", input_file] if input_file else []
        for rng in dump_mem:
            run_opts.extend(["--dump-mem", rng])
        # Run both sides even for nonterminating demonstrations. A crash
        # on either side takes precedence over a timeout on the other.
        ref = actual = None
        expired = []
        try:
            ref = invoke([WARE / "mmix", "-s", *c_opts, *argv], c, stdin, seconds)
        except Failure as err:
            if err.kind != "timeout":
                raise
            expired.append(str(err))
        try:
            actual = invoke([RUN, "--stats", "--dump-json", *run_opts, *argv], lean, stdin, seconds)
        except Failure as err:
            if err.kind != "timeout":
                raise
            expired.append(str(err))
        if expired:
            if ref is None and actual is not None:
                raise Failure("semantic_mismatch", f"C timed out, runner exited {actual.returncode}")
            raise Failure("timeout", ", ".join(expired))
        match = STATS.search(ref.stdout)
        if not match:
            raise Failure("semantic_mismatch", f"missing C stats: {ref.stderr[-200:]!r}, {ref.stdout[-200:]!r}")
        if actual.returncode == 126 and re.search(rb"unsupported at \d+: MMIX.Sem.UnsupportedKind\.", actual.stderr):
            raise Failure("unsupported_feature", actual.stderr.decode(errors="replace").strip())
        try:
            state = json.loads(actual.stderr.splitlines()[-1])
        except (ValueError, IndexError) as e:
            raise Failure("semantic_mismatch", f"runner status {actual.returncode}: {actual.stderr[-300:]!r}") from e
        expected = dict(instructions=int(match[1]), mu=int(match[2]), upsilon=int(match[3]),
                        halt_pc=int(match[4], 16))
        diffs = [f"{k}: {v} vs {state.get(k)}" for k, v in expected.items() if state.get(k) != v]
        if check_stderr and actual.stderr.partition(match[0])[0] != ref.stderr:
            diffs.append(f"guest stderr differs from {ref.stderr[:120]!r}")
        if match[0] not in actual.stderr:
            diffs.append(f"--stats differs from {match[0]!r}")
        if ref.returncode != actual.returncode or state["exit_code"] % 256 != ref.returncode:
            diffs.append(f"exit: {ref.returncode} vs {actual.returncode} (octa {state['exit_code']})")
        stdout = ref.stdout[:match.start()]
        if stdout != actual.stdout:
            i = next((i for i, (x, y) in enumerate(zip(stdout, actual.stdout)) if x != y),
                     min(len(stdout), len(actual.stdout)))
            diffs.append(f"stdout[{i}:] {stdout[i:i+48]!r} vs {actual.stdout[i:i+48]!r}")
        for name in {p.name for d in (c, lean) for p in d.iterdir()}:
            if not (c / name).exists() or not (lean / name).exists() or (c / name).read_bytes() != (lean / name).read_bytes():
                diffs.append(f"file {name} differs")
        if diffs:
            raise Failure("semantic_mismatch", ", ".join(diffs))
        if check_stdout:
            check_stdout(stdout, state)
        return state


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdin", type=Path, help="use a file stream, like mmix -f")
    parser.add_argument("program", type=Path)
    parser.add_argument("args", nargs=argparse.REMAINDER)
    opts = parser.parse_args()
    try:
        input_name = "stdin.dat" if opts.stdin else None
        fixtures = {input_name: opts.stdin.read_bytes()} if opts.stdin else {}
        print(json.dumps(compare(opts.program, opts.args, fixtures=fixtures, input_file=input_name)))
    except Failure as err:
        raise SystemExit(f"{err.kind}: {err}")
