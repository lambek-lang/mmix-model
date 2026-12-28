#!/usr/bin/env python3
"""Fetch, verify, build helpers for, and organize external MMIX test corpora.

All third-party downloads live under gitignored `third_party/` so the repository
itself remains cleanly Apache-2.0 WITH LLVM-exception while giving deterministic,
SHA-256 and commit-pinned access to the entire MMIX test library and reference
oracle (`mmix` / `mmixal`).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST_PATH = ROOT / "corpus/manifest.json"
CORPUS_ROOT = ROOT / "third_party/corpus"
DOWNLOAD_CACHE = CORPUS_ROOT / "_downloads"

ALL_CORPORA = [
    "mmixware",
    "mmixsamples",
    "mmixware-2025",
    "supplement",
    "gimmix",
    "checksmix",
    "mmixbuch",
    "mmixmasters",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def download(url: str, dest: Path, expected_sha256: str | None = None) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file():
        if expected_sha256 is None or sha256_file(dest) == expected_sha256:
            return dest
        dest.unlink()
    tmp = dest.with_suffix(dest.suffix + ".part")
    req = urllib.request.Request(url, headers={"User-Agent": "mmix-model-corpus-fetcher/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp, tmp.open("wb") as out:
        shutil.copyfileobj(resp, out)
    if expected_sha256 is not None:
        got = sha256_file(tmp)
        if got != expected_sha256:
            tmp.unlink()
            raise RuntimeError(f"SHA-256 mismatch for {url}: got {got}, expected {expected_sha256}")
    tmp.replace(dest)
    return dest


def ensure_git_repo(url: str, commit: str, dest: Path) -> None:
    if dest.is_dir() and (dest / ".git").exists():
        head = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
        if head == commit:
            return
        subprocess.run(["git", "-C", str(dest), "fetch", "--depth=1", "origin", commit], check=True)
        subprocess.run(["git", "-C", str(dest), "checkout", "--quiet", commit], check=True)
        return
    if dest.exists():
        shutil.rmtree(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "init", "--quiet", str(dest)], check=True)
    subprocess.run(["git", "-C", str(dest), "remote", "add", "origin", url], check=True)
    subprocess.run(["git", "-C", str(dest), "fetch", "--depth=1", "origin", commit], check=True)
    subprocess.run(["git", "-C", str(dest), "checkout", "--quiet", commit], check=True)


def setup_mmixware(spec: dict, build_tools: dict) -> dict:
    """Bootstrap pinned Knuth MMIXware (mmix, mmixal, 49 .mms) on fresh clones.

    Leaves an existing compiled oracle untouched so its ABSTIME / rN timestamp is preserved.
    """
    dest = ROOT / spec["location"]
    mmix_bin = dest / "mmix"
    mmixal_bin = dest / "mmixal"
    mms_count = sum(1 for _ in dest.glob("*.mms")) if dest.is_dir() else 0
    if mmix_bin.is_file() and mmixal_bin.is_file() and mms_count >= 49:
        return {"status": "existing", "mms_files": mms_count}

    # Ensure ctangle (ascherer/cweb) is available.
    cweb_spec = build_tools["cweb"]
    cweb_dir = ROOT / cweb_spec["location"]
    ctangle = cweb_dir / "ctangle"
    if not ctangle.is_file():
        ensure_git_repo(cweb_spec["git"], cweb_spec["commit"], cweb_dir)
        subprocess.run(["make", "CC=gcc", "ctangle"], cwd=cweb_dir, check=True)

    tgz = ROOT / "third_party/mmix-20160804.tgz"
    download(spec["url"], tgz, spec["sha256"])
    dest.mkdir(parents=True, exist_ok=True)
    with tarfile.open(tgz, "r:gz") as tf:
        tf.extractall(dest, filter="data")

    env = {**os.environ, "PATH": f"{cweb_dir}:{os.environ.get('PATH', '')}"}
    subprocess.run(
        ["make", "CC=gcc", "CFLAGS=-O2 -std=gnu89", "basic"],
        cwd=dest,
        env=env,
        check=True,
    )
    return {"status": "built", "mms_files": sum(1 for _ in dest.glob("*.mms"))}


def setup_mmixware_2025(spec: dict) -> dict:
    dest = ROOT / spec["location"]
    dest.mkdir(parents=True, exist_ok=True)
    archive = download(spec["url"], DOWNLOAD_CACHE / "stanford-mmix.tar.gz", spec["sha256"])
    wanted = set(spec["extract_files"])
    extracted = []
    with tarfile.open(archive, "r:gz") as tf:
        for member in tf.getmembers():
            name = Path(member.name).name
            if name in wanted and member.isfile():
                data = tf.extractfile(member).read()
                (dest / name).write_bytes(data)
                extracted.append(name)
    missing = sorted(wanted - set(extracted))
    if missing:
        raise RuntimeError(f"Missing expected files in stanford mmix.tar.gz: {missing}")
    return {"files": len(extracted)}


def build_supplement_tools(spec: dict) -> Path:
    tools_dir = CORPUS_ROOT / "tools"
    tools_dir.mkdir(parents=True, exist_ok=True)
    for name, info in spec["tools"].items():
        download(info["url"], tools_dir / name, info["sha256"])

    testgen_bin = tools_dir / "testgen"
    if not testgen_bin.is_file():
        if shutil.which("flex"):
            gen_c = tools_dir / "testgen_flex.c"
            subprocess.run(["flex", "-o", str(gen_c), str(tools_dir / "testgen.l")], check=True)
            subprocess.run(
                ["gcc", "-O2", str(gen_c), str(tools_dir / "symtab.c"), "-I", str(tools_dir), "-o", str(testgen_bin)],
                check=True,
            )
        else:
            # Fall back to upstream pre-generated testgen.c when flex is absent.
            subprocess.run(
                [
                    "gcc",
                    "-O2",
                    "-Wno-implicit-function-declaration",
                    str(tools_dir / "testgen.c"),
                    str(tools_dir / "symtab.c"),
                    "-I",
                    str(tools_dir),
                    "-o",
                    str(testgen_bin),
                ],
                check=True,
            )
    for tool in ("rsixfour", "toocta", "tolocta"):
        bin_path = tools_dir / tool
        if not bin_path.is_file():
            subprocess.run(["gcc", "-O2", str(tools_dir / f"{tool}.c"), "-o", str(bin_path)], check=True)
    return tools_dir


def generate_supplement_tables(tools_dir: Path, lib_dir: Path) -> None:
    """Reproduce lib/Makefile data tables deterministically without requiring `make`."""
    rsixfour = str(tools_dir / "rsixfour")
    toocta = str(tools_dir / "toocta")
    tolocta = str(tools_dir / "tolocta")

    specs = [
        ("r1000", 1000, 32),
        ("r2000", 2000, 32),
        ("r10000", 10000, 32),
        ("s64", 64, 16),
        ("s1000", 1000, 16),
        ("s10000", 10000, 16),
    ]
    for prefix, count, bits in specs:
        targets = [lib_dir / f"{prefix}{suf}.mms" for suf in ("", "l", "s", "sl")]
        if all(t.is_file() for t in targets):
            continue
        raw = subprocess.check_output([rsixfour, str(count), "-b", str(bits)], text=True)
        sorted_nums = "\n".join(str(x) for x in sorted(int(line) for line in raw.splitlines() if line.strip())) + "\n"
        (lib_dir / f"{prefix}.mms").write_text(subprocess.check_output([toocta], input=raw, text=True))
        (lib_dir / f"{prefix}l.mms").write_text(subprocess.check_output([tolocta], input=raw, text=True))
        (lib_dir / f"{prefix}s.mms").write_text(subprocess.check_output([toocta], input=sorted_nums, text=True))
        (lib_dir / f"{prefix}sl.mms").write_text(subprocess.check_output([tolocta], input=sorted_nums, text=True))


def setup_supplement(spec: dict, force_expand: bool = False) -> dict:
    base = ROOT / spec["location"]
    src_dir = base / "src"
    lib_dir = base / "lib"
    gen_dir = base / "generated"
    index_path = base / "expansion_index.json"

    supp_zip = download(spec["archive"]["url"], DOWNLOAD_CACHE / "supplement.zip", spec["archive"]["sha256"])
    lib_zip = download(spec["lib_archive"]["url"], DOWNLOAD_CACHE / "testgen-lib.zip", spec["lib_archive"]["sha256"])
    tools_dir = build_supplement_tools(spec)

    if not src_dir.is_dir() or force_expand:
        if src_dir.is_dir():
            shutil.rmtree(src_dir)
        src_dir.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(supp_zip) as zf:
            zf.extractall(src_dir)

    for aux in spec.get("aux_files", []):
        download(aux["url"], src_dir / aux["path"], aux["sha256"])

    if not (lib_dir / "runtime.mms").is_file() or force_expand:
        lib_dir.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(lib_zip) as zf:
            for member in zf.infolist():
                if member.is_dir():
                    continue
                name = Path(member.filename).name
                (lib_dir / name).write_bytes(zf.read(member))

    generate_supplement_tables(tools_dir, lib_dir)

    if index_path.is_file() and gen_dir.is_dir() and not force_expand:
        data = json.loads(index_path.read_text())
        return {
            "tst_total": data["summary"]["tst_total"],
            "tst_ok": data["summary"]["tst_ok"],
            "tst_partial_or_missing": data["summary"]["tst_partial_or_missing"],
            "generated_cases": data["summary"]["generated_cases"],
        }

    if gen_dir.is_dir():
        shutil.rmtree(gen_dir)
    gen_dir.mkdir(parents=True, exist_ok=True)

    testgen = tools_dir / "testgen"
    records = []
    ok_tst = 0
    partial_tst = 0
    total_cases = 0

    for tst in sorted(src_dir.rglob("*.tst")):
        rel = str(tst.relative_to(src_dir))
        sec = str(tst.relative_to(src_dir).parent)
        outdir = gen_dir / sec
        outdir.mkdir(parents=True, exist_ok=True)
        before = set(outdir.glob(f"*-{tst.name}.mms"))
        p = subprocess.run(
            [str(testgen), f"-I{tst.parent}/", f"-I{lib_dir}/", str(tst)],
            cwd=outdir,
            capture_output=True,
            text=True,
        )
        produced = sorted(set(outdir.glob(f"*-{tst.name}.mms")) - before)
        if p.returncode == 0:
            ok_tst += 1
            cases = [str(f.relative_to(gen_dir)) for f in produced]
            total_cases += len(cases)
            records.append({"tst": rel, "status": "ok", "cases": cases, "error": ""})
        else:
            # testgen opens the failing test file before failing on a missing [[INCLUDE]].
            # Keep only tests written strictly before the failing one (highest-numbered file).
            partial_tst += 1
            err = " ".join((p.stderr + p.stdout).strip().split())

            def test_num(path: Path) -> int:
                m = re.match(r"^(\d+)-", path.name)
                return int(m.group(1)) if m else -1

            produced_sorted = sorted(produced, key=test_num)
            if produced_sorted:
                produced_sorted[-1].unlink()
                produced_sorted = produced_sorted[:-1]
            cases = [str(f.relative_to(gen_dir)) for f in produced_sorted]
            total_cases += len(cases)
            records.append({
                "tst": rel,
                "status": "partial" if cases else "missing_fixture",
                "cases": cases,
                "error": err,
            })

    summary = {
        "tst_total": len(records),
        "tst_ok": ok_tst,
        "tst_partial_or_missing": partial_tst,
        "generated_cases": total_cases,
    }
    index_path.write_text(json.dumps({"summary": summary, "records": records}, indent=2) + "\n")
    return summary


def setup_pinned_mms_collection(spec: dict) -> dict:
    """Fetch and SHA-256 verify every file listed in manifest['files']."""
    dest = ROOT / spec["location"]
    dest.mkdir(parents=True, exist_ok=True)
    files: dict[str, str] = spec["files"]
    for rel, digest in sorted(files.items()):
        download(spec["base_url"] + rel, dest / rel, digest)
    return {"files_verified": len(files)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--only",
        nargs="+",
        choices=ALL_CORPORA,
        help="fetch/organize only the named corpora",
    )
    parser.add_argument("--force-expand", action="store_true", help="re-run supplement testgen expansion")
    opts = parser.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text())
    corpora = manifest["corpora"]
    build_tools = manifest.get("build_tools", {})
    selected = opts.only or ALL_CORPORA

    CORPUS_ROOT.mkdir(parents=True, exist_ok=True)
    DOWNLOAD_CACHE.mkdir(parents=True, exist_ok=True)

    for name in selected:
        spec = corpora[name]
        print(f"[{name}] {spec['title']}...", flush=True)
        if name == "mmixware":
            info = setup_mmixware(spec, build_tools)
        elif name == "mmixware-2025":
            info = setup_mmixware_2025(spec)
        elif name == "supplement":
            info = setup_supplement(spec, force_expand=opts.force_expand)
        elif name in ("mmixsamples", "gimmix", "checksmix"):
            dest = ROOT / spec["location"]
            ensure_git_repo(spec["git"], spec["commit"], dest)
            info = {"commit": spec["commit"][:12], "mms_files": sum(1 for _ in dest.rglob("*.mms"))}
        elif name in ("mmixbuch", "mmixmasters"):
            info = setup_pinned_mms_collection(spec)
        else:
            raise ValueError(name)
        print(f"  -> OK: {info}", flush=True)


if __name__ == "__main__":
    main()
