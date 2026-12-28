# mmix-model

A standalone, constructive Lean 4 formalization of Knuth's **MMIX** architecture, user-mode MMIXware execution environment, `.mmo` loader/emitter, and executable simulator (`mmix-run`).

## Architecture

The model is organized into two layers sharing a single monadic instruction semantics (`MMIX.Sem.StepProg`), connected by a kernel-checked refinement proof (`MMIXWare.arch_refines_ware`):

| Folder | Library / Executable | Contents |
|---|---|---|
| `mmix/` | `MMIX` | Layer 1 algebraic proof target: total 256-opcode codec (`InstrWord`, `Opcode ≃ OpClass`, `parseInstr`), deterministic Knuth `(υ, μ)` cost table, integer/bit-matrix and constructive IEEE 754-1985 (`mmix-arith.w`) arithmetic, shared `Req`/`StepProg` execution, algebraic register-stack handler (`ArchHandler`), typed `World`/`Boundary` LTS, constructive `Total`/`TotalTo`/`Wp` program logic, `WindowABI`, and build-time axiom/LCNF audit (`MMIX.Proofs.Audit`) |
| `mmix-ware/` | `MMIXWare` | Layer 2 concrete user-mode MMIXware machine: 256-entry circular register ring (`Ring`) with stack spilling, user-mode priority trips (`TRIP`, `rA`, `RESUME 0` `AGAIN`/`CONT`/`SET`), `SAVE`/`UNSAVE` context round-trip proof, full 13-record `.mmo` parser/resolver/emitter/loader (`LoadStart`), all 11 `mmix-io.w` syscalls, and refinement (`arch_refines_ware`, `totalTo_refines`) |
| `mmix-demo/` | `MMIXDemo` | Verified demo compiler (`MMIXDemo.compile_correct`) emitting `.mmo` binaries with end-to-end exact `(υ, μ)` cost, register-stack spill (>256 octas), and stdout trace proofs |
| `mmix-run/` | `MMIXRun` / `mmix-run` | Native executable simulator over `MMIXWare` (`--stats`, `--dump-json`, `--dump-mem`, `--stdin-file`, `--max-steps`), plus differential fuzz, cost-model, and multi-corpus test harnesses against Knuth's C `mmix` |
| `corpus/` | Test Library | Pinned catalog ([`manifest.json`](corpus/manifest.json)) and report ([`corpus/README.md`](corpus/README.md)) organizing *The MMIX Supplement* (TAOCP Vol 1–3), `GIMMIX`, `checksmix`, *Das MMIX Buch*, `MMIXmasters`, and Knuth's 2025 Vol 4 programs under gitignored `third_party/corpus/` |
| `docs/` | Documentation | [Trust & verification claims](docs/CLAIM.md) and [architecture & coverage boundaries](docs/COVERAGE.md) |
| `scripts/` | Tooling | Negative test suite ([`test_audit_negative.py`](scripts/test_audit_negative.py)) verifying all 20 fail-closed audit rejections, and reproducible corpus organizer ([`fetch_corpus.py`](scripts/fetch_corpus.py)) |

## Building

Requires Lean (`v4.38.0-rc2`, pinned in [`lean-toolchain`](lean-toolchain)) installed via [elan](https://github.com/leanprover/elan) and a C compiler for `mmix-run/stdio.c`:

```bash
lake --wfail build
```

This builds `MMIX`, `MMIXWare`, `MMIXDemo`, and `mmix-run`, and executes each library's `Proofs.Proved` audit driver at build time (checking import completeness, layer isolation, absence of user axioms/`sorry`/`native_decide`/`unsafe`/`partial`/Mathlib, constructive executables restricted to `{propext, Quot.sound}`, and transitive `Quot`-free LCNF `.base` compilation).

## Running `mmix-run`

```bash
.lake/build/bin/mmix-run [--stats] [--dump-json] [--dump-mem LO..HI] [--stdin-file PATH] [--max-steps N] program.mmo [args...]
```

## Testing

Run the negative audit harness:

```bash
python3 scripts/test_audit_negative.py
```

Fetch and organize the full external MMIX test library into gitignored `third_party/corpus/`:

```bash
python3 scripts/fetch_corpus.py
```

Run the unified execution and cost-model verification suite (or select individual suites with `--suite cost|supplement|gimmix|checksmix|mmixbuch|mmixmasters|mmixware-2025|corpus|unit|all`):

```bash
python3 mmix-run/tests/test_library.py --list
python3 mmix-run/tests/test_library.py --suite all
```

The standalone differential suites in `mmix-run/tests/` (`fuzz_isa.py`, `fuzz_fp.py`, `fuzz_trips.py`, `demo_oracle.py`, `corpus_suite.py`, `cost_suite.py`, `supplement_suite.py`, `external_suites.py`) compare `mmix-run` against a locally built Knuth MMIXware oracle (`mmix` and `mmixal`). See [corpus/README.md](corpus/README.md) for the full test library catalog and cost-model results, and [docs/CLAIM.md](docs/CLAIM.md) for pinned versions, theorem inventory, and trust boundaries.

## Contributing

Contributions are welcome under `Apache-2.0 WITH LLVM-exception` with [DCO](DCO) sign-off (`git commit -s`). See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines and technical requirements.

## License

Licensed under the Apache License, Version 2.0 with LLVM Exceptions (`Apache-2.0 WITH LLVM-exception`). See [LICENSE](LICENSE), [COPYRIGHT](COPYRIGHT), [CONTRIBUTORS](CONTRIBUTORS), and [NOTICE](NOTICE).
