# mmix-model

A standalone, constructive Lean 4 formalization of Knuth's **MMIX** architecture, user-mode MMIXware execution environment, `.mmo` loader/emitter, and executable simulator (`mmix-run`).

## Architecture

The model is organized into two layers sharing a single monadic instruction semantics (`MMIX.Sem.StepProg`), connected by a kernel-checked refinement proof (`MMIXWare.arch_refines_ware`):

| Folder | Library / Executable | Contents |
|---|---|---|
| `mmix/` | `MMIX` | Layer 1 algebraic proof target: total 256-opcode codec (`InstrWord`, `Opcode ≃ OpClass`, `parseInstr`), deterministic Knuth `(υ, μ)` cost table, integer/bit-matrix and constructive IEEE 754-1985 (`mmix-arith.w`) arithmetic, shared `Req`/`StepProg` execution, algebraic register-stack handler (`ArchHandler`), typed `World`/`Boundary` LTS, constructive `Total`/`TotalTo`/`Wp` program logic, `WindowABI`, and build-time axiom/LCNF audit (`MMIX.Proofs.Audit`) |
| `mmix-ware/` | `MMIXWare` | Layer 2 concrete user-mode MMIXware machine: 256-entry circular register ring (`Ring`) with stack spilling, user-mode priority trips (`TRIP`, `rA`, `RESUME 0` `AGAIN`/`CONT`/`SET`), `SAVE`/`UNSAVE` context round-trip proof, full 13-record `.mmo` parser/resolver/emitter/loader (`LoadStart`), all 11 `mmix-io.w` syscalls, and refinement (`arch_refines_ware`, `totalTo_refines`) |
| `mmix-demo/` | `MMIXDemo` | Verified demo compiler (`MMIXDemo.compile_correct`) emitting `.mmo` binaries with end-to-end exact `(υ, μ)` cost, register-stack spill (>256 octas), and stdout trace proofs |
| `mmix-run/` | `MMIXRun` / `mmix-run` | Native executable simulator over `MMIXWare` (`--stats`, `--dump-json`, `--stdin-file`, `--max-steps`), plus differential fuzz and corpus test harnesses against Knuth's C `mmix` |
| `docs/` | Documentation | [Trust & verification claims](docs/CLAIM.md) and [architecture & coverage boundaries](docs/COVERAGE.md) |
| `scripts/` | Tooling | Negative test suite ([`test_audit_negative.py`](scripts/test_audit_negative.py)) verifying all 20 fail-closed audit rejections |

## Building

Requires Lean (`v4.38.0-rc2`, pinned in [`lean-toolchain`](lean-toolchain)) installed via [elan](https://github.com/leanprover/elan) and a C compiler for `mmix-run/stdio.c`:

```bash
lake --wfail build
```

This builds `MMIX`, `MMIXWare`, `MMIXDemo`, and `mmix-run`, and executes each library's `Proofs.Proved` audit driver at build time (checking import completeness, layer isolation, absence of user axioms/`sorry`/`native_decide`/`unsafe`/`partial`/Mathlib, constructive executables restricted to `{propext, Quot.sound}`, and transitive `Quot`-free LCNF `.base` compilation).

## Running `mmix-run`

```bash
.lake/build/bin/mmix-run [--stats] [--dump-json] [--stdin-file PATH] [--max-steps N] program.mmo [args...]
```

## Testing

Run the negative audit harness:

```bash
python3 scripts/test_audit_negative.py
```

The differential suites in `mmix-run/tests/` (`fuzz_isa.py`, `fuzz_fp.py`, `fuzz_trips.py`, `demo_oracle.py`, `corpus_suite.py`) compare `mmix-run` against a locally built Knuth MMIXware oracle (`mmix` and `mmixal`). See [docs/CLAIM.md](docs/CLAIM.md) for exact pinned versions, theorem inventory, and empirical results.

## License

Licensed under the Apache License, Version 2.0 with LLVM Exceptions (`Apache-2.0 WITH LLVM-exception`). See [LICENSE](LICENSE) and [NOTICE](NOTICE).
