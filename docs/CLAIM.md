# Trust and verification claims

M0–M6 are complete for the [user-mode target](COVERAGE.md). Lean proves a simulation between the two Lean machines. Agreement with the pinned C simulator is empirical.

## Library audits

Lean 4.38.0-rc2 completed `LEAN_NUM_THREADS=2 timeout 180s lake --wfail build` without warnings, including `mmix-run`. Each library's `Proofs.Proved` driver runs the [audit](../mmix/MMIX/Proofs/Audit.lean). These are the counts the drivers reported, including generated declarations.

| Library | Declarations | Quot-free LCNF `.base` bodies |
|---|---:|---:|
| MMIX | 4,723 | 855 |
| MMIXWare | 1,773 | 184 |
| MMIXDemo | 519 | 57 |

The audit checks import coverage (including top-level `<Lib>.lean` files), requires import-only audit drivers (`constants.map₂.isEmpty`), enforces a layer-directional transitive import allowlist (`MMIX` → `{Init, Std, MMIX}`; `MMIXWare` → `{Init, Std, MMIX, MMIXWare}`; `MMIXDemo` → `{Init, Std, MMIX, MMIXWare, MMIXDemo}`), isolates `MMIX.Proofs.Audit` from semantic modules (directly and transitively), and rejects user axioms, proof holes, `native_decide`, unsafe or partial implementations, noncomputable executable definitions, code replacement and Mathlib imports. The executable axiom allowance is `{propext, Quot.sound}`. Proofs may additionally use `Classical.choice`. The transitive LCNF `.base` traversal rules out runtime `Quot` calls across library executables and their callees. All 20 [negative fixtures](../scripts/test_audit_negative.py) produced their expected rejections.

## Kernel-checked results

- **M0** proves the raw codec bijection on all $2^{32}$ tetras (`decodeWord_encodeWord`, `encodeWord_decodeWord`), the algebraic opcode bijection (`classifyOp_encodeOp`, `encodeOp_classifyOp` over `Opcode ≃ OpClass`), the legal codec laws (`parseInstr_encodeInstr`, `encodeInstr_of_parse`) with zero `set_option` overrides, `ContOp.cost_eq` (cost agreement for `RESUME 0` `CONT`), and the monad, fold and fold-uniqueness (`StepProg.fold_unique`) laws for `StepProg`.
- **M1** gives the typed world semantics, positive inductive whole-program `Total`, and compositional effectful `TotalTo` (`TotalTo.bind`, `TotalTo.seq`, `TotalTo.loop_nat`, `TotalTo.loop_nat_potential`, `TotalTo.toTotal`, `totalTo_of_refines`). Results include `runProg_ret`, `runProg_request`, `runProg_bind`, `total_false_impossible`, `total_implies_partial`, `wpProg_iff`, `wpProg_bind`, `wpProg_frame` for invariants preserved by the requests in a program, `wpStep_of_wpProg_normal`, cost-graded internal execution `Steps` (`Steps.toTotal`, `Steps.loop_nat`), and full compiler-target instruction/ABI rules (`StepLemmas`, `WindowABI` with arbitrary-`yz` `POP` and `StackBudget`, plus `fputs_loop_totalTo` / `fputs_loop_total` exercising compositional `TotalTo.loop_nat` and `wpProg_frame` with I/O).
- **M2–M3** connect shared execution to the concrete ring. [The invariant](../mmix-ware/MMIXWare/Proofs/Invariant.lean) bounds stack use by $D+L\le 2^{58}$ and ring occupancy by $D+L-s<256$. It relates active rounding modes and requires no pending `Injected` instruction. `OrdSpecials` is a total 18-field record, `ArchRegs` uses pure `List` locals with `@[simp]` read-after-write combinators (`setLocal`, `putGlobal`, `shrinkRL`, `setRG`) and `Except UnsupportedKind`, `MmoImage` and `Ring` carry intrinsic size/threshold invariants, and `IntArith`/`BitMatrix` prove compiler-lowering specs (signed overflow, `divS` floor-to-truncating bridge, `mulU_to_smulhi`, shifts, `CMP`/`CMPU` trichotomy, `mor_bswap`, `evalWyde_literal64`). Layer 1 stores only rounding and sticky flags in `ArithStatus`. Its embedding into `WareStatus` sets all trip enables to zero, and `ArithStatus.logEvents_toWare` proves that this embedding commutes with event logging. All 11 `mmix-io.w` syscalls are marshalled once via `SyscallAlgebra`/`invokeSyscall` and refined generically via `invokeSyscall_refines`. `run_refines` lifts request simulation to arbitrary result types. [The machine results](../mmix-ware/MMIXWare/Proofs/Refine.lean) include `step_refines`, `partial_refines`, `total_refines`, `totalTo_refines`, and `MMIXWare.arch_refines_ware` across all 11 user syscalls. Every halted Layer 1 run from related states has a matching Layer 2 run with the same trace, exit code, final world and exact $(υ, μ)$ cost. Final machine states remain related.
- **M4** proves `parse_emit`, `resolve_canonical` and [`MMIXWare.loadStart`](../mmix-ware/MMIXWare/Proofs/LoadStart.lean). Well-formed canonical images and launch arguments give related initial states with the specified entry point, registers, static memory, and full `PoolAt` layout (`M8[poolBase] = poolEnd`, null-terminated `argv[]` table, zero-padded octabyte-aligned argument strings, and clean zeroed free pool `[poolEnd, stackBase)`). (`canonicalObject` emits an empty symbol table `.lop_stab #[]`, binding the entry point directly via `$255` in `lop_post`.)
- **M5** proves [`MMIXDemo.compile_correct`](../mmix-demo/MMIXDemo/Proofs/Correct.lean). With well-formed arguments, sufficient stack and a world admitting the expected stdout, the emitted object loads and satisfies `Total wareStep` with the specified output trace, exit code and `Program.exactCost`.
- **M6a** proves [`MMIX.Arith.Ieee.remEven_spec`](../mmix/MMIX/Arith/FloatOps.lean). The integer reduction in `FREM` gives the residual for a nearest, ties-to-even quotient.
- **M6b** proves [`MMIXWare.unsave_save_restores_observable_context`](../mmix-ware/MMIXWare/Proofs/SaveUnsave.lean). Given `RingRefines`, a global destination and stack headroom, restoring from the saved pointer reestablishes the original abstract register stack for every `WareStatus`. This includes every logical register, the old destination, `rG`, `rL`, `rO`, `rA` and all twelve saved ordinary specials. Memory may change outside the backing stack and serialized frame. `Context.save_restore` also allows an arbitrary receiving `Ring` (whose backing array sizes are intrinsic). The physical spill frontier need not be identical.

## Oracle evidence

| Gate | Result | Observation |
|---|---:|---|
| [Integer ISA](../mmix-run/tests/fuzz_isa.py) | 51/51 | Arithmetic, windows, memory, loader and I/O |
| [Floating point](../mmix-run/tests/fuzz_fp.py) | 30,108/30,108 | 160 batches exporting result bits and `rA` |
| [Trips and RESUME](../mmix-run/tests/fuzz_trips.py) | 112/112 | 98 normal comparisons and 14 illegal-instruction checks |
| [Verified demos](../mmix-run/tests/demo_oracle.py) | 3/3 | Both simulators agree with the Lean specifications |
| [Cost table & branch prediction](../mmix-run/tests/cost_suite.py) | 129/129 | Isolated `(υ, μ)` cost rows, all 32 `B*`/`PB*` taken/untaken pairs, `TRAP`/`TRIP`/`RESUME`, `SAVE`/`UNSAVE`, `0μ` stack spills, and internal `ΔrI`/`ΔrU` |
| [Core source corpus](COVERAGE.md#corpus-classification) | 60 passes in 67 sources | Five paired timeouts and two assembler failures (`mmixware` + `mmixsamples`) |
| [The MMIX Supplement (+rI)](../mmix-run/tests/supplement_suite.py) | 890 passes in 936 entries | 40,609,654 instructions, 60,754,878 υ, 11,252,010 μ; **115/115** internal `runtime.mms` `rI` assertions passed (with upstream `SRU 32→40` fix); 5 upstream assembler failures, 41 upstream missing fixtures |
| [GIMMIX user-mode](../mmix-run/tests/external_suites.py) | 77/77 | 1,629 registers + 26,337 memory octabytes (27,966 state assertions verified via `--dump-json --dump-mem`) |
| [checksmix / MMIXBuch / MMIXmasters / mmixware-2025](../corpus/README.md) | 91 passes in 132 sources | Zero mismatches; 2/2 golden `EXPECT` checks (`ackermann`, `sqrt2`); 4 paired timeouts and 37 fragment/dialect assembler failures |

The trip probes also compare guest stderr. For illegal instructions, stock MMIXware prints a diagnostic and stops, while the Lean host reports `.illegalInstruction`. Those 14 probes compare the rejection category. The trip dispatch, injected execution and general FP behavior are tested against C. The Lean proofs above do not establish C equivalence.

- The pinned oracle is `mmix-20160804.tgz` (SHA-256 `fad8e64fddf2d75cbcd5080616b47e11a2d292a428cdb0c12e579be680ecdee9`), tangled with `ctangle` (`ascherer/cweb`) and compiled with `gcc -O2 -std=gnu89`, `lring_size = 256`.
- All external corpora (pinned SHA-256 digests, git commits, and licenses) are cataloged in [`corpus/manifest.json`](../corpus/manifest.json) and fetched on demand into gitignored `third_party/` by [`scripts/fetch_corpus.py`](../scripts/fetch_corpus.py). See [`corpus/README.md`](../corpus/README.md) for the full breakdown and [`test_library.py`](../mmix-run/tests/test_library.py) for the unified runner.
- The [differential gate](../mmix-run/tests/diff_mmix.py) compares byte-exact stdout, POSIX exit status, halt address, instruction count, branch guesses, `(υ, μ)`, and output files. Stock `mmix -s` appends statistics to stdout. Only its final report is removed. Directed probes export selected registers and memory through `Fwrite`. Stock MMIXware supplies no full state dump for comparison.
- `--dump-json` reports the full unsigned exit octa, nonzero logical registers, `rI`, `rU`, and (when `--dump-mem LO..HI` is supplied) requested memory octabyte ranges on stderr. POSIX exposes the exit octa's low byte. `--stdin-file PATH` matches `mmix -fPATH` for programs that read to EOF. Without this option, Knuth's interactive stdin buffer treats end of input as a panic.
- The supplied `mmix` binary has SHA-256 `bfc09bf9bee999be7a4b0786437eb789b374282e7a455f1300f01e52a5ad2fbb` and `mmixal` has SHA-256 `c4410afcf444de19261e1bb5ecfe5875d85850e9042230acf5651aec140f8439`. The low tetra of `rN` records this simulator's build timestamp, `0x6b31316a`. Rebuilding MMIXware can change that constant.

## Trust boundary

Kernel checking depends on Lean's kernel and the stated axioms. The build-time auditor relies on Lean's environment and compiler representation. Executing the model additionally relies on the Lean compiler and runtime, the `MMIXRun` host shell and `mmix-run/stdio.c`. The Python harnesses, C toolchain, assembler and oracle are part of the empirical comparison.
