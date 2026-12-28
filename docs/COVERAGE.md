# Architecture & Coverage Boundaries (`mmix-model`)

**M0–M6 complete.** The two layers share `StepProg` instruction semantics. Layer 1 is the compiler proof target. Layer 2 executes user programs under Knuth’s MMIXware ABI, including priority trips, injected instructions, context save and restore, and all eleven system calls. See [the audit counts, theorem inventory and differential results](CLAIM.md).

## Target coverage

### Layer 2 (`MMIXWare` — Concrete User-Mode `mmixware`)
- All 256 opcodes `0x00..0xFF` (`InstrWord` total bijection + `parseInstr` structural legality).
- Full Knuth integer arithmetic (`DIV` floor division, 128-by-64 `DIVU`, unmasked shifts, `SL` overflow, `MUL`/`MULU`, `BDIF`/`WDIF`/`TDIF`/`ODIF`, `MUX`, `SADD`, `MOR`, `MXOR`).
- Constructive Knuth `mmix-arith.w` IEEE 754-1985 floating-point (`0x01..0x17`, `LDSF`/`STSF`/`SFLOT`, ties-to-even `FREM`, `FINT`, `rE` epsilon `FCMPE`/`FUNE`/`FEQLE`, `rA` rounding & exception flags). This faithfully matches Knuth's `mmix-arith.w` rather than strict IEEE 754 where they differ (overflow returns `±∞` under all rounding modes instead of saturating to `±maxFinite`, `pack32` uses the `0x100000` tininess boundary, `fsqrt` tests sign before NaN, and `withinE` drops the smaller operand for `gap > 54`).
- Exact register-stack windowing (`ensureDest`, `PUSHJ`/`PUSHGO`/`POP`, `PUT rL`/`PUT rG`, 256-entry circular `lring` + `rO`/`rS` spilling to `Stack_Segment` `0x6000…`).
- User-mode `rA` priority trip dispatch (`0x00..0x80`), `TRIP`, `RESUME 0` with `AGAIN`, `CONT` and `SET`, and `SAVE`/`UNSAVE`.
- Complete 13-record `.mmo` XOR loader (`lop_pre`..`lop_end`, incl. `lop_fixo`/`lop_fixr`/`lop_fixrx`), `M4[0xF0]` startup hook, bootstrap `UNSAVE`, `argc`/`argv` pool initialization, and `Main` in `$255`.
- All 11 `mmix-io.w` `TRAP` syscalls (`Halt`, `Fopen`..`Ftell`) via typed `World`.
- Knuth Fascicle 1 deterministic `(υ, μ)` cost table (`B*` vs `PB*` branch prediction asymmetry).

### Trip dispatch and resumption

[WareHandler](../mmix-ware/MMIXWare/Machine/WareHandler.lean) checks newly raised events after writing the instruction result. An exact underflow is suppressed when U is disabled. The highest enabled event wins in the following order.

| Event | TRIP | D | V | W | I | O | U | Z | X |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Vector (hex) | 00 | 10 | 20 | 30 | 40 | 50 | 60 | 70 | 80 |

The taken bit is removed from the new events. The remaining events accumulate in the sticky byte, preserving previously logged bits. The handler gets the next PC in `rW`, the marked raw instruction in `rX`, and the evaluated operands carried by `InstrOutcome` in `rY` and `rZ`. For a trapping store these are the containing octabyte’s address and the stored source. After writeback, `rB` receives `$255` and `$255` receives `rJ`. Below location `0x90` (checked on the explicit instruction `loc` carried in `.trap`), `TRAP 0,Halt,1` writes a warning to handle 2 and continues.

`RESUME 0` costs $(5,0)$ and sets the PC to `rW`. A set sign bit in `rX` returns directly (`pending = none`). Otherwise [Pending](../mmix-ware/MMIXWare/Machine/Pending.lean) supplies one separately charged `Injected` instruction at `rW - 4`, without a fetch.

| Ropcode | Operation | Restrictions and cost |
|---|---|---|
| 0 | AGAIN executes the low tetra of `rX` | Ordinary decoding and cost, including branch prediction |
| 1 | CONT classifies the low tetra via the shared `Opcode ≃ OpClass` classifier (`ContOp.ofWord`) and substitutes `rY` and `rZ` into shared `Exec` helpers | Rejects branches, loads/stores, and `0xF*` control ops (matching MMIX-SIM's forbidden high nibbles 4, 5, 8–B and F). Original `Instr` cost (`ContOp.cost_eq`) |
| 2 | SET writes `rZ` directly to the encoded destination | Costs $(1,0)$. Event bits come from `rX[47:40]`, corresponding to `g[rX].h & 0xff00` in MMIX-SIM |

All three prohibit injecting `RESUME`. CONT and SET also reject marginal destinations. Invalid ropcodes and prohibited combinations fault with `.illegalInstruction`.

`SAVE` serializes the live window, count hole, globals, `rB rD rE rH rJ rM rR rP rW rX rY rZ` and packed `rG/rA`. The [round-trip proof](../mmix-ware/MMIXWare/Proofs/SaveUnsave.lean) covers the logical stack and every visible register. Each context instruction costs $(1,20)$. MMIX-SIM updates `cur_round` on `PUT rA`. After `UNSAVE`, `GET rA` sees the restored status while implicit rounding still uses the most recent `PUT rA` mode, initially nearest. The trip suite checks this distinction with `FIX` before and after rewriting the restored status.

### Layer 1 (`MMIX` — Algebraic Proof Target)
- Shared `StepProg` instruction semantics over algebraic `List SavedFrame` (bounded stack capacity `D < 2⁵⁸` and `D + L ≤ 2⁵⁸`), user memory `< 0x6000…`, segment-0 fetch `< 0x2000…`, sticky `rA` event flags + rounding mode, and all 11 typed `mmix-io.w` syscalls (`Halt`, `Fopen`, `Fclose`, `Fread`, `Fgets`, `Fgetws`, `Fwrite`, `Fputs`, `Fputws`, `Fseek`, `Ftell`) when buffers/scans stay below `stackBase`.
- The following operations return `.unsupported` and lie outside the successful runs covered by `arch_refines_ware`.
  - `TRIP`, `RESUME`, low-vector halt warnings, and `PUT rA` with nonzero enable bits (`bits 8..15 ≠ 0`),
  - `SAVE`, `UNSAVE`, and `GET` of microarchitectural specials (`rC`, `rI`, `rN`, `rO`, `rS`, `rT`, `rTT`, `rK`, `rQ`, `rU`, `rV`),
  - Data accesses or syscall buffers that extend into the register stack segment, including a bounded string or wide-string scan without a terminator below `stackBase`,
  - Stack capacity overflow, `POP` on an empty stack, or a raw write or PUSH request for an unallocated local (the instruction lifecycle allocates it first).

Both layers require the start address of an `Fread` or `Fwrite` buffer to be below `userLimit`, including for zero-length transfers. An invalid user range faults.

## Corpus classification

[corpus_suite.py](../mmix-run/tests/corpus_suite.py) classifies every supplied `.mms` source. All 60 programs that assembled and finished matched the oracle.

| Classification | mmixware | mmixsamples | Total |
|---|---:|---:|---:|
| pass | 42 | 18 | 60 |
| semantic_mismatch | 0 | 0 | 0 |
| unsupported_feature | 0 | 0 | 0 |
| missing_fixture | 0 | 0 | 0 |
| interactive | 0 | 0 | 0 |
| timeout | 5 | 0 | 5 |
| assembler_failure | 2 | 0 | 2 |
| **Total** | **49** | **18** | **67** |

- `silly.mms` passes with 1,243 instructions, 179 good and 19 bad branch predictions, $(2557,99)$ cost and halt PC `0x3b4`. Its opcode sweeps use AGAIN. Its explicit trip uses SET and its exact-underflow handler uses CONT. Both warnings are checked on stderr.
- `sim.mms` passes with the `hello.mmb` fixture generated by `mmix -D`. Its interpreter uses `PUT rA` with underflow enabled and dispatches operations via `PUT rX`, `PUT rW` and `RESUME`. The fixture exercises a particular guest program.
- Both simulators exceeded the two-second limit on `saddle1.mms`, `saddle2.mms`, `strcpy.mms`, `traffic.mms` and `valid.mms`. These runs contribute no equivalence claim.
- The pinned assembler rejects `halves.mms` because `GREGTOP` is unknown and `number1.mms` because `Main` is undefined.

For the extended external test library (*The MMIX Supplement to TAOCP*, `GIMMIX`, `checksmix`, *Das MMIX Buch*, `MMIXmasters`, and Knuth's 2025 Vol 4 additions) and isolated `(υ, μ)` cost-table verification, see [`corpus/README.md`](../corpus/README.md).

The three demo objects also match their Lean specifications. The recursive demo reaches 362 live octas and the C trace confirms 107 spills and 107 reloads.

| Demo | Exit | υ | μ |
|---|---:|---:|---:|
| demoDeepRec | 0 | 1,375 | 5 |
| demoTailLoop | 0 | 686 | 5 |
| demoExpr | 0 | 1,290 | 20 |

## Explicit exclusions
- Privileged hardware lies outside the user-mode target. This includes virtual memory, `LDVTS`, dynamic interrupts, privileged `SYNC 4..7`, `RESUME 1` and addresses at or above `0x8000_0000_0000_0000`.
- The cost model follows the deterministic architectural costs of `mmix`. It excludes the superscalar and cache behavior of `mmmix`. Register-stack spills add no μ. Stack capacity is bounded separately.
- The model uses unbounded natural numbers for both cost components. Comparison with printed machine counters assumes no counter overflow.
