# MMIX Test Library (`corpus/`)

An organized, reproducible library of external MMIX programs and differential/cost-model test suites for empirically checking `mmix-run` against Knuth's pinned C simulator (`mmix`) and independent ground-truth specifications.

All third-party sources live under gitignored `third_party/` and `third_party/corpus/` so the `mmix-model` repository itself stays cleanly Apache-2.0 (`WITH LLVM-exception`), while [`manifest.json`](manifest.json) pins every upstream archive SHA-256 and git commit.

## License & Repository Policy

`mmix-model` is licensed under `Apache-2.0 WITH LLVM-exception`. External MMIX corpora carry heterogeneous or non-OSI licenses and are therefore **never committed or vendored** into git; [`scripts/fetch_corpus.py`](../scripts/fetch_corpus.py) fetches them on demand into gitignored `third_party/` using pinned SHA-256 digests and git commits from [`manifest.json`](manifest.json):

| Corpus | Upstream License | Handling |
|---|---|---|
| `supplement` (*The MMIX Supplement*) | All rights reserved (`© Martin Ruckert 2014`, no OSI license) | Fetch-only (`third_party/corpus/supplement/`) |
| `mmixbuch`, `mmixmasters` | All rights reserved (academic site, no explicit OSI license) | Fetch-only, per-file SHA-256 pinned |
| `gimmix` (`Nils-TUD/GIMMIX`) | `GPL-2.0-or-later` (`COPYING`, copyleft) | Fetch-only (`third_party/corpus/gimmix/`) |
| `mmixware`, `mmixware-2025`, `cweb` | Knuth / Levy verbatim-distribution license (`boilerplate.w`, non-OSI) | Fetch-only (`third_party/`) |
| `mmixsamples` | `MIT` (`LICENSE`) | Fetched uniformly under `third_party/mmixsamples/` |
| `checksmix` | `BSD-3-Clause` (`LICENCE`) | Fetched uniformly under `third_party/corpus/checksmix/` |

## Quick Start

Fetch, verify, build helper tools (`testgen`, `rsixfour`, `toocta`, `tolocta`), generate data tables, and expand *The MMIX Supplement* test cases:

```bash
python3 scripts/fetch_corpus.py
```

Inspect what is installed locally:

```bash
python3 mmix-run/tests/test_library.py --list
```

Run the test library:

```bash
# Default: cost suite + all external corpora (~50s, fast 6s per-case timeout)
python3 mmix-run/tests/test_library.py

# Complete sweep: unit/fuzz/demo + cost + corpus + all external corpora incl. N=1000 stress cases (~1m47s)
python3 mmix-run/tests/test_library.py --suite all --full

# Individual suites
python3 mmix-run/tests/cost_suite.py
python3 mmix-run/tests/supplement_suite.py --verify-runtime --full
python3 mmix-run/tests/external_suites.py --suite gimmix checksmix mmixbuch mmixmasters mmixware-2025
```

## Organized Layout

```text
mmix-model/
├── corpus/
│   ├── manifest.json                 # Pinned URLs, SHA-256 digests, git commits, licenses
│   └── README.md                     # This catalog and empirical verification summary
├── scripts/
│   └── fetch_corpus.py               # Reproducible downloader, verifier, tool builder & testgen expander
├── mmix-run/tests/
│   ├── diff_mmix.py                  # Core C mmix vs Lean mmix-run differential comparator
│   ├── test_library.py               # Unified CLI orchestrator across all suites
│   ├── cost_suite.py                 # Isolated (υ, μ) cost-table, B*/PB*, rI/rU, and runtime.mms checks
│   ├── supplement_suite.py           # Classified runner for Martin Ruckert's *The MMIX Supplement*
│   ├── external_suites.py            # Classified runners for gimmix, checksmix, mmixbuch, mmixmasters, mmixware-2025
│   ├── corpus_suite.py               # Existing runner for pinned Knuth mmixware (49) + mmixsamples (18)
│   ├── fuzz_isa.py                   # Directed integer ISA, register-stack, loader & I/O probes
│   ├── fuzz_fp.py                    # 30,108 IEEE 754-1985 / mmix-arith.w FP tests
│   ├── fuzz_trips.py                 # 112 TRIP / rA priority / RESUME 0 / SAVE-UNSAVE tests
│   └── demo_oracle.py                # Verified Lean MMIXDemo exact-cost oracle
└── third_party/                      # Gitignored local storage
    ├── mmixware/                     # Pinned Knuth mmix-20160804.tgz (mmix, mmixal, 49 .mms)
    ├── mmixsamples/                  # theartofcomputerprogramming/mmixsamples (18 .mms)
    └── corpus/
        ├── tools/                    # Built testgen, rsixfour, toocta, tolocta
        ├── mmixware-2025/            # 5 newer Knuth TAOCP Vol 4 .mms from Stanford mmix.tar.gz
        ├── supplement/               # *The MMIX Supplement* (src/, lib/, generated/, expansion_index.json)
        ├── gimmix/                   # Nils-TUD/GIMMIX (tests/user/, tests/diff/)
        ├── checksmix/                # jac18281828/checksmix (tests/golden/, examples/)
        ├── mmixbuch/                 # *Das MMIX Buch* (69 .mms by chapter)
        └── mmixmasters/              # MMIXmasters TAOCP archive (42 .mms by section)
```

## Verified Results (`test_library.py --suite all --full`)

Every suite reports complete classification counts with zero hidden omissions from the denominator. All runs below completed in **106.4 s** with **0 semantic mismatches, 0 cost mismatches, 0 unsupported features, and 0 guest assertion failures**.

### 1. Execution & External Corpus Suites

| Suite | Origin | Pass | Mismatch | Unsup | Timeout | Asm Fail | Missing | Total | Executed Instructions / Cost / Extra Ground Truth |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`supplement`** (`+rI`) | Martin Ruckert, *The MMIX Supplement to TAOCP* Vol 1–3 (`1.3.2`–`6.4`) | **890** | 0 | 0 | 0 | 5 | 41 | 936 | **40,609,654** insns · **60,754,878 υ** · **11,252,010 μ** · **115/115** internal `runtime.mms` `rI` assertions passed |
| **`gimmix`** | `Nils-TUD/GIMMIX` (`tests/user` + user-mode `tests/diff`) | **77** | 0 | 0 | 0 | 0 | 0 | 77 | **216,028** insns · **476,021 υ** · **68,001 μ** · **1,629** register + **26,337** memory octabytes (**27,966** independent state assertions verified via `--dump-json --dump-mem`) |
| **`corpus`** | Knuth `mmixware` (49) + `mmixsamples` (18) | **60** | 0 | 0 | 5 | 2 | 0 | 67 | Includes `silly.mms`, `sim.mms` (MMIX-on-MMIX), and `harm.mms` (3.5M insns) |
| **`mmixbuch`** | *Das MMIX Buch* (`mmix.cs.hm.edu/local/MMIXBuch/`) | **42** | 0 | 0 | 2 | 25 | 0 | 69 | **3,318** insns · **13,446 υ** · **489 μ** (25 library snippets without `Main`; 2 deliberate infinite-loop demos) |
| **`mmixmasters`** | MMIXmasters TAOCP archive (`mmix.cs.hm.edu/mmixmasters/`) | **40** | 0 | 0 | 0 | 2 | 0 | 42 | **32,587** insns · **196,591 υ** · **5,749 μ** |
| **`checksmix`** | `jac18281828/checksmix` (`tests/golden` + `examples`) | **6** | 0 | 0 | 0 | 10 | 0 | 16 | **1,128,251** insns · **1,393,033 υ** · **12,369 μ** · **2/2** golden mathematical `EXPECT` checks (`ackermann` w/ 1,037-octa spill, `sqrt2` across all 4 FP rounding modes + `rA`; 10 checksmix-dialect files using `SETI`/bare labels rejected by strict `mmixal`) |
| **`mmixware-2025`** | Stanford Knuth `mmix.tar.gz` Vol 4 additions (2025) | **3** | 0 | 0 | 2 | 0 | 0 | 5 | `approxGAD.mms`, `bugtest.mms`, `leadingbit.mms` pass; `mtxinv.mms` & `neri-hack.mms` are Halt-less interactive debugger loops |

#### *The MMIX Supplement* Breakdown by TAOCP Chapter (895 expanded cases from 183 `.tst` files)

| TAOCP Chapter | Pass | Asm Fail | Notes |
|---|---:|---:|---|
| Ch. 1 — Basic Concepts (`1.3.2`, `1.3.3`, `1.4.4`) | 21 | 5 | `1.3.3` Program A & B run with TAOCP §1.3.3 eq. (7) permutation stdin; `1.3.2/ex18.tst` has upstream duplicate symbol `X` |
| Ch. 2 — Information Structures (`2.1`–`2.5`) | 158 | 0 | Linked/circular lists, trees, GC, dynamic storage allocators |
| Ch. 3 — Random Numbers (`3.2.1.1`, `3.2.2`, `3.6`) | 44 | 0 | PRNGs, modulus arithmetic |
| Ch. 4 — Arithmetic (`4.2.1`–`4.6.4`) | 128 | 0 | Software vs hardware IEEE FP, multi-precision arithmetic, radix conversion, GCD, factoring, polynomials |
| Ch. 5 — Sorting (`5`–`5.3.1`) | 297 | 0 | Insertion, shell, bubble, quicksort, radix, Batcher, heapsort, merge, distribution (including `N=1000` stress runs) |
| Ch. 6 — Searching (`6.1`–`6.4`) | 242 | 0 | Sequential, binary, BST, AVL balanced trees, digital tries, hashing |

*(41 `.tst` files in upstream `supplement.zip` reference legacy/draft `.mms` or `.dat` filenames absent from the archive and are explicitly classified as `missing_fixture`.)*

### 2. Cost-Model Verification (`cost_suite.py` + `demo_oracle.py` + `supplement` `rI`)

Cost modelling is verified along four independent axes:

1. **Isolated Opcode Cost Table (`cost_suite.py` — 129/129 PASS in 1.5 s):**
   Every row of [`MMIX.ISA.CostTable`](../mmix/MMIX/ISA/CostTable.lean) is bracketed by `GET rI` / `GET rU` and checked simultaneously against (a) Knuth C `mmix -s`, (b) Knuth Fascicle 1 `(Δinsns, Δυ, Δμ)`, (c) internal `rI` interval countdown (`ΔrI == 4 + Δυ mod 2^64`), and (d) internal `rU` usage step count (`ΔrU == 3 + Δinsns`). Covers:
   - `1υ, 0μ` ALU, bit, shift, select, wyde, `GET`/`PUT`/`GETA`, `SWYM`, `SYNC 0`, `PRELD`/`PREGO`/`SYNCD`/`PREST`/`SYNCID`, `JMP`, `FCMP`/`FUN`/`FEQL`/`FUNE`
   - `10υ, 0μ` `MUL`/`MULI`/`MULU`/`MULUI`; `60υ, 0μ` `DIV`/`DIVI`/`DIVU`/`DIVUI` (including divide-by-zero)
   - `4υ, 0μ` `FADD`/`FSUB`/`FMUL`/`FREM`/`FINT`/`FIX`/`FIXU`/`FLOT`/`FLOTU`/`SFLOT`/`SFLOTU`/`FCMPE`/`FEQLE`; `40υ, 0μ` `FDIV`/`FSQRT`
   - `1υ, 1μ` all loads (`LDB..LDOU`, `LDSF`, `LDHT`, `LDUNC`) and stores (`STB..STOU`, `STSF`, `STHT`, `STUNC`, `STCO`)
   - `2υ, 2μ` `CSWAP` (both hit and miss)
   - `3υ, 0μ` `GO`, `PUSHGO`, `POP`; `1υ, 0μ` `PUSHJ`; `1υ, 20μ` `SAVE` & `UNSAVE`
   - All 16 branch opcodes (`BN..BEV` vs `PBN..PBEV`) in both taken and untaken directions (`1υ` predicted vs `3υ` mispredicted)
   - `TRAP` (`5υ, 0μ`), `TRIP` (`5υ, 0μ`), arithmetic trip dispatch, and `RESUME 0` (`5υ, 0μ`) with `direct`, `AGAIN` (both predicted and mispredicted branches), `CONT`, and `SET` (`1υ, 0μ`)
   - Deep register-stack spill (`680` live octas > 256-entry `lring`), confirming `0μ` spill cost in Knuth's architectural `mmix` model
2. **TAOCP Analytical Runtime Assertions (`supplement_suite.py --verify-runtime` — 115/115 PASS):**
   Upstream `lib/runtime.mms` contains a latent bug (`SRU $255,$255,32; BEV $255,3F`) that tests the reserved zero byte of `rN` (`0x01000100_xxxxxxxx`) instead of `SUBSUBVERSION` (bits 40..47), silently skipping all runtime assertions even in stock `mmix`. Patching the shift to `SRU $255,$255,40` activates all **115** embedded `rI` checks against Knuth/Ruckert's exact analytical `υ` running times from *The MMIX Supplement*; all **115/115** pass identically on both `mmix` and `mmix-run`.
3. **Differential Cost Agreement on Every Executed Program:**
   Every single passing test across `supplement`, `gimmix`, `corpus`, `checksmix`, `mmixbuch`, `mmixmasters`, `mmixware-2025`, and `fuzz_*` compares exact `instructions`, `υ` (`oops`), `μ` (`mems`), `good guesses`, and `bad guesses` against Knuth's C `mmix -s`.
4. **Lean-Proved Exact Cost Specifications (`demo_oracle.py` — 3/3 PASS):**
   `demoDeepRec` (`1,375υ, 5μ`, 107 spills/reloads), `demoTailLoop` (`686υ, 5μ`), and `demoExpr` (`1,290υ, 20μ`) agree with both Lean theorems (`MMIXDemo.compile_correct`) and Knuth's C `mmix`.

### 3. Unit / Fuzz Oracle Gates

| Gate | Result | Scope |
|---|---:|---|
| `fuzz_isa.py` | **51/51** | Integer arithmetic, register windows, spilling, `.mmo` loader (`lop_fixrx`, bootstrap, startup hook), and I/O |
| `fuzz_fp.py` | **30,108/30,108** | 160 batches across all FP instructions + `LDSF`/`STSF`, exporting result bits and `rA` |
| `fuzz_trips.py` | **112/112** | Priority trips, `RESUME 0` (`AGAIN`/`CONT`/`SET`), `SAVE`/`UNSAVE`, and 14 illegal-instruction rejections |
| `demo_oracle.py` | **3/3** | End-to-end verified `MMIXDemo` programs |
| `scripts/test_audit_negative.py` | **20/20** | Fail-closed TCB audit rejections |
