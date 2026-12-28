# Contributing to mmix-model

Thank you for your interest in contributing to `mmix-model`.

## License (Inbound = Outbound)

This repository is licensed under the **Apache License, Version 2.0 with LLVM
Exceptions** (`SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`). See
[LICENSE](LICENSE) for the full text.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this repository shall be licensed under **Apache-2.0 WITH
LLVM-exception** (both the Apache License, Version 2.0 and the LLVM Exceptions
in [LICENSE](LICENSE)), without any additional terms or conditions.

## Developer Certificate of Origin (DCO)

We do not require a Contributor License Agreement (CLA). Instead, every commit
must certify adherence to the [Developer Certificate of Origin 1.1](DCO)
(https://developercertificate.org/) by including a `Signed-off-by` trailer:

```text
Signed-off-by: Your Real Name <you@example.com>
```

Use `git commit -s` to add this line automatically. Use your real name (not an
anonymous handle or pseudonym) and an email address matching your commit author.
Pull requests are checked automatically for valid `Signed-off-by` trailers by CI
([.github/workflows/dco.yml](.github/workflows/dco.yml)).

## Copyright and File Headers

- See [COPYRIGHT](COPYRIGHT) for the repository copyright notice and
  [CONTRIBUTORS](CONTRIBUTORS) for the list of contributors.
- Contributors retain copyright to their own contributions. Git history is the
  canonical record of authorship; do not add individual contributor names to
  source file headers or add contributor credits to [NOTICE](NOTICE) (which is
  reserved for required third-party attributions).
- New source files may optionally carry a single SPDX header:

  ```text
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  ```

## Third-Party Code and License Hygiene

- Do not commit copyleft code (GPL, LGPL, AGPL, MPL, etc.) or non-OSI /
  all-rights-reserved third-party code anywhere in this repository.
- External MMIX test corpora and Knuth's MMIXware reference toolchain are
  fetched on demand into gitignored `third_party/` via
  [corpus/manifest.json](corpus/manifest.json) and
  [scripts/fetch_corpus.py](scripts/fetch_corpus.py); never vendor them into
  git.
- Any vendored permissive code (such as MIT, BSD-2-Clause, BSD-3-Clause, Zlib,
  CC0, or `Apache-2.0 WITH LLVM-exception`) must be clearly isolated and retain
  its original copyright and license notices (and, where required, an entry in
  [NOTICE](NOTICE)).

## AI-Assisted Contributions

AI-assisted and agent-assisted contributions are welcome — no tool disclosure is
required. Contributions are judged on correctness, simplicity, and provenance,
not on which tools produced them:

- **Human accountability:** A human contributor must review the diff, stand
  behind changes to semantics, proofs, the TCB, runner code, or tests, and sign
  off every commit under the [DCO](DCO). Do not submit unreviewed agent dumps.
- **Verification over process:** Kernel-checked Lean proofs, fail-closed TCB
  audits (`Proofs.Proved`), negative audit tests, and differential/cost oracle
  suites are the primary bar. Changes that alter specifications, trusted
  boundaries, or unverified host/oracle code must explain why soundness is
  preserved.
- **Clean-room provenance:** Do not copy, translate, or prompt-extract code from
  GPL or proprietary simulators, assemblers, or libraries. DCO and licensing
  requirements apply identically regardless of tooling.

## Technical Requirements

Review [docs/CLAIM.md](docs/CLAIM.md) and [docs/COVERAGE.md](docs/COVERAGE.md)
before making architectural changes. Before submitting a pull request:

1. Build all libraries and run the build-time TCB audit drivers without
   warnings:

   ```sh
   LEAN_NUM_THREADS=2 lake --wfail build
   ```

2. Run the fail-closed negative audit suite:

   ```sh
   python3 scripts/test_audit_negative.py
   ```

3. Run the relevant differential execution and cost-model suites (see
   [corpus/README.md](corpus/README.md)):

   ```sh
   python3 mmix-run/tests/test_library.py --suite all
   ```

4. Keep `MMIX`, `MMIXWare`, and `MMIXDemo` warning-free, Mathlib-free, and
   passing [`MMIX.Proofs.Audit`](mmix/MMIX/Proofs/Audit.lean) — with complete
   module coverage, import-only audit drivers, layer-directional imports, no
   `sorry`/`admit`/user axioms/`native_decide`/`unsafe`/`partial`/code
   replacement, executable axioms restricted to `{propext, Quot.sound}`
   (`Classical.choice` allowed in proofs only), and transitive `Quot`-free LCNF
   `.base` compilation.
5. Include a concise, informative commit message body summarizing changes and
   verification evidence.
