## Summary

<!-- Briefly describe what this change does and why. -->

## Spec / TCB Impact

<!-- Note any changes to specifications, trusted boundaries, or host/oracle code (or write "None"). -->

## Verification

<!-- List the build, audit, and test commands run and their results. -->

## Checklist

- [ ] Every commit is signed off under `DCO` (`git commit -s`).
- [ ] All contributions are submitted under `Apache-2.0 WITH LLVM-exception` (see `LICENSE` and `CONTRIBUTING.md`).
- [ ] `LEAN_NUM_THREADS=2 lake --wfail build` and `python3 scripts/test_audit_negative.py` pass without warnings.
