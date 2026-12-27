---
name: tether-may16-verify
description: Verify the 5/16/26 Tether stress test (archive hash, constants, Lean build, axiom audit).
---

Run from the repository root:

1. `python3 -m unittest discover -s tests`
2. `lake exe cache get && bash scripts/verify-lock.sh`
3. Report failures verbatim. Do not edit `paper_claim` or the lock to make a check pass.
