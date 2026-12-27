# Truth Gate

`Semantics.lean` holds `formal_claim` (what the Lean development proves) and `paper_claim` (an independent transcription of Theorem 1). Defining `paper_claim` through `formal_claim` would make `intended_correspondence` empty, so it is forbidden.

`bash scripts/verify-lock.sh` must pass before any public claim is made from this repository. A change to either statement or to the paper needs the author's approval and a new lock (`python3 scripts/verify.py --write-lock`). Approval of the current transcription is pending.
