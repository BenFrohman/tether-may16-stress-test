# Truth Gate

`Semantics.lean` holds `formal_claim` (what the Lean development proves) and `paper_claim` (an independent transcription of Theorem 1 and of the December 27, 2026 settlements of Proposition 1, the tethered-bracket Jacobi identity, and the mollifier commutator bound). Defining `paper_claim` through `formal_claim` would make `intended_correspondence` empty, so it is forbidden.

`bash scripts/verify-lock.sh` must pass before any public claim is made from this repository. A change to either statement or to the paper needs the author's approval and a new lock (`python3 scripts/verify.py --write-lock`). Benjamin Stanley Frohman recorded the current transcription on December 27, 2026 (approver: Benjamin Stanley Frohman, in truth-gate.lock.json). Paper version 1.0.0 carries DOI [10.5281/zenodo.25673804](https://doi.org/10.5281/zenodo.25673804).
