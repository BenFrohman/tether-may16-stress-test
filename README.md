# tether-may16-stress-test

A stress test of the May 16, 2026 Frohmanian Symplectic Tether log for 3D incompressible Navier–Stokes, with a Lean 4 development, a paper and a dated priority record.

## Results

- `u_λ = λu(λx, λ²t)` is an exact symmetry of Navier–Stokes and the tether reformulation respects it. What fails in 3D is energy supercriticality.
- The correction `B` is symmetric. Where it is degenerate on the energy it adds no damping; written in vorticity variables, as in the log, degeneracy fails.
- The estimate chain breaks at the L^∞ Calderón–Zygmund step, both interpolation inequalities and the absorption constant (`κ''` is negative).
- Neither `-κM²` damping nor `κ = 1` is derived. If Form B holds, then global regularity follows.
- Without Form B, adding `-κ‖ω‖∞ u` gives modified damped Navier–Stokes, globally regular for `κ ≥ 1` (paper proof).

Full table: [`STRESS_TEST_AUDIT.md`](STRESS_TEST_AUDIT.md). Paper: [`paper/main.pdf`](paper/main.pdf). Dating: [`PRIORITY_CLAIM.md`](PRIORITY_CLAIM.md).

## Verify

```bash
python3 -m unittest discover -s tests   # archive hash, constants, Beltrami example, lock
lake exe cache get
bash scripts/verify-lock.sh             # build, then axiom audit of 106 theorems
```

Lean 4.26.0 with Mathlib v4.26.0. No `sorry`, no added axioms. `Semantics.lean` independently transcribes (`paper_claim`) Theorem 1 of the paper together with the December 27, 2026 settlements of Proposition 1 (the stretching bound and enstrophy monotonicity for modified damped Navier–Stokes), the tethered-bracket Jacobi identity, and the mollifier commutator bound, and proves it equivalent to `formal_claim`. Benjamin Stanley Frohman recorded that transcription on December 27, 2026, as recorded in `truth-gate.lock.json`.

## Citation

Citation metadata is in [`CITATION.cff`](CITATION.cff). Version 1.0.0 is archived on Zenodo under DOI [10.5281/zenodo.25673804](https://doi.org/10.5281/zenodo.25673804).

Benjamin Stanley Frohman, *A Stress Test of the Frohmanian Symplectic Tether Log of May 16, 2026: Degeneracy, Scaling, and What Form B Would Give*, version 1.0.0, December 26, 2026. DOI: [10.5281/zenodo.25673804](https://doi.org/10.5281/zenodo.25673804).

```bibtex
@software{frohman_tether_may16_2026,
  author  = {Frohman, Benjamin Stanley},
  title   = {A Stress Test of the Frohmanian Symplectic Tether Log of May 16, 2026},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/BenFrohman/tether-may16-stress-test},
  doi     = {10.5281/zenodo.25673804}
}
```

MIT License. Sole author: Benjamin Stanley Frohman. Prepared with assistance from Grok (xAI), which is not an author.
