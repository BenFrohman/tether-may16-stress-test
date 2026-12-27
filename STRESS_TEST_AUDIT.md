# Stress test of the 5/16/26 EDITS log (Iterations 1, 2, 4, 5)

Source: [`archive/2026-05-16-edits.md`](archive/2026-05-16-edits.md). Iteration 3 is not in the text. Verdicts are **proved**, **disproved** or **unsettled**. "Lean" names a theorem in this repository; "paper" means an argument or citation in [`paper/main.pdf`](paper/main.pdf).

## A. Holds without extra hypotheses

| Statement | Basis |
|---|---|
| Exact NS scaling `u_λ = λu(λx, λ²t)`; the tether reformulation respects it. Viscosity is marginal. | Lean `residual_scaling` |
| Energy is supercritical: `∫|u_λ|² = λ⁻¹∫|u|²` on R³ | Lean `energy_scaling` |
| A correction with `B(F,H) = 0` adds no damping | Lean `degenerate_adds_no_damping` |
| Degeneracy when the energy variation is `u` (velocity variables) | Lean `Bform_energy_zero` |
| Viscous term has a sign at a spatial maximum of `|ω|`; `S = ∫(½|ω|² + κ/4|ω|⁴)` identity | paper |
| Local existence in `H^s`, `s > 5/2`, and the BKM criterion | classical citations (the log's sketch has gaps, see C) |
| Pressure `p = (-Δ)⁻¹ div div(u⊗u)` | paper |

## B. Holds only under a hypothesis or for a different system

| Statement | Hypothesis | Basis |
|---|---|---|
| `M(t) ≤ M(0)` | Form B: `M' ≤ (c-κ)M²`, `c ≤ κ` | Lean `formB_ceiling` |
| Global regularity | Form B, plus the BKM criterion | Lean `formB_global`, paper |
| `b` bounded on finite intervals | `dS/dt ≤ C - κ''b` with `κ'' ≥ 0` | Lean `lyapunov_bound` |
| Global regularity of **modified damped NS** with `-κ‖ω‖∞ u`, `κ ≥ 1` | changes the equation | paper, Proposition 1 (not Lean-checked) |

Neither `-κM²` damping nor `κ = 1` is derived from Navier–Stokes. If Form B holds, then global regularity follows.

## C. Fails

| # | Claim in the log | Verdict | Why | Basis |
|---|---|---|---|---|
| 1 | `B(F,H) ≡ 0` with variations `δ/δω` (It. 1, 2) | disproved | `δH/δω` is the stream function, not `u`; two Beltrami modes give `B(H,H) < 0` | Lean `beltrami_degeneracy_fails`, paper |
| 2 | `B` is a symplectic, antisymmetric term (It. 5, A1) | disproved | `B` is symmetric; symmetric plus antisymmetric forces 0 | Lean `Bform_symm`, `symm_antisymm_eq_zero` |
| 3 | `‖∇u‖∞ ≤ C_CZ ‖ω‖∞`, `C_CZ(3) ≤ 2.598` (It. 2, 4) | disproved | the operator is unbounded on L^∞ | classical citation |
| 4 | `M⁸` remainder "bootstrap-controlled" (It. 2) | disproved as a uniform bound by `b` | `M⁸ ~ λ¹⁶`, `b ~ λ⁵` | Lean `m8_not_controlled_by_b` |
| 5 | `M ≤ C b^{3/8}‖∇ω‖^{1/2} + C` (It. 2) | disproved | without `+C`: degree 2 against degree 1; with a fixed `+C`: fails for `ω ↦ λω(λx)` | Lean `iteration2_interpolation_fails`, `iteration2_with_constant_fails` (exponents) |
| 6 | `‖f‖∞ ≤ C‖f‖₄^{3/4}‖∇f‖₂^{1/4} + C'‖f‖₂`, `C_GN ≤ 2.5` (It. 4) | disproved | fails under concentration | Lean `iteration4_interpolation_fails` (exponents), paper |
| 7 | `κ'' ≥ 0.312` (It. 4) | disproved | its own formula gives `-9.093` | Lean `printed_kappa_bound_false` |
| 8 | `P = I - ∇(-Δ)⁻¹ div` (It. 4) | disproved | sign; the output is not divergence-free | Lean `printed_leray_sign_fails` |
| 9 | `u ∈ C¹([0,T); H^{s-1})` for all `H^s` data (It. 4) | disproved | `νΔu` is only in `H^{s-2}` at `t = 0` | paper |
| 10 | `Π_u` gives orthogonality to `ω`, or pointwise orthogonality (It. 4, 5) | disproved | it is an L² projection; helicity can be nonzero | paper |
| 11 | Axioms determine `B` uniquely (It. 5) | disproved | every `κ`, including 0, gives the same dynamics on `H` | Lean `Bform_energy_zero` |
| 12 | Kernel form equals the pointwise form (It. 5) | disproved | nonlocal against local | paper |

## D. Unsettled

- Global regularity of unmodified 3D Navier–Stokes.
- Form B itself.
- Jacobi identity for the tethered bracket (the It. 4 argument does not compute the cyclic sum).
- Mollifier commutator bounds "`O(ε^{1/2})` by global energy" (asserted, not shown).
- `M' ≤ CM² - κ'''M⁴` (not derived from the inequality for `S`).
- Euler and MHD extensions.
- Poincaré/Casimir/Wigner quantum extension (It. 5): no group action is constructed, and a symmetric `B` is not a curvature 2-form. The attachments `TETHER ROUTE.rtf` and `Grok Validation-proof.rtf` named by the log are not in this repository, so only what the log says about them was checked.

The log's "zero open issues" trackers (Iterations 4 and 5) do not survive rows 1 to 12.
