/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Semantics

/-!
# AxiomAudit

Prints the axioms of every theorem. `scripts/verify-lock.sh` rejects anything beyond
`propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms TetherStress.piU_self
#print axioms TetherStress.Bform_energy_zero
#print axioms TetherStress.degenerate_adds_no_damping
#print axioms TetherStress.Bform_symm
#print axioms TetherStress.symm_antisymm_eq_zero
#print axioms TetherStress.mem_span_of_piU_eq_zero
#print axioms TetherStress.degeneracy_fails_of_not_parallel
#print axioms TetherStress.beltrami_not_parallel
#print axioms TetherStress.beltrami_degeneracy_fails
#print axioms TetherStress.leray_divergence_free
#print axioms TetherStress.printed_leray_sign_fails
#print axioms TetherStress.pd_scale
#print axioms TetherStress.residual_scaling
#print axioms TetherStress.solution_scaling
#print axioms TetherStress.integral_norm_pow_scale
#print axioms TetherStress.energy_scaling
#print axioms TetherStress.vortB_scaling
#print axioms TetherStress.vortSup_scaling
#print axioms TetherStress.no_uniform_bound_of_gap
#print axioms TetherStress.m8_not_controlled_by_b
#print axioms TetherStress.iteration2_interpolation_fails
#print axioms TetherStress.iteration2_with_constant_fails
#print axioms TetherStress.iteration4_interpolation_fails
#print axioms TetherStress.printed_kappa_negative
#print axioms TetherStress.printed_kappa_bound_false
#print axioms TetherStress.formB_ceiling
#print axioms TetherStress.lyapunov_bound
#print axioms TetherStress.formB_global
#print axioms intended_correspondence
#print axioms formal_theorem
#print axioms paper_theorem

-- Theorems of the three settlements added on December 27, 2026.
#print axioms TetherStress.inner_coord
#print axioms TetherStress.norm_sq_coord
#print axioms TetherStress.piU_coord0
#print axioms TetherStress.piU_coord1
#print axioms TetherStress.Bcoeff_eq_Bpoly
#print axioms TetherStress.curl_s1
#print axioms TetherStress.curl_c1
#print axioms TetherStress.lie_s1_c1
#print axioms TetherStress.lie_comb
#print axioms TetherStress.intT3_of_z
#print axioms TetherStress.dot_comb
#print axioms TetherStress.fam_eq_comb
#print axioms TetherStress.int_comb
#print axioms TetherStress.Bintegral_eq_Bcoeff
#print axioms TetherStress.deriv_Bpoly_p
#print axioms TetherStress.deriv_Bpoly_q
#print axioms TetherStress.gradB_eq
#print axioms TetherStress.jacobiatorT_formula
#print axioms TetherStress.jacobiatorT_example
#print axioms TetherStress.jacobiatorT_kappa_zero
#print axioms TetherStress.jacobiatorT_counterexample
#print axioms TetherStress.jacobiatorT_counterexample_ne_zero
#print axioms TetherStress.jacobiatorT_counterexample_of_kappa_ne_zero
#print axioms TetherStress.tethered_jacobi_fails
#print axioms TetherStress.jacobiatorT_example_eq_zero_iff
#print axioms TetherStress.nestedT_eq_Bintegral
#print axioms TetherStress.jacobiator_integral_counterexample
#print axioms TetherStress.gradB_directional
#print axioms TetherStress.continuous_cos_mul
#print axioms TetherStress.continuous_sin_mul
#print axioms TetherStress.integral_cos_mul_symm
#print axioms TetherStress.integral_sin_mul_symm
#print axioms TetherStress.avgMollify_cos_mul
#print axioms TetherStress.avgMollify_sin_mul
#print axioms TetherStress.avgMollify_const
#print axioms TetherStress.avgMollify_add
#print axioms TetherStress.avgMollify_const_mul
#print axioms TetherStress.cos_mul_sq
#print axioms TetherStress.integral_cos_int_period
#print axioms TetherStress.energySq_cos_int
#print axioms TetherStress.energySq_sin_int_period
#print axioms TetherStress.modeEps_pos
#print axioms TetherStress.sin_modeEps
#print axioms TetherStress.sin_two_modeEps
#print axioms TetherStress.avgMollify_mode_eq_zero
#print axioms TetherStress.avgMollify_mode_sq
#print axioms TetherStress.reynolds_mode
#print axioms TetherStress.energySq_mode
#print axioms TetherStress.reynolds_commutator_not_O_sqrt_eps_of_energy
#print axioms TetherStress.transport_mode
#print axioms TetherStress.avgMollify_sin_mode_eq_zero
#print axioms TetherStress.deriv_sin_mode
#print axioms TetherStress.energySq_sin_mode
#print axioms TetherStress.transport_commutator_not_O_sqrt_eps_of_energy
#print axioms TetherStress.avgMollify_mode_scaled_sq
#print axioms TetherStress.avgMollify_mode_scaled_eq_zero
#print axioms TetherStress.reynolds_mode_scaled
#print axioms TetherStress.energySq_mode_scaled
#print axioms TetherStress.reynolds_eq_variance
#print axioms TetherStress.avgMollify_le_of_le
#print axioms TetherStress.avgMollify_nonneg
#print axioms TetherStress.reynolds_nonneg
#print axioms TetherStress.reynolds_le_of_oscillation
#print axioms TetherStress.reynolds_le_of_lipschitz
#print axioms TetherStress.reynolds_le_of_holderQuarter
#print axioms TetherStress.quadForm_sq_le_normSq_mul_frobSq
#print axioms TetherStress.abs_quadForm_le_normSq_mul_frobNorm
#print axioms TetherStress.lagrange_cross_identity_real
#print axioms TetherStress.cross_normSq_eq_of_dot_zero
#print axioms TetherStress.lagrange_cross_identity_complex
#print axioms TetherStress.integral_mul_le_sqrt_mul_sqrt
#print axioms TetherStress.stretching_integral_le
#print axioms TetherStress.stretching_integral_le_of_eq_L2
#print axioms TetherStress.prop1_enstrophy_deriv_nonpos
#print axioms TetherStress.prop1_enstrophy_nonincreasing
