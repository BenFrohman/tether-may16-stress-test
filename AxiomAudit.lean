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
