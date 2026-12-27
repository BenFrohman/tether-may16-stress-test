/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# TetherStress.Degeneracy

The projected correction `B(F,G)` of the 5/16/26 log.
Degeneracy holds when the energy variation is `u` itself, adds nothing to the energy
evolution, and fails when the energy variation is a stream function not parallel to `u`.
-/

namespace TetherStress

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The log's projection `Π_u v = v - (⟨v,u⟩/‖u‖²) u`. -/
noncomputable def piU (u v : E) : E := v - (⟪v, u⟫ / ‖u‖ ^ 2) • u

/-- The log's correction with a constant weight: `B(a,b) = -κ ⟨Π_u a, Π_u b⟩`. -/
noncomputable def Bform (κ : ℝ) (u a b : E) : ℝ := -κ * ⟪piU u a, piU u b⟫

theorem piU_self (u : E) : piU u u = 0 := by
  by_cases h : u = 0
  · simp [piU, h]
  · have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
    simp [piU, hn]

/-- Degeneracy in velocity variables: if `δH/δ· = u` then `B(F,H) = 0`. -/
theorem Bform_energy_zero (κ : ℝ) (u a : E) : Bform κ u a u = 0 := by
  simp [Bform, piU_self]

/-- Zero damping: the tethered rate of any observable equals its classical rate. -/
theorem degenerate_adds_no_damping (κ classicalRate : ℝ) (u dF : E) :
    classicalRate + Bform κ u dF u = classicalRate := by
  rw [Bform_energy_zero, add_zero]

/-- The correction is symmetric in its two arguments. -/
theorem Bform_symm (κ : ℝ) (u a b : E) : Bform κ u a b = Bform κ u b a := by
  simp [Bform, real_inner_comm]

/-- A form that is both symmetric and antisymmetric vanishes. -/
theorem symm_antisymm_eq_zero {V : Type*} (B : V → V → ℝ)
    (hs : ∀ a b, B a b = B b a) (ha : ∀ a b, B a b = -B b a) (a b : V) : B a b = 0 := by
  have h1 := hs a b
  have h2 := ha a b
  linarith

/-- `Π_u v` vanishes only if `v` is a multiple of `u`. -/
theorem mem_span_of_piU_eq_zero (u v : E) (h : piU u v = 0) : ∃ c : ℝ, v = c • u :=
  ⟨⟪v, u⟫ / ‖u‖ ^ 2, sub_eq_zero.mp h⟩

/-- If the energy variation `ψ` is not a multiple of `u`, then `B(ψ,ψ) < 0` for `κ > 0`:
strict degeneracy fails. -/
theorem degeneracy_fails_of_not_parallel (κ : ℝ) (hκ : 0 < κ) (u ψ : E)
    (h : ∀ c : ℝ, ψ ≠ c • u) : Bform κ u ψ ψ < 0 := by
  have hne : piU u ψ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := mem_span_of_piU_eq_zero u ψ h0
    exact h c hc
  have hpos : 0 < ⟪piU u ψ, piU u ψ⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hne
    positivity
  unfold Bform
  nlinarith

/-- Coordinates of `u = u₁ + u₂` in two orthogonal Beltrami modes with curl eigenvalues 1, 2. -/
noncomputable def beltramiU : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Coordinates of the stream function `ψ = u₁ + u₂ / 2`, the variation `δH/δω`. -/
noncomputable def beltramiPsi : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 2]

theorem beltrami_not_parallel (c : ℝ) : beltramiPsi ≠ c • beltramiU := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [beltramiPsi, beltramiU] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- Explicit counterexample to `B(H,H) = 0` in vorticity variables. -/
theorem beltrami_degeneracy_fails (κ : ℝ) (hκ : 0 < κ) :
    Bform κ beltramiU beltramiPsi beltramiPsi < 0 :=
  degeneracy_fails_of_not_parallel κ hκ _ _ beltrami_not_parallel

/-- The Fourier symbol of the Leray projector. -/
noncomputable def leray (k v : E) : E := v - (⟪k, v⟫ / ‖k‖ ^ 2) • k

theorem leray_divergence_free (k v : E) (hk : k ≠ 0) : ⟪k, leray k v⟫ = 0 := by
  have hn : ‖k‖ ^ 2 ≠ 0 := by positivity
  unfold leray
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The sign printed in the log, `I - ∇(-Δ)⁻¹ div`, has symbol `v + (⟨k,v⟩/‖k‖²) k`,
whose divergence is twice that of `v`. -/
theorem printed_leray_sign_fails (k v : E) (hk : k ≠ 0) :
    ⟪k, v + (⟪k, v⟫ / ‖k‖ ^ 2) • k⟫ = 2 * ⟪k, v⟫ := by
  have hn : ‖k‖ ^ 2 ≠ 0 := by positivity
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

end TetherStress
