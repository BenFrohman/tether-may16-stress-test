/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# TetherStress.Scaling

The exact Navier–Stokes scaling `u_λ(x,t) = λ u(λx, λ²t)`, `p_λ(x,t) = λ² p(λx, λ²t)`,
as a pointwise identity for the residual, with and without a `m(t) u` damping term.
-/

namespace TetherStress

abbrev Pt := Fin 3 → ℝ

/-- Spatial partial derivative in direction `j`. -/
noncomputable def pd (j : Fin 3) (f : Pt → ℝ) (x : Pt) : ℝ := fderiv ℝ f x (Pi.single j 1)

/-- Component `i` of `∂ₜu + (u·∇)u + ∇p - νΔu + m(t)u`. With `m = 0` this is Navier–Stokes. -/
noncomputable def residual (ν : ℝ) (m : ℝ → ℝ) (u : ℝ → Pt → Pt) (p : ℝ → Pt → ℝ)
    (i : Fin 3) (t : ℝ) (x : Pt) : ℝ :=
  deriv (fun s => u s x i) t
    + (∑ j, u t x j * pd j (fun y => u t y i) x)
    + pd i (p t) x
    - ν * (∑ j, pd j (pd j (fun y => u t y i)) x)
    + m t * u t x i

def scaleU (l : ℝ) (u : ℝ → Pt → Pt) : ℝ → Pt → Pt :=
  fun t x i => l * u (l ^ 2 * t) (l • x) i

def scaleP (l : ℝ) (p : ℝ → Pt → ℝ) : ℝ → Pt → ℝ :=
  fun t x => l ^ 2 * p (l ^ 2 * t) (l • x)

def scaleM (l : ℝ) (m : ℝ → ℝ) : ℝ → ℝ := fun t => l ^ 2 * m (l ^ 2 * t)

theorem pd_scale (j : Fin 3) (c l : ℝ) (f : Pt → ℝ) (x : Pt) :
    pd j (fun y => c * f (l • y)) x = c * l * pd j f (l • x) := by
  have h1 : (fun y => c * f (l • y)) = c • (fun y => f (l • y)) := by
    funext y; simp
  unfold pd
  rw [h1, fderiv_const_smul_of_field, Pi.smul_apply, fderiv_comp_smul]
  simp [mul_assoc]

/-- Exact scaling: the residual of the rescaled fields is `λ³` times the original residual. -/
theorem residual_scaling (ν l : ℝ) (m : ℝ → ℝ) (u : ℝ → Pt → Pt) (p : ℝ → Pt → ℝ)
    (i : Fin 3) (t : ℝ) (x : Pt) :
    residual ν (scaleM l m) (scaleU l u) (scaleP l p) i t x
      = l ^ 3 * residual ν m u p i (l ^ 2 * t) (l • x) := by
  have ht : deriv (fun s => scaleU l u s x i) t
      = l ^ 3 * deriv (fun s => u s (l • x) i) (l ^ 2 * t) := by
    unfold scaleU
    rw [deriv_const_mul_field, deriv_comp_mul_left (l ^ 2) (fun s => u s (l • x) i) t,
      smul_eq_mul]
    ring
  have h1 : ∀ j k : Fin 3, pd j (fun y => scaleU l u t y k) x
      = l * l * pd j (fun y => u (l ^ 2 * t) y k) (l • x) := fun j k =>
    pd_scale j l l (fun y => u (l ^ 2 * t) y k) x
  have h2 : ∀ j : Fin 3, pd j (pd j (fun y => scaleU l u t y i)) x
      = l * l * l * pd j (pd j (fun y => u (l ^ 2 * t) y i)) (l • x) := by
    intro j
    have : pd j (fun y => scaleU l u t y i)
        = fun z => l * l * pd j (fun y => u (l ^ 2 * t) y i) (l • z) := by
      funext z
      exact pd_scale j l l (fun y => u (l ^ 2 * t) y i) z
    rw [this, pd_scale]
  have hp : pd i (scaleP l p t) x = l ^ 2 * l * pd i (p (l ^ 2 * t)) (l • x) :=
    pd_scale i (l ^ 2) l (p (l ^ 2 * t)) x
  unfold residual
  rw [ht, hp]
  simp only [h1, h2, Fin.sum_univ_three]
  simp only [scaleU, scaleM]
  ring

/-- Solutions are carried to solutions. -/
theorem solution_scaling (ν l : ℝ) (m : ℝ → ℝ) (u : ℝ → Pt → Pt) (p : ℝ → Pt → ℝ)
    (h : ∀ i t x, residual ν m u p i t x = 0) :
    ∀ i t x, residual ν (scaleM l m) (scaleU l u) (scaleP l p) i t x = 0 := by
  intro i t x
  rw [residual_scaling, h, mul_zero]

end TetherStress
