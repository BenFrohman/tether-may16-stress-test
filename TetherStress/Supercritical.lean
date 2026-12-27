/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# TetherStress.Supercritical

Change-of-variables scaling of the norms on `ℝ³` and the resulting obstructions:
energy is supercritical, `M⁸` is not controlled by `b = ∫|ω|⁴`, and the two
interpolation inequalities written in the log are false.
-/

namespace TetherStress

open MeasureTheory

abbrev R3 := Fin 3 → ℝ
/-- Field values, with the Euclidean norm. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- `∫ ‖c f(λx)‖ⁿ dx = |c|ⁿ λ⁻³ ∫ ‖f‖ⁿ` on `ℝ³`. -/
theorem integral_norm_pow_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R3 → F) (c l : ℝ) (hl : 0 < l) (n : ℕ) :
    ∫ x : R3, ‖c • f (l • x)‖ ^ n = |c| ^ n * (l ^ 3)⁻¹ * ∫ x : R3, ‖f x‖ ^ n := by
  have h1 : (fun x : R3 => ‖c • f (l • x)‖ ^ n) = fun x => |c| ^ n * ‖f (l • x)‖ ^ n := by
    funext x
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
  rw [h1, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y => ‖f y‖ ^ n) l (hR := hl.le),
    Module.finrank_fin_fun, smul_eq_mul, mul_assoc]

/-- Energy `∫|u|²`. -/
noncomputable def energy (u : R3 → V3) : ℝ := ∫ x, ‖u x‖ ^ 2
/-- The log's `b = ∫|ω|⁴`. -/
noncomputable def vortB (w : R3 → V3) : ℝ := ∫ x, ‖w x‖ ^ 4
/-- The log's `M = ‖ω‖_∞` (supremum form). -/
noncomputable def vortSup (w : R3 → V3) : ℝ := ⨆ x, ‖w x‖

def velScale (l : ℝ) (u : R3 → V3) : R3 → V3 := fun x => l • u (l • x)
def vortScale (l : ℝ) (w : R3 → V3) : R3 → V3 := fun x => l ^ 2 • w (l • x)

/-- Energy scales like `λ⁻¹`: it is supercritical in three dimensions. -/
theorem energy_scaling (u : R3 → V3) (l : ℝ) (hl : 0 < l) :
    energy (velScale l u) = l⁻¹ * energy u := by
  unfold energy velScale
  rw [integral_norm_pow_scale u l l hl 2, abs_of_pos hl]
  field_simp

theorem vortB_scaling (w : R3 → V3) (l : ℝ) (hl : 0 < l) :
    vortB (vortScale l w) = l ^ 5 * vortB w := by
  unfold vortB vortScale
  rw [integral_norm_pow_scale w (l ^ 2) l hl 4, abs_of_pos (by positivity)]
  field_simp

theorem vortSup_scaling (w : R3 → V3) (l : ℝ) (hl : 0 < l) :
    vortSup (vortScale l w) = l ^ 2 * vortSup w := by
  unfold vortSup vortScale
  have hs : Function.Surjective (fun x : R3 => l • x) := fun y =>
    ⟨l⁻¹ • y, by simp [smul_smul, hl.ne']⟩
  have h1 : (fun x : R3 => ‖l ^ 2 • w (l • x)‖) = fun x => l ^ 2 * ‖w (l • x)‖ := by
    funext x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg l)]
  rw [h1, ← Real.mul_iSup_of_nonneg (sq_nonneg l),
    Function.Surjective.iSup_comp hs (fun y => ‖w y‖)]

/-- A higher power of `λ` eventually beats any constant times a lower power. -/
theorem no_uniform_bound_of_gap (lo hi : ℕ) (hlt : lo < hi) (X Y : ℝ) (hX : 0 < X) (C : ℝ) : ∃ l : ℝ, 1 ≤ l ∧ C * (l ^ lo * Y) < l ^ hi * X := by
  set l := max 1 (C * Y / X + 1) with hl
  have h1 : 1 ≤ l := le_max_left _ _
  have h2 : C * Y / X + 1 ≤ l := le_max_right _ _
  have h3 : C * Y < l * X := by
    have : C * Y / X < l := by linarith
    exact (div_lt_iff₀ hX).mp this
  refine ⟨l, h1, ?_⟩
  have hlo : 0 < l ^ lo := pow_pos (by linarith) _
  have h4 : l ^ (lo + 1) ≤ l ^ hi := pow_le_pow_right₀ h1 hlt
  calc C * (l ^ lo * Y) = l ^ lo * (C * Y) := by ring
    _ < l ^ lo * (l * X) := mul_lt_mul_of_pos_left h3 hlo
    _ = l ^ (lo + 1) * X := by ring
    _ ≤ l ^ hi * X := mul_le_mul_of_nonneg_right h4 hX.le

/-- No constant bounds `M⁸` by `b` along the rescalings of a field with `M > 0`. -/
theorem m8_not_controlled_by_b (w : R3 → V3) (hM : 0 < vortSup w) (C : ℝ) :
    ∃ l : ℝ, 0 < l ∧ C * vortB (vortScale l w) < vortSup (vortScale l w) ^ 8 := by
  obtain ⟨l, hl1, h⟩ :=
    no_uniform_bound_of_gap 5 16 (by norm_num) (vortSup w ^ 8) (vortB w) (by positivity) C
  have hl : 0 < l := by linarith
  refine ⟨l, hl, ?_⟩
  rw [vortB_scaling w l hl, vortSup_scaling w l hl]
  calc C * (l ^ 5 * vortB w) < l ^ 16 * vortSup w ^ 8 := h
    _ = (l ^ 2 * vortSup w) ^ 8 := by ring

/-- Iteration 2's `M ≤ C b^{3/8} g^{1/2}` (`g = ‖∇ω‖₂`) has degree 2 on the right and degree 1
on the left under `ω ↦ aω`, so it fails for small amplitudes. -/
theorem iteration2_interpolation_fails (M b g C : ℝ) (hM : 0 < M) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    ∃ a : ℝ, 0 < a ∧ C * (a ^ 4 * b) ^ (3 / 8 : ℝ) * (a * g) ^ (1 / 2 : ℝ) < a * M := by
  set K := C * b ^ (3 / 8 : ℝ) * g ^ (1 / 2 : ℝ) with hK
  set a := M / (|K| + 1) with ha
  have hK1 : 0 < |K| + 1 := by positivity
  have hapos : 0 < a := div_pos hM hK1
  refine ⟨a, hapos, ?_⟩
  have e1 : (a ^ 4 * b) ^ (3 / 8 : ℝ) = a ^ (3 / 2 : ℝ) * b ^ (3 / 8 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hb, ← Real.rpow_natCast a 4, ← Real.rpow_mul hapos.le]
    norm_num
  have e2 : (a * g) ^ (1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) :=
    Real.mul_rpow hapos.le hg
  have e3 : a ^ (3 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a ^ 2 := by
    rw [← Real.rpow_add hapos, ← Real.rpow_natCast a 2]
    norm_num
  have e4 : C * (a ^ 4 * b) ^ (3 / 8 : ℝ) * (a * g) ^ (1 / 2 : ℝ) = a ^ 2 * K := by
    rw [e1, e2, hK, ← e3]; ring
  have h5 : a * (|K| + 1) = M := div_mul_cancel₀ M hK1.ne'
  have h6 : a * K < M := by
    have : a * K ≤ a * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hapos.le
    nlinarith
  rw [e4]
  nlinarith

/-- The same inequality with the added constant: under `ω ↦ λ ω(λx)` the left side is `λM`, the
first term is `K λ^{5/8}` and the constant `C'` is fixed, so it still fails. -/
theorem iteration2_with_constant_fails (M K C' : ℝ) (hM : 0 < M) :
    ∃ l : ℝ, 1 ≤ l ∧ K * l ^ (5 / 8 : ℝ) + C' < l * M := by
  have h : Filter.Tendsto (fun l : ℝ => K * l ^ (-(3 / 8) : ℝ) + C' * l ^ (-(1) : ℝ))
      Filter.atTop (nhds (K * 0 + C' * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3 / 8)).const_mul K).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).const_mul C')
  rw [mul_zero, mul_zero, add_zero] at h
  have ev := (h.eventually (gt_mem_nhds hM)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨l, hlt, h1⟩ := ev.exists
  have hl : 0 < l := by linarith
  refine ⟨l, h1, ?_⟩
  have e1 : l ^ (-(3 / 8) : ℝ) * l = l ^ (5 / 8 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]
    norm_num
  have e2 : l ^ (-(1) : ℝ) * l = 1 := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hl.ne']
  have h2 := mul_lt_mul_of_pos_right hlt hl
  rw [add_mul, mul_assoc, mul_assoc, e1, e2, mul_one] at h2
  linarith

/-- Iteration 4's `M ≤ C b^{3/16} g^{1/4} + L ‖f‖₂`: under `f(λx)` the left side is fixed while
the norms carry `λ^{-9/16}`, `λ^{-1/8}` and `λ^{-3/2}`, so it fails under concentration. -/
theorem iteration4_interpolation_fails (M X Z C L : ℝ) (hM : 0 < M) :
    ∃ l : ℝ, 1 ≤ l ∧
      C * (l ^ (-(9 / 16) : ℝ) * X) * (l ^ (-(1 / 8) : ℝ)) + L * (l ^ (-(3 / 2) : ℝ) * Z) < M := by
  have t : ∀ y : ℝ, 0 < y →
      Filter.Tendsto (fun l : ℝ => l ^ (-y)) Filter.atTop (nhds 0) := fun y hy =>
    tendsto_rpow_neg_atTop hy
  have h : Filter.Tendsto (fun l : ℝ =>
      C * (l ^ (-(9 / 16) : ℝ) * X) * (l ^ (-(1 / 8) : ℝ)) + L * (l ^ (-(3 / 2) : ℝ) * Z))
      Filter.atTop (nhds (C * (0 * X) * 0 + L * (0 * Z))) :=
    ((((t (9 / 16) (by norm_num)).mul_const X).const_mul C).mul (t (1 / 8) (by norm_num))).add
      (((t (3 / 2) (by norm_num)).mul_const Z).const_mul L)
  have h0 : C * (0 * X) * 0 + L * (0 * Z) = 0 := by ring
  rw [h0] at h
  have ev := (h.eventually (gt_mem_nhds hM)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨l, hlt, h1⟩ := ev.exists
  exact ⟨l, h1, hlt⟩

/-- The log sets `κ'' = κ/2 - 4 C` with `κ = C`. That number is negative. -/
theorem printed_kappa_negative (C : ℝ) (hC : 0 < C) : C / 2 - 4 * C < 0 := by linarith

/-- At the log's own value `C = 2.598`, the claim `κ'' ≥ 0.312` is false. -/
theorem printed_kappa_bound_false :
    ¬ (0.312 : ℝ) ≤ 2.598 / 2 - 4 * 2.598 := by norm_num

end TetherStress
