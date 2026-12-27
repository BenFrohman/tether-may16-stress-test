/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# TetherStress.Prop1Tightened

Proposition 1 of `paper/main.tex` (modified damped Navier–Stokes, damping `-κ‖ω‖_∞ u`,
`κ ≥ 1`): the stretching bound `∫ ω · (ω · ∇) u ≤ M ‖ω‖₂²` with constant `1`.

No `L^∞` Calderón–Zygmund bound is used. The ingredients are
* the pointwise bound `|w · (A w)| ≤ ‖w‖² ‖A‖_F` (Cauchy–Schwarz on the nine entries),
* `‖ω(x)‖ ≤ M` together with `L²` Cauchy–Schwarz,
* the identity `‖∇u‖₂ = ‖ω‖₂` for divergence-free fields, whose Fourier-side content is
  Lagrange's identity `‖k × v‖² + (k · v)² = ‖k‖² ‖v‖²`.

Scope. The lemmas below are finite-dimensional algebra, integration on an arbitrary measure
space, and one-variable calculus. The passage from the PDE to the enstrophy inequality, the
identification of `A` with `∇u`, the Parseval step turning Lagrange's identity into
`‖∇u‖₂ = ‖ω‖₂`, and the continuation argument for global existence are hypotheses of the
final theorems, not proved here.
-/

namespace TetherStress

open MeasureTheory

/-! ### Pointwise bound -/

/-- Squared form of the pointwise bound: `(w · A w)² ≤ ‖w‖⁴ ‖A‖_F²`. -/
theorem quadForm_sq_le_normSq_mul_frobSq (w : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, w i * A i j * w j) ^ 2
      ≤ (∑ i, w i ^ 2) ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => w p.1 * w p.2) (fun p => A p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have e1 : (∑ i, ∑ j, w i * w j * A i j) = ∑ i, ∑ j, w i * A i j * w j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : (∑ i, ∑ j, (w i * w j) ^ 2) = (∑ i, w i ^ 2) ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  rw [e1, e2] at hcs
  exact hcs

/-- Pointwise bound `|w · (A w)| ≤ ‖w‖² ‖A‖_F`, with `‖A‖_F` the Frobenius norm. -/
theorem abs_quadForm_le_normSq_mul_frobNorm (w : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    |∑ i, ∑ j, w i * A i j * w j|
      ≤ (∑ i, w i ^ 2) * Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  have h := quadForm_sq_le_normSq_mul_frobSq w A
  have hF : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hw : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs : Real.sqrt (∑ i, ∑ j, A i j ^ 2) ^ 2 = ∑ i, ∑ j, A i j ^ 2 := Real.sq_sqrt hF
  have hrhs : 0 ≤ (∑ i, w i ^ 2) * Real.sqrt (∑ i, ∑ j, A i j ^ 2) :=
    mul_nonneg hw (Real.sqrt_nonneg _)
  have hsq : |∑ i, ∑ j, w i * A i j * w j| ^ 2
      ≤ ((∑ i, w i ^ 2) * Real.sqrt (∑ i, ∑ j, A i j ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, hs]
    exact h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hrhs two_ne_zero).mp hsq

/-! ### Lagrange identity (Fourier side of `‖∇u‖₂ = ‖ω‖₂`) -/

/-- Lagrange's identity in `ℝ³`: `‖k × v‖² + (k · v)² = ‖k‖² ‖v‖²`. -/
theorem lagrange_cross_identity_real (k v : Fin 3 → ℝ) :
    (k 1 * v 2 - k 2 * v 1) ^ 2 + (k 2 * v 0 - k 0 * v 2) ^ 2 + (k 0 * v 1 - k 1 * v 0) ^ 2
      + (k 0 * v 0 + k 1 * v 1 + k 2 * v 2) ^ 2
      = (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  ring

/-- If `k · v = 0` then `‖k × v‖² = ‖k‖² ‖v‖²`. Summed against the Fourier coefficients of a
divergence-free `u` (where `v = û(k)` and `k · û(k) = 0`), Parseval turns this into
`‖ω‖₂ = ‖∇u‖₂`. -/
theorem cross_normSq_eq_of_dot_zero (k v : Fin 3 → ℝ)
    (h : k 0 * v 0 + k 1 * v 1 + k 2 * v 2 = 0) :
    (k 1 * v 2 - k 2 * v 1) ^ 2 + (k 2 * v 0 - k 0 * v 2) ^ 2 + (k 0 * v 1 - k 1 * v 0) ^ 2
      = (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  have := lagrange_cross_identity_real k v
  rw [h] at this
  linarith

/-- Complex form of Lagrange's identity, for Fourier coefficients `v : Fin 3 → ℂ` and real
wave vectors `k`. -/
theorem lagrange_cross_identity_complex (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    Complex.normSq ((k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1)
      + Complex.normSq ((k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2)
      + Complex.normSq ((k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0)
      + Complex.normSq ((k 0 : ℂ) * v 0 + (k 1 : ℂ) * v 1 + (k 2 : ℂ) * v 2)
      = (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)
        * (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2)) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### `L²` Cauchy–Schwarz -/

/-- Cauchy–Schwarz for integrals, from `0 ≤ ∫ (c f - g)²` for every real `c`. -/
theorem integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hF : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hG : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hI : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x => mul_nonneg (hf x) (hg x)
  set I := ∫ x, f x * g x ∂μ with hIdef
  set F := ∫ x, f x ^ 2 ∂μ with hFdef
  set G := ∫ x, g x ^ 2 ∂μ with hGdef
  -- the quadratic `c ↦ c² F - 2 c I + G` is nonnegative
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * F - 2 * c * I + G := by
    intro c
    have hnn : 0 ≤ ∫ x, (c * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (c * f x - g x) ^ 2)
        = fun x => c ^ 2 * f x ^ 2 - 2 * c * (f x * g x) + g x ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x => c ^ 2 * f x ^ 2) μ := hf2.const_mul _
    have hi2 : Integrable (fun x => 2 * c * (f x * g x)) μ := hfg.const_mul _
    have hi12 : Integrable (fun x => c ^ 2 * f x ^ 2 - 2 * c * (f x * g x)) μ := hi1.sub hi2
    rw [hexp, integral_add hi12 hg2, integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul] at hnn
    exact hnn
  have key : I ^ 2 ≤ F * G := by
    by_cases hF0 : F = 0
    · -- `F = 0` forces `f = 0` a.e., hence `I = 0`
      have hae : (fun x => f x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf2).mp hF0
      have hprod : (fun x => f x * g x) =ᵐ[μ] 0 := by
        filter_upwards [hae] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        have : f x = 0 := pow_eq_zero_iff two_ne_zero |>.mp hx
        rw [this, zero_mul]
      have : I = 0 := by
        rw [hIdef, integral_congr_ae hprod]
        simp
      rw [this, hF0]
      simp
    · have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
      have h := hquad (I / F)
      have hFne : F ≠ 0 := hF0
      have e : (I / F) ^ 2 * F - 2 * (I / F) * I + G = G - I ^ 2 / F := by
        field_simp
        ring
      rw [e] at h
      have : I ^ 2 / F ≤ G := by linarith
      rwa [div_le_iff₀ hFpos, mul_comm] at this
  have h1 : I ≤ Real.sqrt (F * G) := (Real.le_sqrt hI (mul_nonneg hF hG)).mpr key
  rwa [Real.sqrt_mul hF] at h1

/-! ### Stretching integral -/

/-- The stretching integral is bounded by `M ‖ω‖₂ ‖A‖_{2,F}`. -/
theorem stretching_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ω : X → Fin 3 → ℝ) (A : X → Fin 3 → Fin 3 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hωM : ∀ x, Real.sqrt (∑ i, ω x i ^ 2) ≤ M)
    (hω : Integrable (fun x => ∑ i, ω x i ^ 2) μ)
    (hA : Integrable (fun x => ∑ i, ∑ j, A x i j ^ 2) μ)
    (hq : Integrable (fun x => ∑ i, ∑ j, ω x i * A x i j * ω x j) μ) :
    ∫ x, (∑ i, ∑ j, ω x i * A x i j * ω x j) ∂μ
      ≤ M * Real.sqrt (∫ x, (∑ i, ω x i ^ 2) ∂μ)
        * Real.sqrt (∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ) := by
  -- abbreviations
  let n : X → ℝ := fun x => ∑ i, ω x i ^ 2
  let r : X → ℝ := fun x => Real.sqrt (∑ i, ω x i ^ 2)
  let s : X → ℝ := fun x => Real.sqrt (∑ i, ∑ j, A x i j ^ 2)
  let q : X → ℝ := fun x => ∑ i, ∑ j, ω x i * A x i j * ω x j
  have hn0 : ∀ x, 0 ≤ n x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr0 : ∀ x, 0 ≤ r x := fun x => Real.sqrt_nonneg _
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.sqrt_nonneg _
  have hr2 : ∀ x, r x ^ 2 = n x := fun x => Real.sq_sqrt (hn0 x)
  have hs2 : ∀ x, s x ^ 2 = ∑ i, ∑ j, A x i j ^ 2 := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  -- pointwise |q| ≤ n * s
  have hpt : ∀ x, |q x| ≤ n x * s x := fun x => abs_quadForm_le_normSq_mul_frobNorm (ω x) (A x)
  -- n * s ≤ M * (r * s)
  have hpt2 : ∀ x, n x * s x ≤ M * (r x * s x) := by
    intro x
    have : n x = r x * r x := by rw [← hr2 x]; ring
    have h1 : r x * s x ≤ M * s x := mul_le_mul_of_nonneg_right (hωM x) (hs0 x)
    calc n x * s x = r x * (r x * s x) := by rw [this]; ring
      _ ≤ r x * (M * s x) := mul_le_mul_of_nonneg_left h1 (hr0 x)
      _ = M * (r x * s x) := by ring
  -- measurability
  have hr_meas : AEStronglyMeasurable r μ := Real.continuous_sqrt.comp_aestronglyMeasurable hω.aestronglyMeasurable
  have hs_meas : AEStronglyMeasurable s μ := Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable
  have hrs_meas : AEStronglyMeasurable (fun x => r x * s x) μ := hr_meas.mul hs_meas
  have hns_meas : AEStronglyMeasurable (fun x => n x * s x) μ :=
    hω.aestronglyMeasurable.mul hs_meas
  -- integrability of r * s by AM-GM
  have hrs_int : Integrable (fun x => r x * s x) μ := by
    refine Integrable.mono' ((hω.add hA).div_const 2) hrs_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0 x) (hs0 x))]
    show r x * s x ≤ (n x + ∑ i, ∑ j, A x i j ^ 2) / 2
    have := hr2 x
    have := hs2 x
    nlinarith [sq_nonneg (r x - s x)]
  have hns_int : Integrable (fun x => n x * s x) μ := by
    refine Integrable.mono' (hrs_int.const_mul M) hns_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn0 x) (hs0 x))]
    exact hpt2 x
  have h1 : ∫ x, q x ∂μ ≤ ∫ x, n x * s x ∂μ :=
    integral_mono hq hns_int fun x => le_trans (le_abs_self _) (hpt x)
  have h2 : ∫ x, n x * s x ∂μ ≤ ∫ x, M * (r x * s x) ∂μ :=
    integral_mono hns_int (hrs_int.const_mul M) hpt2
  rw [integral_const_mul] at h2
  have hr2i : Integrable (fun x => r x ^ 2) μ := by
    simpa only [hr2] using hω
  have hs2i : Integrable (fun x => s x ^ 2) μ := by
    simpa only [hs2] using hA
  have hcs := integral_mul_le_sqrt_mul_sqrt hr0 hs0 hr2i hs2i hrs_int
  have e1 : ∫ x, r x ^ 2 ∂μ = ∫ x, n x ∂μ := by simp only [hr2]
  have e2 : ∫ x, s x ^ 2 ∂μ = ∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ := by simp only [hs2]
  rw [e1, e2] at hcs
  calc ∫ x, q x ∂μ ≤ M * ∫ x, r x * s x ∂μ := le_trans h1 h2
    _ ≤ M * (Real.sqrt (∫ x, n x ∂μ) * Real.sqrt (∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ)) :=
        mul_le_mul_of_nonneg_left hcs hM
    _ = M * Real.sqrt (∫ x, (∑ i, ω x i ^ 2) ∂μ)
        * Real.sqrt (∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ) := by ring

/-- If `∫ ‖A‖_F² = ∫ ‖ω‖²` (as for `A = ∇u` with `u` divergence-free), the stretching
integral is at most `M ∫ ‖ω‖²`. -/
theorem stretching_integral_le_of_eq_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ω : X → Fin 3 → ℝ) (A : X → Fin 3 → Fin 3 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hωM : ∀ x, Real.sqrt (∑ i, ω x i ^ 2) ≤ M)
    (hω : Integrable (fun x => ∑ i, ω x i ^ 2) μ)
    (hA : Integrable (fun x => ∑ i, ∑ j, A x i j ^ 2) μ)
    (hq : Integrable (fun x => ∑ i, ∑ j, ω x i * A x i j * ω x j) μ)
    (heq : ∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ = ∫ x, (∑ i, ω x i ^ 2) ∂μ) :
    ∫ x, (∑ i, ∑ j, ω x i * A x i j * ω x j) ∂μ ≤ M * ∫ x, (∑ i, ω x i ^ 2) ∂μ := by
  have h := stretching_integral_le ω A M hM hωM hω hA hq
  rw [heq] at h
  have hE : 0 ≤ ∫ x, (∑ i, ω x i ^ 2) ∂μ :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [mul_assoc, Real.mul_self_sqrt hE] at h
  exact h

/-! ### Enstrophy -/

/-- If `(1/2) E' ≤ M E - ν D - κ M E` with `ν ≥ 0`, `κ ≥ 1`, `M, E, D ≥ 0`, then `E' ≤ 0`. -/
theorem prop1_enstrophy_deriv_nonpos (E : ℝ → ℝ) (M D : ℝ → ℝ) (ν κ t : ℝ)
    (hν : 0 ≤ ν) (hκ : 1 ≤ κ) (hM : 0 ≤ M t) (hE : 0 ≤ E t) (hD : 0 ≤ D t)
    (hineq : (1 / 2) * deriv E t ≤ M t * E t - ν * D t - κ * M t * E t) :
    deriv E t ≤ 0 := by
  have h1 : (1 - κ) * (M t * E t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hM hE)
  have h2 : 0 ≤ ν * D t := mul_nonneg hν hD
  nlinarith

/-- Under the enstrophy inequality at every nonnegative time, with `E` differentiable,
`E t ≤ E 0` for all `t ≥ 0`. -/
theorem prop1_enstrophy_nonincreasing (E : ℝ → ℝ) (M D : ℝ → ℝ) (ν κ : ℝ)
    (hν : 0 ≤ ν) (hκ : 1 ≤ κ) (hEd : Differentiable ℝ E)
    (hM : ∀ t, 0 ≤ t → 0 ≤ M t) (hE : ∀ t, 0 ≤ t → 0 ≤ E t) (hD : ∀ t, 0 ≤ t → 0 ≤ D t)
    (hineq : ∀ t, 0 ≤ t →
      (1 / 2) * deriv E t ≤ M t * E t - ν * D t - κ * M t * E t) :
    ∀ t, 0 ≤ t → E t ≤ E 0 := by
  have anti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hEd.continuous.continuousOn
    · exact hEd.differentiableOn
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      exact prop1_enstrophy_deriv_nonpos E M D ν κ s hν hκ (hM s hs0) (hE s hs0) (hD s hs0)
        (hineq s hs0)
  intro t ht
  exact anti (Set.mem_Ici.mpr le_rfl) ht ht

end TetherStress
