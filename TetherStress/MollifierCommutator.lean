/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# TetherStress.MollifierCommutator

Track 3 of the stress test: the unsettled item
"Mollifier commutator bounds `O(ε^{1/2})` by global energy" (`STRESS_TEST_AUDIT.md`, section D).

Source of the claim: `archive/2026-05-16-edits.md`, Iteration 2 tracker,
"ID 13 (Mollification commutator estimates): MAJOR – RESOLVED (commutators O(ε^{1/2})
bounded by global energy; absorbed for small ε)". Neither the log nor `paper/main.tex`
writes the commutator, the norm, or the meaning of "global energy". The mollified
stretching term in the log is `[(ω·∇)u]_ε`, so the commutators that arise are of
transport type `J_ε(b ∂v) - b ∂(J_ε v)` and of quadratic (Reynolds-stress) type
`J_ε(uv) - (J_ε u)(J_ε v)`. Both are treated here.

Setting: 2π-periodic scalar fields on the line (the circle; fields on `𝕋³` that depend on
one coordinate reduce to this), with the symmetric averaging mollifier
`J_ε f(x) = (1/(2ε)) ∫_{x-ε}^{x+ε} f`. "Global energy" is read as the squared `L²` norm
on one period, `∫₀^{2π} u²`, which the energy identity bounds by its initial value.

Verdict formalized below:
* `reynolds_commutator_not_O_sqrt_eps_of_energy` and
  `transport_commutator_not_O_sqrt_eps_of_energy`: disproved from `L²` energy alone. The
  modes `cos (n x)` have energy `π` for every `n`, while at `ε = π/n` the Reynolds
  commutator equals `1/2` and the transport commutator equals `n/2 = π/(2ε)`.
* `energySq_mode_scaled`: the same modes rescaled to `H¹` size, `(1/n) cos (n x)`, have
  Reynolds commutator `1/(2n²) = ε²/(2π²)`, so `H¹` control is compatible with the bound.
* `reynolds_le_of_lipschitz`: if `u` is `K`-Lipschitz then the Reynolds commutator is at
  most `K² ε²` (hence `O(ε)` and `O(ε^{1/2})`).
* `reynolds_le_of_holderQuarter`: if `|u x - u y| ≤ K |x - y|^{1/4}` then it is at most
  `K² ε^{1/2}`.
-/

namespace TetherStress

open Real intervalIntegral MeasureTheory Set

/-- The symmetric averaging mollifier `J_ε f(x) = (1/(2ε)) ∫_{x-ε}^{x+ε} f`. -/
noncomputable def avgMollify (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * ε)⁻¹ * ∫ t in (x - ε)..(x + ε), f t

/-- Quadratic (Reynolds-stress) mollifier commutator `J_ε(u²) - (J_ε u)²`. -/
noncomputable def reynoldsCommutator (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  avgMollify ε (fun t => u t ^ 2) x - avgMollify ε u x ^ 2

/-- Transport mollifier commutator `J_ε(b v') - b (J_ε v)'`, written with explicit
derivatives `dv` of `v` and `dm` of `J_ε v`. -/
noncomputable def transportCommutator (ε : ℝ) (b dv dm : ℝ → ℝ) (x : ℝ) : ℝ :=
  avgMollify ε (fun t => b t * dv t) x - b x * dm x

/-- Squared `L²` norm on one period (the global energy of a scalar field). -/
noncomputable def energySq (u : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..(2 * π), u t ^ 2

/-! ### Elementary integral computations -/

theorem continuous_cos_mul (k : ℝ) : Continuous fun t : ℝ => cos (k * t) := by fun_prop

theorem continuous_sin_mul (k : ℝ) : Continuous fun t : ℝ => sin (k * t) := by fun_prop

/-- `∫_{x-ε}^{x+ε} cos (k t) dt = 2 cos (k x) sin (k ε) / k`. -/
theorem integral_cos_mul_symm (k : ℝ) (hk : k ≠ 0) (ε x : ℝ) :
    ∫ t in (x - ε)..(x + ε), cos (k * t) = 2 * cos (k * x) * sin (k * ε) / k := by
  rw [integral_comp_mul_left (fun t => cos t) hk]
  simp only [integral_cos, smul_eq_mul]
  have e1 : k * (x + ε) = k * x + k * ε := by ring
  have e2 : k * (x - ε) = k * x - k * ε := by ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- `∫_{x-ε}^{x+ε} sin (k t) dt = 2 sin (k x) sin (k ε) / k`. -/
theorem integral_sin_mul_symm (k : ℝ) (hk : k ≠ 0) (ε x : ℝ) :
    ∫ t in (x - ε)..(x + ε), sin (k * t) = 2 * sin (k * x) * sin (k * ε) / k := by
  rw [integral_comp_mul_left (fun t => sin t) hk]
  simp only [integral_sin, smul_eq_mul]
  have e1 : k * (x + ε) = k * x + k * ε := by ring
  have e2 : k * (x - ε) = k * x - k * ε := by ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]
  field_simp
  ring

theorem avgMollify_cos_mul (k : ℝ) (hk : k ≠ 0) (ε : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    avgMollify ε (fun t => cos (k * t)) x = sin (k * ε) / (k * ε) * cos (k * x) := by
  unfold avgMollify
  rw [integral_cos_mul_symm k hk]
  field_simp

theorem avgMollify_sin_mul (k : ℝ) (hk : k ≠ 0) (ε : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    avgMollify ε (fun t => sin (k * t)) x = sin (k * ε) / (k * ε) * sin (k * x) := by
  unfold avgMollify
  rw [integral_sin_mul_symm k hk]
  field_simp

theorem avgMollify_const (ε : ℝ) (hε : ε ≠ 0) (c x : ℝ) :
    avgMollify ε (fun _ => c) x = c := by
  unfold avgMollify
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem avgMollify_add (ε : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    avgMollify ε (fun t => f t + g t) x = avgMollify ε f x + avgMollify ε g x := by
  unfold avgMollify
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem avgMollify_const_mul (ε : ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    avgMollify ε (fun t => c * f t) x = c * avgMollify ε f x := by
  unfold avgMollify
  rw [intervalIntegral.integral_const_mul]
  ring

/-- `cos (k t)² = 1/2 + (1/2) cos (2 k t)`. -/
theorem cos_mul_sq (k t : ℝ) : cos (k * t) ^ 2 = 1 / 2 + 1 / 2 * cos (2 * k * t) := by
  have h1 := Real.sin_sq_add_cos_sq (k * t)
  have h2 := Real.cos_two_mul (k * t)
  rw [show 2 * k * t = 2 * (k * t) by ring, h2]
  linarith

/-- `∫₀^{2π} cos (k t) dt = 0` for a nonzero integer frequency `k`. -/
theorem integral_cos_int_period (k : ℤ) (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * π), cos ((k : ℝ) * t) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [integral_comp_mul_left (fun t => cos t) hk', integral_cos]
  have h1 : sin ((k : ℝ) * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
    exact_mod_cast Real.sin_int_mul_pi (2 * k)
  have h0 : (k : ℝ) * 0 = 0 := by ring
  rw [h0, h1, Real.sin_zero]
  simp

/-- The energy `∫₀^{2π} cos (k t)² dt = π` for every nonzero integer frequency `k`. -/
theorem energySq_cos_int (k : ℤ) (hk : k ≠ 0) :
    energySq (fun t => cos (k * t)) = π := by
  unfold energySq
  have hfun : (fun t : ℝ => cos ((k : ℝ) * t) ^ 2) =
      fun t : ℝ => 1 / 2 + 1 / 2 * cos (((2 * k : ℤ) : ℝ) * t) := by
    funext t
    rw [cos_mul_sq]
    push_cast
    ring_nf
  rw [hfun]
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_const
    ((continuous_const.mul (continuous_cos_mul _)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_int_period (2 * k) (mul_ne_zero two_ne_zero hk)]
  simp
  ring

/-- The energy `∫₀^{2π} sin (k t)² dt = π` for every nonzero integer frequency `k`. -/
theorem energySq_sin_int_period (k : ℤ) (hk : k ≠ 0) :
    energySq (fun t => sin (k * t)) = π := by
  unfold energySq
  have hfun : (fun t : ℝ => sin ((k : ℝ) * t) ^ 2) =
      fun t : ℝ => 1 / 2 + -(1 / 2) * cos (((2 * k : ℤ) : ℝ) * t) := by
    funext t
    have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * t)
    have h2 := Real.cos_two_mul ((k : ℝ) * t)
    push_cast
    rw [show 2 * (k : ℝ) * t = 2 * ((k : ℝ) * t) by ring, h2]
    linarith
  rw [hfun]
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_const
    ((continuous_const.mul (continuous_cos_mul _)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_int_period (2 * k) (mul_ne_zero two_ne_zero hk)]
  simp
  ring

/-! ### The high-frequency modes at scale `ε = π / n` -/

/-- Frequency `n ≥ 1`, mollifier width `ε = π / n`. -/
noncomputable def modeEps (n : ℕ) : ℝ := π / n

theorem modeEps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < modeEps n := by
  unfold modeEps
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem sin_modeEps {n : ℕ} (hn : 1 ≤ n) : sin ((n : ℝ) * modeEps n) = 0 := by
  unfold modeEps
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_div_cancel₀ _ this]
  exact Real.sin_pi

theorem sin_two_modeEps {n : ℕ} (hn : 1 ≤ n) : sin (2 * (n : ℝ) * modeEps n) = 0 := by
  unfold modeEps
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show 2 * (n : ℝ) * (π / n) = ((2 : ℤ) : ℝ) * π by field_simp; push_cast; ring]
  exact_mod_cast Real.sin_int_mul_pi 2

/-- `J_ε (cos (n ·)) = 0` at `ε = π / n`. -/
theorem avgMollify_mode_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    avgMollify (modeEps n) (fun t => cos ((n : ℝ) * t)) x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [avgMollify_cos_mul _ hn0 _ (modeEps_pos hn).ne', sin_modeEps hn]
  simp

/-- `J_ε (cos (n ·)²) = 1/2` at `ε = π / n`. -/
theorem avgMollify_mode_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    avgMollify (modeEps n) (fun t => cos ((n : ℝ) * t) ^ 2) x = 1 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfun : (fun t : ℝ => cos ((n : ℝ) * t) ^ 2) =
      fun t : ℝ => 1 / 2 + 1 / 2 * cos ((2 * (n : ℝ)) * t) := by
    funext t; exact cos_mul_sq n t
  rw [hfun, avgMollify_add _ continuous_const (continuous_const.mul (continuous_cos_mul _)),
    avgMollify_const _ (modeEps_pos hn).ne', avgMollify_const_mul,
    avgMollify_cos_mul _ (mul_ne_zero two_ne_zero hn0) _ (modeEps_pos hn).ne',
    sin_two_modeEps hn]
  simp

/-- The Reynolds commutator of `cos (n ·)` equals `1/2` at `ε = π / n`, at every point. -/
theorem reynolds_mode {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    reynoldsCommutator (modeEps n) (fun t => cos ((n : ℝ) * t)) x = 1 / 2 := by
  unfold reynoldsCommutator
  rw [avgMollify_mode_sq hn, avgMollify_mode_eq_zero hn]
  norm_num

theorem energySq_mode {n : ℕ} (hn : 1 ≤ n) :
    energySq (fun t => cos ((n : ℝ) * t)) = π := by
  have := energySq_cos_int n (by exact_mod_cast (show n ≠ 0 by omega))
  simpa using this

/-! ### Disproof from `L²` energy alone -/

/-- **Reynolds-stress commutator, disproved from global `L²` energy.**
For every constant `C` and every energy level `E ≥ π` there are a smooth 2π-periodic field
`u` with energy `∫₀^{2π} u² ≤ E` and a width `ε ∈ (0, 1]` such that the Reynolds
commutator `J_ε(u²) - (J_ε u)²` exceeds `C ε^{1/2}` everywhere. Witness: `u = cos (n ·)`,
`ε = π / n`, with `n` large. -/
theorem reynolds_commutator_not_O_sqrt_eps_of_energy (C E : ℝ) (hE : π ≤ E) :
    ∃ (u : ℝ → ℝ) (ε : ℝ),
      (ContDiff ℝ ⊤ u ∧ Function.Periodic u (2 * π) ∧ 0 < ε ∧ ε ≤ 1 ∧
        energySq u ≤ E ∧ ∀ x, C * sqrt ε < reynoldsCommutator ε u x) := by
  -- choose n large enough that π / n ≤ 1 and C * sqrt (π / n) < 1/2
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (4 * C ^ 2 * π))
  have hn3 : (4 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by linarith
  refine ⟨fun t => cos ((n : ℝ) * t), modeEps n, ?_, ?_, modeEps_pos hn1, ?_, ?_, ?_⟩
  · exact (contDiff_cos).comp (contDiff_const.mul contDiff_id)
  · intro t
    show cos ((n : ℝ) * (t + 2 * π)) = cos ((n : ℝ) * t)
    rw [mul_add]
    exact Real.cos_add_nat_mul_two_pi _ n
  · unfold modeEps
    rw [div_le_one hnpos]
    linarith [Real.pi_le_four, hn3]
  · rw [energySq_mode hn1]; exact hE
  · intro x
    rw [reynolds_mode hn1]
    -- C * sqrt (π / n) < 1/2
    have hbig : 4 * C ^ 2 * π < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hεpos := modeEps_pos hn1
    by_cases hC : C ≤ 0
    · have : C * sqrt (modeEps n) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC (sqrt_nonneg _)
      linarith
    · push_neg at hC
      have hsq : (C * sqrt (modeEps n)) ^ 2 < (1 / 2) ^ 2 := by
        rw [mul_pow, sq_sqrt hεpos.le]
        unfold modeEps
        rw [mul_div_assoc']
        rw [div_lt_iff₀ hnpos]
        nlinarith
      have h1 : 0 ≤ C * sqrt (modeEps n) := by positivity
      nlinarith

/-- **Transport commutator, disproved from global `L²` energy.**
With `b = cos (n ·)` and `v = sin (n ·)`, both of energy `π`, at `ε = π / n` the
commutator `J_ε(b v') - b (J_ε v)'` equals `n / 2 = π / (2ε)` everywhere. -/
theorem transport_mode {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    transportCommutator (modeEps n) (fun t => cos ((n : ℝ) * t))
      (fun t => (n : ℝ) * cos ((n : ℝ) * t)) (fun _ => 0) x = n / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold transportCommutator
  have hfun : (fun t : ℝ => cos ((n : ℝ) * t) * ((n : ℝ) * cos ((n : ℝ) * t))) =
      fun t : ℝ => (n : ℝ) * (1 / 2) + (n : ℝ) * (1 / 2) * cos ((2 * (n : ℝ)) * t) := by
    funext t
    have := cos_mul_sq (n : ℝ) t
    linear_combination (n : ℝ) * this
  rw [hfun, avgMollify_add _ continuous_const (continuous_const.mul (continuous_cos_mul _)),
    avgMollify_const _ (modeEps_pos hn).ne', avgMollify_const_mul,
    avgMollify_cos_mul _ (mul_ne_zero two_ne_zero hn0) _ (modeEps_pos hn).ne',
    sin_two_modeEps hn]
  simp
  ring

/-- The zero function is the derivative of `J_ε (sin (n ·))` at `ε = π / n`, since
`J_ε (sin (n ·)) = 0`. -/
theorem avgMollify_sin_mode_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    avgMollify (modeEps n) (fun t => sin ((n : ℝ) * t)) x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [avgMollify_sin_mul _ hn0 _ (modeEps_pos hn).ne', sin_modeEps hn]
  simp

theorem deriv_sin_mode (n : ℕ) (t : ℝ) :
    deriv (fun t => sin ((n : ℝ) * t)) t = (n : ℝ) * cos ((n : ℝ) * t) := by
  have h : HasDerivAt (fun t => sin ((n : ℝ) * t)) (cos ((n : ℝ) * t) * n) t := by
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sin
  rw [h.deriv]; ring

theorem energySq_sin_mode {n : ℕ} (hn : 1 ≤ n) :
    energySq (fun t => sin ((n : ℝ) * t)) = π := by
  have := energySq_sin_int_period n (by exact_mod_cast (show n ≠ 0 by omega))
  simpa using this

/-- **Transport commutator, disproved from global `L²` energy (statement).**
For every `C` and every `E ≥ π` there are smooth 2π-periodic `b`, `v` of energy at most
`E` and `ε ∈ (0, 1]` such that `J_ε(b v') - b (J_ε v)'` exceeds `C ε^{1/2}` everywhere,
where the derivative of `J_ε v` is the derivative of the zero function. -/
theorem transport_commutator_not_O_sqrt_eps_of_energy (C E : ℝ) (hE : π ≤ E) :
    ∃ (b v : ℝ → ℝ) (ε : ℝ),
      ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ v ∧ Function.Periodic b (2 * π) ∧
        Function.Periodic v (2 * π) ∧ 0 < ε ∧ ε ≤ 1 ∧ energySq b ≤ E ∧ energySq v ≤ E ∧
        (∀ x, HasDerivAt (avgMollify ε v) 0 x) ∧
        ∀ x, C * sqrt ε <
          transportCommutator ε b (deriv v) (deriv (avgMollify ε v)) x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (4 * C ^ 2 * π))
  have hn3 : (4 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by linarith
  have hεpos := modeEps_pos hn1
  have hzero : avgMollify (modeEps n) (fun t => sin ((n : ℝ) * t)) = fun _ => 0 := by
    funext x; exact avgMollify_sin_mode_eq_zero hn1 x
  refine ⟨fun t => cos ((n : ℝ) * t), fun t => sin ((n : ℝ) * t), modeEps n,
    (contDiff_cos).comp (contDiff_const.mul contDiff_id),
    (contDiff_sin).comp (contDiff_const.mul contDiff_id), ?_, ?_, hεpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    show cos ((n : ℝ) * (t + 2 * π)) = cos ((n : ℝ) * t)
    rw [mul_add]
    exact Real.cos_add_nat_mul_two_pi _ n
  · intro t
    show sin ((n : ℝ) * (t + 2 * π)) = sin ((n : ℝ) * t)
    rw [mul_add]
    exact Real.sin_add_nat_mul_two_pi _ n
  · unfold modeEps
    rw [div_le_one hnpos]
    linarith [Real.pi_le_four, hn3]
  · rw [energySq_mode hn1]; exact hE
  · rw [energySq_sin_mode hn1]; exact hE
  · intro x
    rw [hzero]
    exact hasDerivAt_const x 0
  · intro x
    rw [hzero]
    have hd : deriv (fun t => sin ((n : ℝ) * t)) = fun t => (n : ℝ) * cos ((n : ℝ) * t) := by
      funext t; exact deriv_sin_mode n t
    have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      funext t; exact deriv_const t 0
    rw [hd, hd0, transport_mode hn1]
    have hbig : 4 * C ^ 2 * π < n := lt_of_le_of_lt (le_max_right _ _) hn
    -- C * sqrt ε < 1/2 ≤ n / 2
    have hhalf : C * sqrt (modeEps n) < 1 / 2 := by
      by_cases hC : C ≤ 0
      · have : C * sqrt (modeEps n) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC (sqrt_nonneg _)
        linarith
      · push_neg at hC
        have hsq : (C * sqrt (modeEps n)) ^ 2 < (1 / 2) ^ 2 := by
          rw [mul_pow, sq_sqrt hεpos.le]
          unfold modeEps
          rw [mul_div_assoc', div_lt_iff₀ hnpos]
          nlinarith
        have h1 : 0 ≤ C * sqrt (modeEps n) := by positivity
        nlinarith
    linarith

/-! ### The same modes at `H¹` size -/

theorem avgMollify_mode_scaled_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    avgMollify (modeEps n) (fun t => ((n : ℝ)⁻¹ * cos ((n : ℝ) * t)) ^ 2) x =
      (n : ℝ)⁻¹ ^ 2 * (1 / 2) := by
  have hfun : (fun t : ℝ => ((n : ℝ)⁻¹ * cos ((n : ℝ) * t)) ^ 2) =
      fun t : ℝ => (n : ℝ)⁻¹ ^ 2 * cos ((n : ℝ) * t) ^ 2 := by
    funext t; ring
  rw [hfun, avgMollify_const_mul, avgMollify_mode_sq hn]

theorem avgMollify_mode_scaled_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    avgMollify (modeEps n) (fun t => (n : ℝ)⁻¹ * cos ((n : ℝ) * t)) x = 0 := by
  rw [avgMollify_const_mul, avgMollify_mode_eq_zero hn, mul_zero]

/-- Scaled modes `(1/n) cos (n ·)`: the Reynolds commutator is `1/(2n²) = ε²/(2π²)`,
which is `O(ε²)`. Their derivative has `L²` norm of order one, so a uniform `H¹` bound
is compatible with an `O(ε^{1/2})` commutator, unlike the `L²` bound. -/
theorem reynolds_mode_scaled {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    reynoldsCommutator (modeEps n) (fun t => (n : ℝ)⁻¹ * cos ((n : ℝ) * t)) x =
      1 / (2 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold reynoldsCommutator
  rw [avgMollify_mode_scaled_sq hn, avgMollify_mode_scaled_eq_zero hn]
  field_simp
  ring

theorem energySq_mode_scaled {n : ℕ} (hn : 1 ≤ n) :
    energySq (fun t => (n : ℝ)⁻¹ * cos ((n : ℝ) * t)) = π / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold energySq
  have hfun : (fun t : ℝ => ((n : ℝ)⁻¹ * cos ((n : ℝ) * t)) ^ 2) =
      fun t : ℝ => (n : ℝ)⁻¹ ^ 2 * cos ((n : ℝ) * t) ^ 2 := by
    funext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have := energySq_mode hn
  unfold energySq at this
  rw [this]
  field_simp

/-! ### Positive bounds under regularity -/

/-- The Reynolds commutator is the mollified variance:
`J_ε(u²)(x) - (J_ε u(x))² = J_ε((u - J_ε u(x))²)(x)`. -/
theorem reynolds_eq_variance (ε : ℝ) (hε : ε ≠ 0) {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    reynoldsCommutator ε u x =
      avgMollify ε (fun t => (u t - avgMollify ε u x) ^ 2) x := by
  set m := avgMollify ε u x with hm
  have hfun : (fun t => (u t - m) ^ 2) = fun t => u t ^ 2 + ((-2 * m) * u t + m ^ 2) := by
    funext t; ring
  unfold reynoldsCommutator
  rw [hfun, avgMollify_add _ (hu.pow 2) ((continuous_const.mul hu).add continuous_const),
    avgMollify_add _ (continuous_const.mul hu) continuous_const,
    avgMollify_const_mul, avgMollify_const _ hε]
  rw [← hm]
  ring

theorem avgMollify_le_of_le (ε : ℝ) (hε : 0 < ε) {f : ℝ → ℝ} (hf : Continuous f) {B x : ℝ}
    (hB : ∀ t ∈ Icc (x - ε) (x + ε), f t ≤ B) :
    avgMollify ε f x ≤ B := by
  unfold avgMollify
  have hle : ∫ t in (x - ε)..(x + ε), f t ≤ ∫ t in (x - ε)..(x + ε), (fun _ => B) t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hf.intervalIntegrable _ _
    · exact intervalIntegral.intervalIntegrable_const
    · exact hB
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hpos : 0 < (2 * ε)⁻¹ := by positivity
  calc (2 * ε)⁻¹ * ∫ t in (x - ε)..(x + ε), f t
      ≤ (2 * ε)⁻¹ * ((x + ε - (x - ε)) * B) := by gcongr
    _ = B := by field_simp; ring

theorem avgMollify_nonneg (ε : ℝ) (hε : 0 < ε) {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ t ∈ Icc (x - ε) (x + ε), 0 ≤ f t) :
    0 ≤ avgMollify ε f x := by
  unfold avgMollify
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith)
  exact hf

/-- The Reynolds commutator is nonnegative. -/
theorem reynolds_nonneg (ε : ℝ) (hε : 0 < ε) {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    0 ≤ reynoldsCommutator ε u x := by
  rw [reynolds_eq_variance ε hε.ne' hu]
  exact avgMollify_nonneg ε hε (x := x) (fun t _ => sq_nonneg _)

/-- If `|u t - u x| ≤ δ` throughout the averaging window, the commutator is at most `δ²`. -/
theorem reynolds_le_of_oscillation (ε : ℝ) (hε : 0 < ε) {u : ℝ → ℝ} (hu : Continuous u)
    {δ x : ℝ} (hδ : ∀ t ∈ Icc (x - ε) (x + ε), |u t - u x| ≤ δ) :
    reynoldsCommutator ε u x ≤ δ ^ 2 := by
  rw [reynolds_eq_variance ε hε.ne' hu]
  set m := avgMollify ε u x with hm
  -- variance is at most the second moment about any constant, here u x
  have hvar : avgMollify ε (fun t => (u t - m) ^ 2) x ≤
      avgMollify ε (fun t => (u t - u x) ^ 2) x := by
    have e1 := reynolds_eq_variance ε hε.ne' hu x
    -- J((u - c)²) = J(u²) - 2 c J u + c²
    have expand : ∀ c : ℝ, avgMollify ε (fun t => (u t - c) ^ 2) x =
        avgMollify ε (fun t => u t ^ 2) x - 2 * c * m + c ^ 2 := by
      intro c
      have hfun : (fun t => (u t - c) ^ 2) = fun t => u t ^ 2 + ((-2 * c) * u t + c ^ 2) := by
        funext t; ring
      rw [hfun, avgMollify_add _ (hu.pow 2) ((continuous_const.mul hu).add continuous_const),
        avgMollify_add _ (continuous_const.mul hu) continuous_const,
        avgMollify_const_mul, avgMollify_const _ hε.ne', ← hm]
      ring
    rw [expand m, expand (u x)]
    unfold reynoldsCommutator at e1
    rw [← hm] at e1
    nlinarith [sq_nonneg (m - u x)]
  refine hvar.trans ?_
  apply avgMollify_le_of_le ε hε ((hu.sub continuous_const).pow 2)
  intro t ht
  have := hδ t ht
  have h0 : 0 ≤ δ := le_trans (abs_nonneg _) this
  exact sq_le_sq' (by linarith [neg_abs_le (u t - u x)]) (le_trans (le_abs_self _) this)

/-- **Lipschitz regularity gives `O(ε²)`.** If `u` is `K`-Lipschitz, then
`0 ≤ J_ε(u²) - (J_ε u)² ≤ K² ε²`. -/
theorem reynolds_le_of_lipschitz {K : NNReal} {u : ℝ → ℝ} (hu : LipschitzWith K u)
    (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    reynoldsCommutator ε u x ≤ (K : ℝ) ^ 2 * ε ^ 2 := by
  have h := reynolds_le_of_oscillation ε hε hu.continuous (δ := K * ε) (x := x) ?_
  · calc reynoldsCommutator ε u x ≤ ((K : ℝ) * ε) ^ 2 := h
      _ = (K : ℝ) ^ 2 * ε ^ 2 := by ring
  · intro t ht
    have hd : |t - x| ≤ ε := by
      rw [abs_le]; constructor <;> [linarith [ht.1]; linarith [ht.2]]
    have := hu.dist_le_mul t x
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by gcongr)

/-- **Hölder exponent `1/4` gives `O(ε^{1/2})`.** If `|u x - u y| ≤ K |x - y|^{1/4}`, then
`J_ε(u²) - (J_ε u)² ≤ K² ε^{1/2}`. -/
theorem reynolds_le_of_holderQuarter {K : ℝ} (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : Continuous u)
    (hhol : ∀ x y, |u x - u y| ≤ K * |x - y| ^ (1 / 4 : ℝ))
    (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    reynoldsCommutator ε u x ≤ K ^ 2 * sqrt ε := by
  have h := reynolds_le_of_oscillation ε hε hu (δ := K * ε ^ (1 / 4 : ℝ)) (x := x) ?_
  · refine h.trans (le_of_eq ?_)
    rw [mul_pow, sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hε.le]
    norm_num
  · intro t ht
    have hd : |t - x| ≤ ε := by
      rw [abs_le]; constructor <;> [linarith [ht.1]; linarith [ht.2]]
    calc |u t - u x| ≤ K * |t - x| ^ (1 / 4 : ℝ) := hhol t x
      _ ≤ K * ε ^ (1 / 4 : ℝ) := by
        gcongr

end TetherStress
