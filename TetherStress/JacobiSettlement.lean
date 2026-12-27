/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import TetherStress.Degeneracy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# TetherStress.JacobiSettlement

Settlement of the tethered-bracket Jacobi identity (unsettled item of `STRESS_TEST_AUDIT.md`).

The log defines the tethered bracket by `{F,G}_T = {F,G}_class + B(F,G)`, with
`B(F,G) = -κ ∫ |ω|² (Π_u (δF/δω) · Π_u (δG/δω)) dV` and
`Π_u v = v - (∫ v·u / ∫ |u|²) u`, on `𝕋³ = (ℝ/2πℤ)³`.

Verdict: the Jacobi identity fails. The counterexample lives on the two-dimensional family
`ω = u = p • s1 + q • c1`, where `s1 = (sin z, cos z, 0)` and `c1 = (cos z, -sin z, 0)`.
Both fields are eigenfields of curl with eigenvalue 1, and their Lie bracket vanishes, so the
classical Lie–Poisson bracket of functionals of `(p, q)` vanishes on the family.
The three test functionals are the linear functionals with variations `s1`, `c1` and `s1 + c1`.
At `p = q = 1` the cyclic sum
`[[F,G]_T, H]_T + [[G,H]_T, F]_T + [[H,F]_T, G]_T` equals `32 π³ κ²`, nonzero for `κ ≠ 0`.
-/

namespace TetherStress

open Real MeasureTheory intervalIntegral RealInnerProductSpace

noncomputable section

/-- Points of `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- The mode `s1 = (sin z, cos z, 0)`. -/
def s1 (x : Vec3) : Vec3 := ![Real.sin (x 2), Real.cos (x 2), 0]

/-- The mode `c1 = (cos z, -sin z, 0)`. -/
def c1 (x : Vec3) : Vec3 := ![Real.cos (x 2), -Real.sin (x 2), 0]

/-- The field `p • s1 + q • c1` of the two-dimensional family. -/
def fam (p q : ℝ) (x : Vec3) : Vec3 := p • s1 x + q • c1 x

/-- The field with coefficients `(a₁, a₂)` in the basis `(s1, c1)`. -/
def comb (a : ℝ × ℝ) (x : Vec3) : Vec3 := a.1 • s1 x + a.2 • c1 x

/-- Dot product on `ℝ³`. -/
def dot3 (v w : Vec3) : ℝ := ∑ i, v i * w i

/-- Integral over `𝕋³ = [0, 2π]³`. -/
def intT3 (f : Vec3 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), ∫ z in (0 : ℝ)..(2 * π), f ![x, y, z]

/-- Partial derivative along the `j`-th coordinate line. Named `pdLine` because `TetherStress.pd`,
the Fréchet partial derivative, is already defined in `TetherStress.Scaling`. -/
def pdLine (j : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  deriv (fun t => f (Function.update x j t)) (x j)

/-- The curl, with partial derivatives taken along coordinate lines. -/
def curl (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![pdLine 1 (fun y => v y 2) x - pdLine 2 (fun y => v y 1) x,
    pdLine 2 (fun y => v y 0) x - pdLine 0 (fun y => v y 2) x,
    pdLine 0 (fun y => v y 1) x - pdLine 1 (fun y => v y 0) x]

/-- The Lie bracket `[V, W] = (V·∇)W - (W·∇)V`, with partial derivatives along coordinate lines. -/
def lie (V W : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun i => ∑ j, (V x j * pdLine j (fun y => W y i) x - W x j * pdLine j (fun y => V y i) x)

/-- The log's projection `Π_u v = v - (∫ v·u / ∫ |u|²) u`, as a field. -/
def projField (u v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  v x - (intT3 (fun y => dot3 (v y) (u y)) / intT3 (fun y => dot3 (u y) (u y))) • u x

/-- The log's correction `B(F,G) = -κ ∫ |ω|² (Π_u (δF/δω) · Π_u (δG/δω)) dV`, for variations
`a = δF/δω` and `b = δG/δω`. -/
def Bintegral (κ : ℝ) (ω u a b : Vec3 → Vec3) : ℝ :=
  -κ * intT3 (fun x => dot3 (ω x) (ω x) * dot3 (projField u a x) (projField u b x))

/-- Volume of `𝕋³`. -/
def volT3 : ℝ := 8 * π ^ 3

/-- Coefficient model of the log's correction on the family `u = ω = p • s1 + q • c1`:
`-κ |ω|² |𝕋³| ⟨Π_u a, Π_u b⟩`, with the projection written through `piU`. -/
def Bcoeff (κ p q : ℝ) (a b : ℝ × ℝ) : ℝ :=
  -κ * (p ^ 2 + q ^ 2) * volT3 *
    ⟪piU (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[a.1, a.2],
      piU (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[b.1, b.2]⟫

/-- The polynomial form of `Bcoeff`. -/
def Bpoly (κ p q : ℝ) (a b : ℝ × ℝ) : ℝ :=
  -volT3 * κ * (a.2 * p - a.1 * q) * (b.2 * p - b.1 * q)

theorem inner_coord (a : ℝ × ℝ) (p q : ℝ) :
    ⟪(!₂[a.1, a.2] : EuclideanSpace ℝ (Fin 2)), !₂[p, q]⟫ = a.1 * p + a.2 * q := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_coord (p q : ℝ) : ‖(!₂[p, q] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, sq_abs]

theorem piU_coord0 (p q : ℝ) (a : ℝ × ℝ) :
    (piU (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[a.1, a.2]) 0 =
      a.1 - (a.1 * p + a.2 * q) / (p ^ 2 + q ^ 2) * p := by
  simp [piU, inner_coord, norm_sq_coord]

theorem piU_coord1 (p q : ℝ) (a : ℝ × ℝ) :
    (piU (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[a.1, a.2]) 1 =
      a.2 - (a.1 * p + a.2 * q) / (p ^ 2 + q ^ 2) * q := by
  simp [piU, inner_coord, norm_sq_coord]

/-- On nonzero states the coefficient model is the polynomial. -/
theorem Bcoeff_eq_Bpoly (κ p q : ℝ) (a b : ℝ × ℝ) (h : p ^ 2 + q ^ 2 ≠ 0) :
    Bcoeff κ p q a b = Bpoly κ p q a b := by
  unfold Bcoeff Bpoly
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [piU_coord0, piU_coord0, piU_coord1, piU_coord1]
  field_simp
  ring

/-! ### The modes -/

theorem curl_s1 (x : Vec3) : curl s1 x = s1 x := by
  funext i
  fin_cases i <;> simp [curl, pdLine, s1, Function.update_of_ne]

theorem curl_c1 (x : Vec3) : curl c1 x = c1 x := by
  funext i
  fin_cases i <;> simp [curl, pdLine, c1, Function.update_of_ne]

/-- The two modes commute, so the classical Lie–Poisson bracket vanishes on their span. -/
theorem lie_s1_c1 (x : Vec3) : lie s1 c1 x = 0 := by
  funext i
  fin_cases i <;> simp [lie, pdLine, s1, c1, Fin.sum_univ_three, Function.update_of_ne]

theorem lie_comb (a b : ℝ × ℝ) (x : Vec3) : lie (comb a) (comb b) x = 0 := by
  funext i
  fin_cases i <;> simp [lie, pdLine, comb, s1, c1, Fin.sum_univ_three, Function.update_of_ne]

/-! ### Integrals over `𝕋³` -/

theorem intT3_of_z (g : ℝ → ℝ) :
    intT3 (fun x => g (x 2)) = (2 * π) ^ 2 * ∫ z in (0 : ℝ)..(2 * π), g z := by
  unfold intT3
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  simp [intervalIntegral.integral_const]
  ring

theorem dot_comb (a b : ℝ × ℝ) (x : Vec3) :
    dot3 (comb a x) (comb b x) = a.1 * b.1 + a.2 * b.2 := by
  simp [dot3, comb, s1, c1, Fin.sum_univ_three]
  linear_combination (a.1 * b.1 + a.2 * b.2) * Real.sin_sq_add_cos_sq (x 2)

theorem fam_eq_comb (p q : ℝ) : fam p q = comb (p, q) := rfl

theorem int_comb (a b : ℝ × ℝ) :
    intT3 (fun x => dot3 (comb a x) (comb b x)) = volT3 * (a.1 * b.1 + a.2 * b.2) := by
  have h : (fun x : Vec3 => dot3 (comb a x) (comb b x)) =
      fun x => (fun _ : ℝ => a.1 * b.1 + a.2 * b.2) (x 2) := by
    funext x; exact dot_comb a b x
  rw [h]
  have := intT3_of_z (fun _ : ℝ => a.1 * b.1 + a.2 * b.2)
  erw [this]
  unfold volT3
  simp [intervalIntegral.integral_const]
  ring

/-- The log's integral formula for `B`, evaluated on the family, is the coefficient model. -/
theorem Bintegral_eq_Bcoeff (κ p q : ℝ) (a b : ℝ × ℝ) (_h : p ^ 2 + q ^ 2 ≠ 0) :
    Bintegral κ (fam p q) (fam p q) (comb a) (comb b) = Bcoeff κ p q a b := by
  have hproj :
      Bintegral κ (fam p q) (fam p q) (comb a) (comb b) =
        -κ * (p ^ 2 + q ^ 2) * volT3 *
          ((a.1 - (a.1 * p + a.2 * q) / (p ^ 2 + q ^ 2) * p) *
            (b.1 - (b.1 * p + b.2 * q) / (p ^ 2 + q ^ 2) * p) +
           (a.2 - (a.1 * p + a.2 * q) / (p ^ 2 + q ^ 2) * q) *
            (b.2 - (b.1 * p + b.2 * q) / (p ^ 2 + q ^ 2) * q)) := by
    unfold Bintegral projField
    have hvol : volT3 ≠ 0 := by unfold volT3; positivity
    have hu : intT3 (fun y => dot3 (fam p q y) (fam p q y)) = volT3 * (p ^ 2 + q ^ 2) := by
      have := int_comb (p, q) (p, q)
      simp only [fam_eq_comb]
      convert this using 2
      ring
    have ha : intT3 (fun y => dot3 (comb a y) (fam p q y)) = volT3 * (a.1 * p + a.2 * q) := by
      simpa [fam_eq_comb] using int_comb a (p, q)
    have hb : intT3 (fun y => dot3 (comb b y) (fam p q y)) = volT3 * (b.1 * p + b.2 * q) := by
      simpa [fam_eq_comb] using int_comb b (p, q)
    rw [hu, ha, hb]
    set ca := (a.1 * p + a.2 * q) / (p ^ 2 + q ^ 2)
    set cb := (b.1 * p + b.2 * q) / (p ^ 2 + q ^ 2)
    have hca : volT3 * (a.1 * p + a.2 * q) / (volT3 * (p ^ 2 + q ^ 2)) = ca := by
      rw [mul_div_mul_left _ _ hvol]
    have hcb : volT3 * (b.1 * p + b.2 * q) / (volT3 * (p ^ 2 + q ^ 2)) = cb := by
      rw [mul_div_mul_left _ _ hvol]
    rw [hca, hcb]
    have hpt : ∀ x, dot3 (fam p q x) (fam p q x) *
        dot3 (comb a x - ca • fam p q x) (comb b x - cb • fam p q x) =
        (p ^ 2 + q ^ 2) * ((a.1 - ca * p) * (b.1 - cb * p) + (a.2 - ca * q) * (b.2 - cb * q)) := by
      intro x
      have hf : fam p q x = comb (p, q) x := rfl
      rw [hf]
      have e1 : comb a x - ca • comb (p, q) x = comb (a.1 - ca * p, a.2 - ca * q) x := by
        simp [comb]; module
      have e2 : comb b x - cb • comb (p, q) x = comb (b.1 - cb * p, b.2 - cb * q) x := by
        simp [comb]; module
      rw [e1, e2, dot_comb, dot_comb]
      ring
    have hfun : (fun x => dot3 (fam p q x) (fam p q x) *
        dot3 (comb a x - ca • fam p q x) (comb b x - cb • fam p q x)) =
        fun x => (fun _ : ℝ => (p ^ 2 + q ^ 2) *
          ((a.1 - ca * p) * (b.1 - cb * p) + (a.2 - ca * q) * (b.2 - cb * q))) (x 2) := by
      funext x
      exact hpt x
    rw [hfun]
    have hint := intT3_of_z (fun _ : ℝ => (p ^ 2 + q ^ 2) *
        ((a.1 - ca * p) * (b.1 - cb * p) + (a.2 - ca * q) * (b.2 - cb * q)))
    erw [hint]
    unfold volT3
    simp [intervalIntegral.integral_const]
    ring
  rw [hproj]
  unfold Bcoeff
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [piU_coord0, piU_coord0, piU_coord1, piU_coord1]
  ring

/-! ### Derivatives of the correction, and the nested bracket -/

theorem deriv_Bpoly_p (κ p q : ℝ) (a b : ℝ × ℝ) :
    deriv (fun t => Bpoly κ t q a b) p =
      -volT3 * κ * (a.2 * (b.2 * p - b.1 * q) + (a.2 * p - a.1 * q) * b.2) := by
  have hfun : (fun t => Bpoly κ t q a b) =
      fun t => (-volT3 * κ) * ((a.2 * t - a.1 * q) * (b.2 * t - b.1 * q)) := by
    funext t; unfold Bpoly; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => a.2 * t - a.1 * q) a.2 p := by
    simpa using ((hasDerivAt_id p).const_mul a.2).sub_const (a.1 * q)
  have h2 : HasDerivAt (fun t : ℝ => b.2 * t - b.1 * q) b.2 p := by
    simpa using ((hasDerivAt_id p).const_mul b.2).sub_const (b.1 * q)
  have h := (h1.mul h2).const_mul (-volT3 * κ)
  exact h.deriv

theorem deriv_Bpoly_q (κ p q : ℝ) (a b : ℝ × ℝ) :
    deriv (fun t => Bpoly κ p t a b) q =
      -volT3 * κ * (-a.1 * (b.2 * p - b.1 * q) + (a.2 * p - a.1 * q) * (-b.1)) := by
  have hfun : (fun t => Bpoly κ p t a b) =
      fun t => (-volT3 * κ) * ((a.2 * p - a.1 * t) * (b.2 * p - b.1 * t)) := by
    funext t; unfold Bpoly; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => a.2 * p - a.1 * t) (-a.1) q := by
    simpa using (hasDerivAt_const q (a.2 * p)).sub ((hasDerivAt_id q).const_mul a.1)
  have h2 : HasDerivAt (fun t : ℝ => b.2 * p - b.1 * t) (-b.1) q := by
    simpa using (hasDerivAt_const q (b.2 * p)).sub ((hasDerivAt_id q).const_mul b.1)
  have h := (h1.mul h2).const_mul (-volT3 * κ)
  exact h.deriv

/-- Coefficients of the `L²` gradient of `(p, q) ↦ Bpoly κ p q a b`. Since
`dK = ∫ (δK/δω) · δη` and the modes are orthonormal of squared norm `|𝕋³|`, the coefficient
is the partial derivative divided by `|𝕋³|`. -/
def gradB (κ p q : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun t => Bpoly κ t q a b) p / volT3, deriv (fun t => Bpoly κ p t a b) q / volT3)

theorem gradB_eq (κ p q : ℝ) (a b : ℝ × ℝ) :
    gradB κ p q a b =
      (κ * (a.1 * b.2 * q + a.2 * b.1 * q - 2 * a.2 * b.2 * p),
        κ * (-2 * a.1 * b.1 * q + a.1 * b.2 * p + a.2 * b.1 * p)) := by
  unfold gradB
  rw [deriv_Bpoly_p, deriv_Bpoly_q]
  have hvol : volT3 ≠ 0 := by unfold volT3; positivity
  ext
  · field_simp
    ring
  · field_simp
    ring

/-- The nested tethered bracket `[[F_a, F_b]_T, F_c]_T` on the family. The classical part
vanishes because the variations lie in the commuting span of `s1` and `c1`
(`lie_comb`), so the nested bracket is the correction `B` of the gradient of `B(F_a, F_b)`
against `F_c`. -/
def nestedT (κ p q : ℝ) (a b c : ℝ × ℝ) : ℝ :=
  Bpoly κ p q (gradB κ p q a b) c

/-- The Jacobi cyclic sum `[[F,G]_T, H]_T + [[G,H]_T, F]_T + [[H,F]_T, G]_T`. -/
def jacobiatorT (κ p q : ℝ) (a b c : ℝ × ℝ) : ℝ :=
  nestedT κ p q a b c + nestedT κ p q b c a + nestedT κ p q c a b

/-- Explicit Jacobiator of three linear functionals on the family. -/
theorem jacobiatorT_formula (κ p q : ℝ) (a b c : ℝ × ℝ) :
    jacobiatorT κ p q a b c =
      -16 * π ^ 3 * κ ^ 2 *
        (3 * a.1 * b.1 * c.1 * p * q ^ 2 - 2 * a.1 * b.1 * c.2 * p ^ 2 * q + a.1 * b.1 * c.2 * q ^ 3
          - 2 * a.1 * b.2 * c.1 * p ^ 2 * q + a.1 * b.2 * c.1 * q ^ 3 + a.1 * b.2 * c.2 * p ^ 3
          - 2 * a.1 * b.2 * c.2 * p * q ^ 2 - 2 * a.2 * b.1 * c.1 * p ^ 2 * q + a.2 * b.1 * c.1 * q ^ 3
          + a.2 * b.1 * c.2 * p ^ 3 - 2 * a.2 * b.1 * c.2 * p * q ^ 2 + a.2 * b.2 * c.1 * p ^ 3
          - 2 * a.2 * b.2 * c.1 * p * q ^ 2 + 3 * a.2 * b.2 * c.2 * p ^ 2 * q) := by
  unfold jacobiatorT nestedT
  rw [gradB_eq, gradB_eq, gradB_eq]
  unfold Bpoly volT3
  ring

/-- The Jacobiator for the variations `s1`, `c1`, `s1 + c1`. -/
theorem jacobiatorT_example (κ p q : ℝ) :
    jacobiatorT κ p q (1, 0) (0, 1) (1, 1) =
      -16 * π ^ 3 * κ ^ 2 * (p + q) * (p ^ 2 - 3 * p * q + q ^ 2) := by
  rw [jacobiatorT_formula]
  ring

/-- At `κ = 0` the correction vanishes and the cyclic sum is zero. -/
theorem jacobiatorT_kappa_zero (p q : ℝ) (a b c : ℝ × ℝ) :
    jacobiatorT 0 p q a b c = 0 := by
  rw [jacobiatorT_formula]
  ring

/-- Explicit counterexample: at `κ = 1`, `p = q = 1`, with variations `s1`, `c1`, `s1 + c1`,
the Jacobi cyclic sum equals `32 π³ ≠ 0`. -/
theorem jacobiatorT_counterexample :
    jacobiatorT 1 1 1 (1, 0) (0, 1) (1, 1) = 32 * π ^ 3 := by
  rw [jacobiatorT_example]
  ring

theorem jacobiatorT_counterexample_ne_zero :
    jacobiatorT 1 1 1 (1, 0) (0, 1) (1, 1) ≠ 0 := by
  rw [jacobiatorT_counterexample]
  positivity

/-- For every `κ ≠ 0` the same three functionals give a nonzero cyclic sum at `p = q = 1`. -/
theorem jacobiatorT_counterexample_of_kappa_ne_zero (κ : ℝ) (hκ : κ ≠ 0) :
    jacobiatorT κ 1 1 (1, 0) (0, 1) (1, 1) ≠ 0 := by
  rw [jacobiatorT_example]
  have : (32 : ℝ) * π ^ 3 * κ ^ 2 ≠ 0 := by positivity
  intro h
  apply this
  linarith [h]

/-- The Jacobi identity for the tethered bracket fails: the cyclic sum is not identically zero. -/
theorem tethered_jacobi_fails :
    ¬ ∀ (κ p q : ℝ) (a b c : ℝ × ℝ), jacobiatorT κ p q a b c = 0 := by
  intro h
  exact jacobiatorT_counterexample_ne_zero (h 1 1 1 (1, 0) (0, 1) (1, 1))

/-- For the example triple, the cyclic sum vanishes exactly when `κ = 0`, or `p + q = 0`,
or `p² - 3pq + q² = 0`. -/
theorem jacobiatorT_example_eq_zero_iff (κ p q : ℝ) :
    jacobiatorT κ p q (1, 0) (0, 1) (1, 1) = 0 ↔
      κ = 0 ∨ p + q = 0 ∨ p ^ 2 - 3 * p * q + q ^ 2 = 0 := by
  rw [jacobiatorT_example]
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  constructor
  · intro h
    have h' : κ ^ 2 * ((p + q) * (p ^ 2 - 3 * p * q + q ^ 2)) = 0 := by
      have h16 : (-16 * π ^ 3 : ℝ) ≠ 0 := by
        have : (0 : ℝ) < π ^ 3 := by positivity
        nlinarith
      have := h
      -- factor
      rcases mul_eq_zero.mp (show (-16 * π ^ 3) * (κ ^ 2 * ((p + q) * (p ^ 2 - 3 * p * q + q ^ 2))) = 0 by
        convert h using 1; ring) with h1 | h1
      · exact absurd h1 h16
      · exact h1
    rcases mul_eq_zero.mp h' with h2 | h2
    · exact Or.inl (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
  · rintro (h | h | h) <;> rw [h] <;> ring


/-- The nested bracket, computed from the log's integral formula: the variation of the inner
bracket is the `L²` gradient `comb (gradB ...)`, and the outer bracket is `Bintegral`. -/
theorem nestedT_eq_Bintegral (κ p q : ℝ) (a b c : ℝ × ℝ) (h : p ^ 2 + q ^ 2 ≠ 0) :
    nestedT κ p q a b c =
      Bintegral κ (fam p q) (fam p q) (comb (gradB κ p q a b)) (comb c) := by
  rw [Bintegral_eq_Bcoeff κ p q (gradB κ p q a b) c h, Bcoeff_eq_Bpoly κ p q _ _ h]
  rfl

/-- The Jacobi cyclic sum written with the log's integral formula for `B`. -/
theorem jacobiator_integral_counterexample :
    Bintegral 1 (fam 1 1) (fam 1 1) (comb (gradB 1 1 1 (1, 0) (0, 1))) (comb (1, 1)) +
      Bintegral 1 (fam 1 1) (fam 1 1) (comb (gradB 1 1 1 (0, 1) (1, 1))) (comb (1, 0)) +
      Bintegral 1 (fam 1 1) (fam 1 1) (comb (gradB 1 1 1 (1, 1) (1, 0))) (comb (0, 1)) =
      32 * π ^ 3 := by
  have h : (1 : ℝ) ^ 2 + 1 ^ 2 ≠ 0 := by norm_num
  rw [← nestedT_eq_Bintegral 1 1 1 (1, 0) (0, 1) (1, 1) h,
    ← nestedT_eq_Bintegral 1 1 1 (0, 1) (1, 1) (1, 0) h,
    ← nestedT_eq_Bintegral 1 1 1 (1, 1) (1, 0) (0, 1) h]
  exact jacobiatorT_counterexample


/-- The coefficients `gradB` are the `L²` gradient: the directional derivative of
`(p, q) ↦ Bpoly κ p q a b` along `(h₁, h₂)` is `|𝕋³| ⟨gradB, h⟩`. -/
theorem gradB_directional (κ p q : ℝ) (a b h : ℝ × ℝ) :
    deriv (fun t => Bpoly κ (p + t * h.1) (q + t * h.2) a b) 0 =
      volT3 * ((gradB κ p q a b).1 * h.1 + (gradB κ p q a b).2 * h.2) := by
  have hfun : (fun t => Bpoly κ (p + t * h.1) (q + t * h.2) a b) =
      fun t => (-volT3 * κ) * ((a.2 * (p + t * h.1) - a.1 * (q + t * h.2)) *
        (b.2 * (p + t * h.1) - b.1 * (q + t * h.2))) := by
    funext t; unfold Bpoly; ring
  rw [hfun]
  have hp : HasDerivAt (fun t : ℝ => p + t * h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.1).const_add p
  have hq : HasDerivAt (fun t : ℝ => q + t * h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.2).const_add q
  have h1 : HasDerivAt (fun t : ℝ => a.2 * (p + t * h.1) - a.1 * (q + t * h.2))
      (a.2 * h.1 - a.1 * h.2) 0 := (hp.const_mul a.2).sub (hq.const_mul a.1)
  have h2 : HasDerivAt (fun t : ℝ => b.2 * (p + t * h.1) - b.1 * (q + t * h.2))
      (b.2 * h.1 - b.1 * h.2) 0 := (hp.const_mul b.2).sub (hq.const_mul b.1)
  have hd := (h1.mul h2).const_mul (-volT3 * κ)
  rw [gradB_eq]
  convert hd.deriv using 1
  have hvol : volT3 ≠ 0 := by unfold volT3; positivity
  simp only
  ring

end

end TetherStress

#print axioms TetherStress.Bcoeff_eq_Bpoly
#print axioms TetherStress.Bintegral_eq_Bcoeff
#print axioms TetherStress.curl_s1
#print axioms TetherStress.curl_c1
#print axioms TetherStress.lie_s1_c1
#print axioms TetherStress.lie_comb
#print axioms TetherStress.jacobiatorT_formula
#print axioms TetherStress.jacobiatorT_example
#print axioms TetherStress.jacobiatorT_kappa_zero
#print axioms TetherStress.jacobiatorT_counterexample
#print axioms TetherStress.jacobiatorT_counterexample_ne_zero
#print axioms TetherStress.jacobiatorT_counterexample_of_kappa_ne_zero
#print axioms TetherStress.tethered_jacobi_fails
#print axioms TetherStress.jacobiatorT_example_eq_zero_iff
#print axioms TetherStress.gradB_directional
#print axioms TetherStress.nestedT_eq_Bintegral
#print axioms TetherStress.jacobiator_integral_counterexample
