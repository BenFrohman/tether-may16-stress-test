/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# TetherStress.FormB

What follows if the damping hypothesis (Form B) is assumed. Form B is a hypothesis here,
never derived.
-/

namespace TetherStress

/-- Form B for the sup-vorticity `M` on `[0,T)`: `M' ≤ (c - κ) M²` with stretching constant
`c ≤ κ`. -/
structure FormB (M M' : ℝ → ℝ) (T c κ : ℝ) : Prop where
  dom : c ≤ κ
  deriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt M (M' t) t
  bound : ∀ t ∈ Set.Ico 0 T, M' t ≤ (c - κ) * M t ^ 2

/-- If Form B holds then `M` never exceeds its initial value. -/
theorem formB_ceiling (M M' : ℝ → ℝ) (T c κ : ℝ) (h : FormB M M' T c κ) :
    ∀ t ∈ Set.Ico 0 T, M t ≤ M 0 := by
  intro t ht
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have anti : AntitoneOn M (Set.Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) (f' := M')
    · exact fun s hs => (h.deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (h.deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have h1 := h.bound s (interior_subset hs)
      have h2 : (c - κ) * M s ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.dom) (sq_nonneg _)
      linarith
  exact anti ⟨le_refl 0, hT⟩ ht ht.1

/-- If the Lyapunov inequality `S' ≤ C - κ'' b` holds with `κ'' ≥ 0`, `b ≥ 0` and
`κ/4 · b ≤ S`, then `b` is bounded on every finite interval. -/
theorem lyapunov_bound (S S' b : ℝ → ℝ) (T C κ κ'' : ℝ) (hκ : 0 < κ) (hκ'' : 0 ≤ κ'')
    (hb : ∀ t ∈ Set.Ico 0 T, 0 ≤ b t)
    (hSb : ∀ t ∈ Set.Ico 0 T, κ / 4 * b t ≤ S t)
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt S (S' t) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, S' t ≤ C - κ'' * b t) :
    ∀ t ∈ Set.Ico 0 T, b t ≤ 4 * (S 0 + C * t) / κ := by
  intro t ht
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have anti : AntitoneOn (fun s => S s - C * s) (Set.Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) (f' := fun s => S' s - C)
    · exact fun s hs => ((hd s hs).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro s hs
      have := ((hd s (interior_subset hs)).sub ((hasDerivAt_id s).const_mul C)).hasDerivWithinAt
        (s := interior (Set.Ico 0 T))
      rw [mul_one] at this
      exact this
    · intro s hs
      have h1 := hineq s (interior_subset hs)
      have h2 : 0 ≤ κ'' * b s := mul_nonneg hκ'' (hb s (interior_subset hs))
      linarith
  have h3 := anti ⟨le_refl 0, hT⟩ ht ht.1
  simp only [mul_zero, sub_zero] at h3
  have h4 := hSb t ht
  rw [le_div_iff₀ hκ]
  nlinarith

/-- If Form B holds for every horizon and the continuation criterion (BKM, taken as a
hypothesis) holds, then the solution continues past every finite time. -/
theorem formB_global (M M' : ℝ → ℝ) (c κ : ℝ) (Continues : ℝ → Prop)
    (hM : Continuous M)
    (bkm : ∀ T, 0 < T → (∃ K, ∀ t ∈ Set.Ico 0 T, ∫ s in (0:ℝ)..t, M s ≤ K) → Continues T)
    (formB : ∀ T, 0 < T → FormB M M' T c κ) (hM0 : 0 ≤ M 0) :
    ∀ T, 0 < T → Continues T := by
  intro T hT
  refine bkm T hT ⟨M 0 * T, fun t ht => ?_⟩
  have h1 : ∫ s in (0:ℝ)..t, M s ≤ ∫ _ in (0:ℝ)..t, M 0 := by
    apply intervalIntegral.integral_mono_on ht.1 (hM.intervalIntegrable _ _)
      intervalIntegrable_const
    intro s hs
    exact formB_ceiling M M' T c κ (formB T hT) s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have h2 : ∫ _ in (0:ℝ)..t, M 0 = M 0 * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : M 0 * t ≤ M 0 * T := mul_le_mul_of_nonneg_left ht.2.le hM0
  linarith

end TetherStress
