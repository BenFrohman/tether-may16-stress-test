/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import TetherStress

/-!
# Semantics

`formal_claim` states the results through the development's definitions.
`paper_claim` transcribes Theorem 1 of the paper from Mathlib primitives only.
The correspondence is proved clause by clause by unfolding the definitions.
-/

open TetherStress MeasureTheory RealInnerProductSpace

/-- What the Lean development proves, stated through its own definitions. -/
def formal_claim : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : ℝ) (u a : E),
      Bform κ u a u = 0) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : ℝ), 0 < κ →
      ∀ u ψ : E, (∀ c : ℝ, ψ ≠ c • u) → Bform κ u ψ ψ < 0) ∧
  (∀ (ν l : ℝ) (m : ℝ → ℝ) (u : ℝ → Pt → Pt) (p : ℝ → Pt → ℝ) (i : Fin 3) (t : ℝ) (x : Pt),
      TetherStress.residual ν (scaleM l m) (scaleU l u) (scaleP l p) i t x
        = l ^ 3 * TetherStress.residual ν m u p i (l ^ 2 * t) (l • x)) ∧
  (∀ w : R3 → V3, 0 < vortSup w → ∀ C : ℝ,
      ∃ l : ℝ, 0 < l ∧ C * vortB (vortScale l w) < vortSup (vortScale l w) ^ 8) ∧
  (∀ (M M' : ℝ → ℝ) (T c κ : ℝ), FormB M M' T c κ → ∀ t ∈ Set.Ico 0 T, M t ≤ M 0)

/--
Transcription of Theorem 1. Paper file: `paper/main.tex`, section "Machine-checked core".
Paper sha256: c4ff9ec3f5a27a93e66209de63da9f86c17ed2e8ad9830a35b9ba7f0460c61e2

Quote:
(i) "In a real inner product space, with Π_u v = v - (⟨v,u⟩/‖u‖²) u and
B_κ(a,c) = -κ⟨Π_u a, Π_u c⟩, we have B_κ(a,u) = 0 for all κ, a, u."
(ii) "If κ > 0 and ψ is not a scalar multiple of u, then B_κ(ψ,ψ) < 0."
(iii) "For all ν, λ, m, u, p, the residual of ∂_t u + (u·∇)u + ∇p - νΔu + m(t)u evaluated on
u_λ, p_λ and m_λ(t) = λ² m(λ² t) equals λ³ times the residual of u, p, m at (λx, λ² t)."
(iv) "For every w : ℝ³ → ℝ³ (Euclidean norm on values) with sup|w| > 0 and every C there is
λ > 0 with C ∫|w_λ|⁴ < (sup|w_λ|)⁸, where w_λ(x) = λ² w(λx)."
(v) "If on [0,T) the function M is differentiable with M' ≤ (c-κ)M² and c ≤ κ, then
M(t) ≤ M(0) on [0,T)."
-/
def paper_claim : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : ℝ) (u a : E),
      -κ * ⟪a - (⟪a, u⟫ / ‖u‖ ^ 2) • u, u - (⟪u, u⟫ / ‖u‖ ^ 2) • u⟫ = 0) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : ℝ), 0 < κ →
      ∀ u ψ : E, (∀ c : ℝ, ψ ≠ c • u) →
        -κ * ⟪ψ - (⟪ψ, u⟫ / ‖u‖ ^ 2) • u, ψ - (⟪ψ, u⟫ / ‖u‖ ^ 2) • u⟫ < 0) ∧
  (∀ (ν l : ℝ) (m : ℝ → ℝ) (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (p : ℝ → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ),
      let d : Fin 3 → ((Fin 3 → ℝ) → ℝ) → (Fin 3 → ℝ) → ℝ :=
        fun j f y => fderiv ℝ f y (Pi.single j 1)
      let res : (ℝ → ℝ) → (ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) → (ℝ → (Fin 3 → ℝ) → ℝ) →
          ℝ → (Fin 3 → ℝ) → ℝ :=
        fun m u p t x =>
          deriv (fun s => u s x i) t + (∑ j, u t x j * d j (fun y => u t y i) x)
            + d i (p t) x - ν * (∑ j, d j (d j (fun y => u t y i)) x) + m t * u t x i
      res (fun t => l ^ 2 * m (l ^ 2 * t))
          (fun t x i => l * u (l ^ 2 * t) (l • x) i)
          (fun t x => l ^ 2 * p (l ^ 2 * t) (l • x)) t x
        = l ^ 3 * res m u p (l ^ 2 * t) (l • x)) ∧
  (∀ w : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3), 0 < (⨆ x, ‖w x‖) → ∀ C : ℝ,
      ∃ l : ℝ, 0 < l ∧
        C * (∫ x : Fin 3 → ℝ, ‖l ^ 2 • w (l • x)‖ ^ 4)
          < (⨆ x : Fin 3 → ℝ, ‖l ^ 2 • w (l • x)‖) ^ 8) ∧
  (∀ (M M' : ℝ → ℝ) (T c κ : ℝ), c ≤ κ →
      (∀ t ∈ Set.Ico 0 T, HasDerivAt M (M' t) t) →
      (∀ t ∈ Set.Ico 0 T, M' t ≤ (c - κ) * M t ^ 2) →
      ∀ t ∈ Set.Ico 0 T, M t ≤ M 0)

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · constructor <;> intro h E _ _ κ u a <;> simpa only [Bform, piU] using h E κ u a
  · constructor <;> intro h E _ _ κ hκ u ψ hψ <;>
      simpa only [Bform, piU] using h E κ hκ u ψ hψ
  · constructor <;> intro h ν l m u p i t x <;>
      simpa only [TetherStress.residual, scaleM, scaleU, scaleP, pd] using h ν l m u p i t x
  · constructor <;> intro h w hw C <;>
      simpa only [vortSup, vortB, vortScale] using h w hw C
  · constructor
    · intro h M M' T c κ h1 h2 h3
      exact h M M' T c κ ⟨h1, h2, h3⟩
    · intro h M M' T c κ hF
      exact h M M' T c κ hF.dom hF.deriv hF.bound

theorem formal_theorem : formal_claim :=
  ⟨fun _ _ _ κ u a => Bform_energy_zero κ u a,
    fun _ _ _ κ hκ u ψ h => degeneracy_fails_of_not_parallel κ hκ u ψ h,
    TetherStress.residual_scaling,
    m8_not_controlled_by_b,
    formB_ceiling⟩

/-- Theorem 1 of the paper, obtained through the correspondence. -/
theorem paper_theorem : paper_claim := intended_correspondence.mp formal_theorem
