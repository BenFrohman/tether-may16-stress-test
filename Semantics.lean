/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import TetherStress

/-!
# Semantics

`formal_claim` states the results through the development's definitions.
`paper_claim` transcribes Theorem 1 of the paper, together with the December 27, 2026
settlements of Proposition 1, the tethered-bracket Jacobi identity and the mollifier
commutator bound, from Mathlib primitives only.
The correspondence is proved clause by clause by unfolding the definitions.
-/

open TetherStress MeasureTheory RealInnerProductSpace intervalIntegral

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
  (∀ (M M' : ℝ → ℝ) (T c κ : ℝ), FormB M M' T c κ → ∀ t ∈ Set.Ico 0 T, M t ≤ M 0) ∧
  (∀ (w : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ),
      |∑ i, ∑ j, w i * A i j * w j|
        ≤ (∑ i, w i ^ 2) * Real.sqrt (∑ i, ∑ j, A i j ^ 2)) ∧
  (∀ {X : Type} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
      (ω : X → Fin 3 → ℝ) (A : X → Fin 3 → Fin 3 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, Real.sqrt (∑ i, ω x i ^ 2) ≤ M) →
      MeasureTheory.Integrable (fun x => ∑ i, ω x i ^ 2) μ →
      MeasureTheory.Integrable (fun x => ∑ i, ∑ j, A x i j ^ 2) μ →
      MeasureTheory.Integrable (fun x => ∑ i, ∑ j, ω x i * A x i j * ω x j) μ →
      (∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ) = (∫ x, (∑ i, ω x i ^ 2) ∂μ) →
      ∫ x, (∑ i, ∑ j, ω x i * A x i j * ω x j) ∂μ ≤ M * ∫ x, (∑ i, ω x i ^ 2) ∂μ) ∧
  (∀ (E : ℝ → ℝ) (M D : ℝ → ℝ) (ν κ : ℝ), 0 ≤ ν → 1 ≤ κ → Differentiable ℝ E →
      (∀ t, 0 ≤ t → 0 ≤ M t) → (∀ t, 0 ≤ t → 0 ≤ E t) → (∀ t, 0 ≤ t → 0 ≤ D t) →
      (∀ t, 0 ≤ t → (1 / 2) * deriv E t ≤ M t * E t - ν * D t - κ * M t * E t) →
      ∀ t, 0 ≤ t → E t ≤ E 0) ∧
  (jacobiatorT 1 1 1 (1, 0) (0, 1) (1, 1) = 32 * Real.pi ^ 3 ∧
    ∀ κ : ℝ, κ ≠ 0 → jacobiatorT κ 1 1 (1, 0) (0, 1) (1, 1) ≠ 0) ∧
  ((∀ C E : ℝ, Real.pi ≤ E →
      ∃ (u : ℝ → ℝ) (ε : ℝ),
        ContDiff ℝ ⊤ u ∧ Function.Periodic u (2 * Real.pi) ∧ 0 < ε ∧ ε ≤ 1 ∧
          energySq u ≤ E ∧ ∀ x, C * Real.sqrt ε < reynoldsCommutator ε u x) ∧
    (∀ C E : ℝ, Real.pi ≤ E →
      ∃ (b v : ℝ → ℝ) (ε : ℝ),
        ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ v ∧ Function.Periodic b (2 * Real.pi) ∧
          Function.Periodic v (2 * Real.pi) ∧ 0 < ε ∧ ε ≤ 1 ∧
          energySq b ≤ E ∧ energySq v ≤ E ∧
          (∀ x, HasDerivAt (avgMollify ε v) 0 x) ∧
          ∀ x, C * Real.sqrt ε <
            transportCommutator ε b (deriv v) (deriv (avgMollify ε v)) x) ∧
    (∀ {K : NNReal} {u : ℝ → ℝ}, LipschitzWith K u → ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ,
      reynoldsCommutator ε u x ≤ (K : ℝ) ^ 2 * ε ^ 2) ∧
    (∀ {K : ℝ}, 0 ≤ K → ∀ {u : ℝ → ℝ}, Continuous u →
      (∀ x y, |u x - u y| ≤ K * |x - y| ^ (1 / 4 : ℝ)) →
      ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ, reynoldsCommutator ε u x ≤ K ^ 2 * Real.sqrt ε))

/--
Transcription of Theorem 1. Paper file: `paper/main.tex`, section "Machine-checked core".
Paper sha256: 43a26a955591bb49b46be9bee92fcf72dde2c718b0976432c034ad246b7b88a7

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

Settlements added on December 27, 2026, quoted from the same file.
Proposition 1, proof (section "Conditional and modified results"):
"Pointwise, |ω·((ω·∇)u)| ≤ |ω|² ‖∇u‖_F, where ‖·‖_F is the Frobenius norm, by Cauchy--Schwarz
on the nine entries of ∇u. Since |ω| ≤ M, integrating and applying the L² Cauchy--Schwarz
inequality gives ∫ ω·(ω·∇)u ≤ M ‖ω‖₂ ‖∇u‖₂."
"Hence the stretching integral is at most M‖ω‖₂², with no L^∞ Calderón--Zygmund bound."
"Lean checks the pointwise Frobenius bound, the integrated bound
∫ ω·(Aω) ≤ M‖ω‖₂‖A‖_{2,F} by L² Cauchy--Schwarz and its consequence ≤ M‖ω‖₂² whenever
‖A‖_{2,F} = ‖ω‖₂, the real and complex forms of Lagrange's identity, and the deduction that the
enstrophy is nonincreasing once the enstrophy inequality (1/2) E' ≤ ME - νD - κME is given."
"The derivation of that inequality from the damped equation, the Parseval step on T³ that turns
Lagrange's identity into ‖∇u‖₂ = ‖ω‖₂, and the continuation argument remain on paper."
Jacobi (section "Route A: the degenerate tether"):
"at κ = 1 and p = q = 1 the Jacobi cyclic sum of the tethered bracket equals 32π³ ≠ 0, and it is
nonzero for every κ ≠ 0 ... So the Jacobi identity for the tethered bracket fails."
Mollifier commutators (section "Conditional and modified results"):
"with global energy read as ∫₀^{2π} u², the assertion does not follow from L² energy alone"
"if u is K-Lipschitz the Reynolds commutator is at most K²ε², and if |u(x)-u(y)| ≤ K|x-y|^{1/4}
it is at most K²ε^{1/2}".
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
      ∀ t ∈ Set.Ico 0 T, M t ≤ M 0) ∧
  (∀ (w : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ),
      |∑ i, ∑ j, w i * A i j * w j|
        ≤ (∑ i, w i ^ 2) * Real.sqrt (∑ i, ∑ j, A i j ^ 2)) ∧
  (∀ {X : Type} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
      (ω : X → Fin 3 → ℝ) (A : X → Fin 3 → Fin 3 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, Real.sqrt (∑ i, ω x i ^ 2) ≤ M) →
      MeasureTheory.Integrable (fun x => ∑ i, ω x i ^ 2) μ →
      MeasureTheory.Integrable (fun x => ∑ i, ∑ j, A x i j ^ 2) μ →
      MeasureTheory.Integrable (fun x => ∑ i, ∑ j, ω x i * A x i j * ω x j) μ →
      (∫ x, (∑ i, ∑ j, A x i j ^ 2) ∂μ) = (∫ x, (∑ i, ω x i ^ 2) ∂μ) →
      ∫ x, (∑ i, ∑ j, ω x i * A x i j * ω x j) ∂μ ≤ M * ∫ x, (∑ i, ω x i ^ 2) ∂μ) ∧
  (∀ (E : ℝ → ℝ) (M D : ℝ → ℝ) (ν κ : ℝ), 0 ≤ ν → 1 ≤ κ → Differentiable ℝ E →
      (∀ t, 0 ≤ t → 0 ≤ M t) → (∀ t, 0 ≤ t → 0 ≤ E t) → (∀ t, 0 ≤ t → 0 ≤ D t) →
      (∀ t, 0 ≤ t → (1 / 2) * deriv E t ≤ M t * E t - ν * D t - κ * M t * E t) →
      ∀ t, 0 ≤ t → E t ≤ E 0) ∧
  (let vol : ℝ := 8 * Real.pi ^ 3
    let bpoly : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
      fun κ p q a b => -vol * κ * (a.2 * p - a.1 * q) * (b.2 * p - b.1 * q)
    let grad : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ :=
      fun κ p q a b =>
        (deriv (fun t => bpoly κ t q a b) p / vol, deriv (fun t => bpoly κ p t a b) q / vol)
    let nested : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
      fun κ p q a b c => bpoly κ p q (grad κ p q a b) c
    let cyclic : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
      fun κ p q a b c =>
        nested κ p q a b c + nested κ p q b c a + nested κ p q c a b
    cyclic 1 1 1 (1, 0) (0, 1) (1, 1) = 32 * Real.pi ^ 3 ∧
      ∀ κ : ℝ, κ ≠ 0 → cyclic κ 1 1 (1, 0) (0, 1) (1, 1) ≠ 0) ∧
  (let jm : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
      fun ε f x => (2 * ε)⁻¹ * ∫ t in (x - ε)..(x + ε), f t
    let reyn : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
      fun ε u x => jm ε (fun t => u t ^ 2) x - jm ε u x ^ 2
    let transp : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
      fun ε b dv dm x => jm ε (fun t => b t * dv t) x - b x * dm x
    let en : (ℝ → ℝ) → ℝ := fun u => ∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2
    (∀ C E : ℝ, Real.pi ≤ E →
      ∃ (u : ℝ → ℝ) (ε : ℝ),
        ContDiff ℝ ⊤ u ∧ Function.Periodic u (2 * Real.pi) ∧ 0 < ε ∧ ε ≤ 1 ∧
          en u ≤ E ∧ ∀ x, C * Real.sqrt ε < reyn ε u x) ∧
    (∀ C E : ℝ, Real.pi ≤ E →
      ∃ (b v : ℝ → ℝ) (ε : ℝ),
        ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ v ∧ Function.Periodic b (2 * Real.pi) ∧
          Function.Periodic v (2 * Real.pi) ∧ 0 < ε ∧ ε ≤ 1 ∧ en b ≤ E ∧ en v ≤ E ∧
          (∀ x, HasDerivAt (jm ε v) 0 x) ∧
          ∀ x, C * Real.sqrt ε < transp ε b (deriv v) (deriv (jm ε v)) x) ∧
    (∀ {K : NNReal} {u : ℝ → ℝ}, LipschitzWith K u → ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ,
      reyn ε u x ≤ (K : ℝ) ^ 2 * ε ^ 2) ∧
    (∀ {K : ℝ}, 0 ≤ K → ∀ {u : ℝ → ℝ}, Continuous u →
      (∀ x y, |u x - u y| ≤ K * |x - y| ^ (1 / 4 : ℝ)) →
      ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ, reyn ε u x ≤ K ^ 2 * Real.sqrt ε))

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
  · refine and_congr ?_ (and_congr (Iff.intro id id) (and_congr (Iff.intro id id) (and_congr (Iff.intro id id)
      (and_congr ?_ ?_))))
    · constructor
      · intro h M M' T c κ h1 h2 h3
        exact h M M' T c κ ⟨h1, h2, h3⟩
      · intro h M M' T c κ hF
        exact h M M' T c κ hF.dom hF.deriv hF.bound
    · -- the Jacobi cyclic sum, unfolded to the log's polynomial form of `B`
      simp only [jacobiatorT, nestedT, Bpoly, gradB, volT3]
    · -- the mollifier commutators, unfolded to the averaging integral
      simp only [reynoldsCommutator, transportCommutator, avgMollify, energySq]
      rfl

theorem formal_theorem : formal_claim :=
  ⟨fun _ _ _ κ u a => Bform_energy_zero κ u a,
    fun _ _ _ κ hκ u ψ h => degeneracy_fails_of_not_parallel κ hκ u ψ h,
    TetherStress.residual_scaling,
    m8_not_controlled_by_b,
    formB_ceiling,
    fun w A => abs_quadForm_le_normSq_mul_frobNorm w A,
    fun ω A M hM hωM hω hA hq heq =>
      stretching_integral_le_of_eq_L2 ω A M hM hωM hω hA hq heq,
    fun E M D ν κ hν hκ hEd hM hE hD hineq =>
      prop1_enstrophy_nonincreasing E M D ν κ hν hκ hEd hM hE hD hineq,
    ⟨jacobiatorT_counterexample, jacobiatorT_counterexample_of_kappa_ne_zero⟩,
    ⟨reynolds_commutator_not_O_sqrt_eps_of_energy,
      transport_commutator_not_O_sqrt_eps_of_energy,
      fun hu ε hε x => reynolds_le_of_lipschitz hu ε hε x,
      fun hK _u hu hhol ε hε x => reynolds_le_of_holderQuarter hK hu hhol ε hε x⟩⟩

/-- Theorem 1 of the paper, obtained through the correspondence. -/
theorem paper_theorem : paper_claim := intended_correspondence.mp formal_theorem
