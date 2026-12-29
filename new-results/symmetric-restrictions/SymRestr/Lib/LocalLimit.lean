module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The local limit argument

`SymRestr.tendsto_integral_local_limit`: let `ψ_a` be functions on a neighbourhood `B` of zero in a
space of dimension `n`, and let `A_a → ∞`. Suppose that `|ψ_a(θ)| ≤ exp(-A_a q(θ))` on `B` and
`ψ_a(θ) = exp(-½ A_a Q(θ) + O(A_a |θ|³))` near zero, where `q` and `Q` are homogeneous of degree 2,
and let `W` be a weight with the leading term `P` of degree `N` at zero. Then
`A_a^{(n+N)/2} ∫_B ψ_a W → ∫ exp(-Q/2) P`. It is used for Theorems D and E of the manuscript.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Module

namespace SymRestr

/-- **The local limit argument.** The hypotheses `h_decay` and `h_near` are the decay and the
expansion of the functions `ψ_a`, and `hW_lim`, `hW_bound` describe the weight `W` near zero. -/
theorem tendsto_integral_local_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : Type*} {L : Filter α} [L.IsCountablyGenerated] {A : α → ℝ} (hA : Tendsto A L atTop)
    {B : Set E} (hB : MeasurableSet B) (hB0 : B ∈ 𝓝 0) {ψ : α → E → ℂ}
    (hψ : ∀ᶠ a in L, Continuous (ψ a)) {Q q : E → ℝ} (hQ : ∀ (s : ℝ) θ, Q (s • θ) = s ^ 2 * Q θ)
    (hq : ∀ (s : ℝ) θ, q (s • θ) = s ^ 2 * q θ)
    (h_decay : ∀ᶠ a in L, ∀ θ ∈ B, ‖ψ a θ‖ ≤ Real.exp (-(A a * q θ))) {r K : ℝ} (hr : 0 < r)
    (h_near : ∀ᶠ a in L, ∀ θ : E, ‖θ‖ ≤ r → ∃ R : ℂ, ‖R‖ ≤ K * ‖θ‖ ^ 3 * A a ∧
      ψ a θ = Complex.exp (-(A a * Q θ : ℝ) / 2 + R))
    {W P : E → ℂ} (hW : Continuous W) {P' : E → ℝ} {N : ℕ}
    (hW_lim : ∀ w, Tendsto (fun s : ℝ => (s : ℂ) ^ N * W (s⁻¹ • w)) atTop (𝓝 (P w)))
    (hW_bound : ∀ s : ℝ, 0 < s → ∀ w, ‖(s : ℂ) ^ N * W (s⁻¹ • w)‖ ≤ P' w)
    (hint : Integrable (fun w => P' w * Real.exp (-q w)) μ) :
    Tendsto (fun a => ((√(A a) ^ (finrank ℝ E + N) : ℝ) : ℂ) * ∫ θ in B, ψ a θ * W θ ∂μ) L
      (𝓝 (∫ w, Complex.exp (-(Q w : ℂ) / 2) * P w ∂μ)) := by
  let s (a : α) : ℝ := √(A a)
  have hs : Tendsto s L atTop := Real.tendsto_sqrt_atTop.comp hA
  have hs0 : ∀ᶠ a in L, 0 < s a := hs.eventually_gt_atTop 0
  have hsA : ∀ᶠ a in L, s a ^ 2 = A a :=
    (hA.eventually_ge_atTop 0).mono fun a h => Real.sq_sqrt h
  let F (a : α) (w : E) : ℂ :=
    (s a : ℂ) ^ N * B.indicator (fun θ => ψ a θ * W θ) ((s a)⁻¹ • w)
  -- the substitution `θ = w / √A`
  have h1 : ∀ᶠ a in L, ∫ w, F a w ∂μ =
      ((√(A a) ^ (finrank ℝ E + N) : ℝ) : ℂ) * ∫ θ in B, ψ a θ * W θ ∂μ := by
    filter_upwards [hs0] with a ha
    rw [integral_const_mul, Measure.integral_comp_smul μ _ (s a)⁻¹, integral_indicator hB,
      inv_pow, inv_inv, abs_of_pos (by positivity), Complex.real_smul]
    push_cast
    ring
  refine Tendsto.congr' h1 (tendsto_integral_filter_of_dominated_convergence
    (fun w => P' w * Real.exp (-q w)) ?_ ?_ hint (.of_forall fun w => ?_))
  · filter_upwards [hψ] with a ha
    have h2 : Measurable (B.indicator fun θ => ψ a θ * W θ) :=
      ((ha.mul hW).measurable).indicator hB
    exact ((h2.comp (measurable_const_smul _)).const_mul _).aestronglyMeasurable
  · filter_upwards [hs0, hsA, h_decay] with a ha1 ha2 ha3
    refine .of_forall fun w => ?_
    have h0 : 0 ≤ P' w := (norm_nonneg _).trans (hW_bound 1 one_pos w)
    by_cases h : (s a)⁻¹ • w ∈ B
    · have h2 := ha3 _ h
      rw [hq, ← ha2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha1.ne', one_pow, one_mul] at h2
      calc ‖F a w‖ = ‖(s a : ℂ) ^ N * W ((s a)⁻¹ • w)‖ * ‖ψ a ((s a)⁻¹ • w)‖ := by
            simp only [F, Set.indicator_of_mem h]
            rw [← norm_mul]
            congr 1
            ring
        _ ≤ P' w * Real.exp (-q w) :=
            mul_le_mul (hW_bound _ ha1 w) h2 (norm_nonneg _) h0
    · simp only [F, Set.indicator_of_notMem h, mul_zero, norm_zero]
      positivity
  · have h2 : Tendsto (fun a => (s a)⁻¹ • w) L (𝓝 0) := by
      simpa using hs.inv_tendsto_atTop.smul_const w
    have h3 : ∀ᶠ a in L, ‖(s a)⁻¹ • w‖ ≤ r :=
      (h2.norm.eventually_le_const (by simpa using hr))
    have h4 : Tendsto (fun a => ψ a ((s a)⁻¹ • w)) L (𝓝 (Complex.exp (-(Q w : ℂ) / 2))) := by
      -- the remainder in the exponent is `O(1 / √A)`
      have h5 : ∀ᶠ a in L, ∃ R : ℂ, ‖R‖ ≤ K * ‖w‖ ^ 3 * (s a)⁻¹ ∧
          ψ a ((s a)⁻¹ • w) = Complex.exp (-(Q w : ℂ) / 2 + R) := by
        filter_upwards [hs0, hsA, h_near, h3] with a ha1 ha2 ha3 ha4
        obtain ⟨R, hR, h⟩ := ha3 _ ha4
        refine ⟨R, hR.trans (le_of_eq ?_), ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha1), ← ha2]
          field_simp
        · rw [h, hQ, ← ha2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha1.ne', one_pow, one_mul]
      have h6 : ∀ a, ∃ R : ℂ, (∃ R : ℂ, ‖R‖ ≤ K * ‖w‖ ^ 3 * (s a)⁻¹ ∧
          ψ a ((s a)⁻¹ • w) = Complex.exp (-(Q w : ℂ) / 2 + R)) →
          ‖R‖ ≤ K * ‖w‖ ^ 3 * (s a)⁻¹ ∧
          ψ a ((s a)⁻¹ • w) = Complex.exp (-(Q w : ℂ) / 2 + R) := fun a => by
        by_cases h : ∃ R : ℂ, ‖R‖ ≤ K * ‖w‖ ^ 3 * (s a)⁻¹ ∧
          ψ a ((s a)⁻¹ • w) = Complex.exp (-(Q w : ℂ) / 2 + R)
        · exact h.imp fun _ h' _ => h'
        · exact ⟨0, fun h' => absurd h' h⟩
      choose R hR using h6
      have h7 : Tendsto R L (𝓝 0) := by
        refine squeeze_zero_norm' (h5.mono fun a h => (hR a h).1) ?_
        simpa using hs.inv_tendsto_atTop.const_mul (K * ‖w‖ ^ 3)
      have h8 : Tendsto (fun a => Complex.exp (-(Q w : ℂ) / 2 + R a)) L
          (𝓝 (Complex.exp (-(Q w : ℂ) / 2 + 0))) :=
        (Complex.continuous_exp.tendsto _).comp (h7.const_add _)
      rw [add_zero] at h8
      exact h8.congr' (h5.mono fun a h => (hR a h).2.symm)
    have h5 := h4.mul ((hW_lim w).comp hs)
    refine h5.congr' ?_
    filter_upwards [h2 hB0] with a ha
    have ha : (s a)⁻¹ • w ∈ B := ha
    simp only [F, Set.indicator_of_mem ha, Function.comp_apply]
    ring

end SymRestr
