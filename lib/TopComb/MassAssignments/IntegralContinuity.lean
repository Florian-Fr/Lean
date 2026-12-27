module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Continuity of integrals with a parameter in an arbitrary topological space

Let `μ` be a finite measure on a space `Ω` that is inner regular for compact sets, and let `F t`,
`t ∈ T`, be a family of functions on `Ω` that is dominated near `t₀` by an integrable function. The
dominated convergence theorem gives the continuity of `t ↦ ∫ F t dμ` at `t₀` if `t₀` has a countable
base of neighbourhoods. For an arbitrary space `T` the same conclusion holds if, for almost every
`x`, the map `(t, x) ↦ F t x` is continuous at `(t₀, x)` in both variables together
(`TopComb.MassAssignments.continuousAt_integral_of_ae_continuousAt`): the convergence is uniform on
a compact set whose complement has small measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace TopComb.MassAssignments

variable {T Ω G : Type*} [TopologicalSpace T] [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Continuity of integrals with a parameter.** Let the functions `F t` be dominated by an
integrable function for `t` near `t₀`, and let `(t, x) ↦ F t x` be continuous at `(t₀, x)` for
almost every `x`. Then `t ↦ ∫ F t dμ` is continuous at `t₀`. The space of parameters is an arbitrary
topological space. -/
theorem continuousAt_integral_of_ae_continuousAt {F : T → Ω → G} {t₀ : T} {bound : Ω → ℝ}
    (hF : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ)
    (hle : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x ∂μ, ‖F t x‖ ≤ bound x) (hbound : Integrable bound μ)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (uncurry F) (t₀, x)) :
    ContinuousAt (fun t => ∫ x, F t x ∂μ) t₀ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- A set of small measure on which the bound has a small integral.
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hbound.2.ne
    (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity)).ne'
  obtain ⟨N, hNc, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  obtain ⟨K, hKN, hK, hKδ⟩ := hN.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hδ.ne'
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKc : μ Kᶜ < δ := by
    refine lt_of_le_of_lt ?_ hKδ
    calc μ Kᶜ ≤ μ (N ∪ Nᶜ \ K) := measure_mono fun x hx => by
          by_cases h : x ∈ N
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩
      _ ≤ μ N + μ (Nᶜ \ K) := measure_union_le _ _
      _ = μ (Nᶜ \ K) := by rw [hN0, zero_add]
  have hsmall : ∫ x in Kᶜ, bound x ∂μ < ε / 4 := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_integral_le_lintegral_norm _) ?_
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    simp_rw [ofReal_norm]
    exact hδ' _ hKc
  -- Uniform convergence on the compact set.
  set m := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  set η := ε / (4 * (m + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hunif : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ‖F t x - F t₀ x‖ < η := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx' : ContinuousAt (uncurry F) (t₀, x) := by
      by_contra h
      exact hKN hx (hNc h)
    have h1 : ∀ᶠ z : T × Ω in 𝓝 (t₀, x), ‖uncurry F z - F t₀ x‖ < η / 2 := by
      have := Metric.tendsto_nhds.1 hx' (η / 2) (by positivity)
      simpa only [dist_eq_norm, uncurry_apply_pair] using this
    have h2 : Tendsto (fun z : T × Ω => (t₀, z.2)) (𝓝 (t₀, x)) (𝓝 (t₀, x)) :=
      (continuous_const.prodMk continuous_snd).tendsto (t₀, x)
    filter_upwards [h1, h2.eventually h1] with z hz hz'
    calc ‖F z.1 z.2 - F t₀ z.2‖ = ‖(uncurry F z - F t₀ x) - (F t₀ z.2 - F t₀ x)‖ := by
          rw [sub_sub_sub_cancel_right]; rfl
      _ ≤ ‖uncurry F z - F t₀ x‖ + ‖F t₀ z.2 - F t₀ x‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add hz hz'
      _ = η := add_halves η
  have hF₀ := hF.self_of_nhds
  have hle₀ := hle.self_of_nhds
  have hi₀ : Integrable (F t₀) μ := hbound.mono' hF₀ hle₀
  filter_upwards [hF, hle, hunif] with t ht hlet hut
  have hi : Integrable (F t) μ := hbound.mono' ht hlet
  rw [dist_eq_norm, ← integral_sub hi hi₀]
  have hig : Integrable (fun x => η + Kᶜ.indicator (fun x => 2 * bound x) x) μ :=
    (integrable_const η).add ((hbound.const_mul 2).indicator hKm.compl)
  calc ‖∫ x, F t x - F t₀ x ∂μ‖ ≤ ∫ x, η + Kᶜ.indicator (fun x => 2 * bound x) x ∂μ := by
        refine norm_integral_le_of_norm_le hig ?_
        filter_upwards [hlet, hle₀] with x h1 h2
        by_cases hx : x ∈ K
        · rw [indicator_of_notMem (by simpa using hx), add_zero]
          exact (hut x hx).le
        · rw [indicator_of_mem hx]
          have := norm_sub_le (F t x) (F t₀ x)
          linarith
    _ = m * η + 2 * ∫ x in Kᶜ, bound x ∂μ := by
        rw [integral_add (integrable_const η) ((hbound.const_mul 2).indicator hKm.compl),
          integral_const, smul_eq_mul, integral_indicator hKm.compl, integral_const_mul]
    _ < ε := by
        have h1 : m * η ≤ ε / 4 := by
          rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

end TopComb.MassAssignments
