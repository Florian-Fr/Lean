import RandomThresholds.FlagLowerExact
import RandomThresholds.LMLowerExact
import RandomThresholds.FlagUpperExact
import RandomThresholds.LMUpperExact
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

theorem flag_sc_subcritical {c : ℝ} (hc : 0<c) (hcrit : c<flagCritical) :
    Tendsto (fun n : ℕ =>
      (flagGraphLaw n (scaledParam 3 c n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 0) := by
  have hz := complement_probability_zero (fun n=>flagGraphLaw n (scaledParam 3 c n))
    FlagNontrivialPi1 (flag_sharp_lower c hc hcrit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards with n
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG hNontriv
  letI : SimplyConnectedSpace G.cliqueComplex.Realization := hG
  obtain ⟨x,hx⟩ := hNontriv
  exact (not_nontrivial_iff_subsingleton.mpr (inferInstance :
    Subsingleton (FundamentalGroup G.cliqueComplex.Realization x))) hx

theorem lm_sc_subcritical {c : ℝ} (hc : 0<c) (hcrit : c<lmCritical) :
    Tendsto (fun n : ℕ =>
      (lmLaw n (scaledParam 2 c n)).real
        {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 0) := by
  have hz := complement_probability_zero (fun n=>lmLaw n (scaledParam 2 c n))
    LMNontrivialPi1 (lm_sharp_lower c hc hcrit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards with n
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Y hY hNontriv
  letI : SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization := hY
  obtain ⟨x,hx⟩ := hNontriv
  exact (not_nontrivial_iff_subsingleton.mpr (inferInstance :
    Subsingleton (FundamentalGroup (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization x))) hx

/-- Exact sharp simple-connectivity thresholds of the binomial random
flag complex and the Linial–Meshulam random two-complex. The strictly
subcritical and supercritical constants are covered; no assertion is
made at either critical constant. -/
theorem sharp_random_simple_connectivity_thresholds :
    (∀ c : ℝ,0<c→c<(4/27:ℝ)^(1/3:ℝ) →
      Tendsto (fun n : ℕ=>(flagGraphLaw n (scaledParam 3 c n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 0)) ∧
    (∀ c : ℝ,(4/27:ℝ)^(1/3:ℝ)<c →
      Tendsto (fun n : ℕ=>(flagGraphLaw n (scaledParam 3 c n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1)) ∧
    (∀ c : ℝ,0<c→c<Real.sqrt 27/16 →
      Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
        {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 0)) ∧
    (∀ c : ℝ,Real.sqrt 27/16<c →
      Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
        {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 1)) :=
  ⟨fun _ hc hcrit=>flag_sc_subcritical hc hcrit,flag_sharp_upper,
    fun _ hc hcrit=>lm_sc_subcritical hc hcrit,LMUpperExact.lm_sharp_upper⟩

end RandomThresholds
