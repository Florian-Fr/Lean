import RandomThresholds.LowerFlagRootActual
import RandomThresholds.TopologyFlagActualBadProbability
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal

/-- Sharp lower threshold for the actual binomial random flag complex:
a nontrivial fundamental group persists with high probability below
the constant (4/27)^(1/3). -/
theorem flag_sharp_lower : FlagLowerThreshold := by
  intro c hc hcrit
  have hc1 : c≤1 := by
    have H := (flag_subcritical_iff hc.le).mp hcrit
    change (27/4:ℝ)*c^3<1 at H
    by_contra! h
    have hh : 1≤c^3 := by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h.le 3
    nlinarith
  obtain ⟨β,hβ,hpart,hmass⟩ := flag_good_terminal_whp hc hcrit
  obtain ⟨t,ν0,δ,ν',ht,ht',hν0,hν01,hδ,hslack,hρ,hρ1⟩ := flag_relative_entropy_parameters hc hcrit
  let ρ := ν'*c^3
  let ζ := -(Real.log ρ)/4
  have hζ : 0<ζ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) (by norm_num)
  have hζsmall : ζ/3≤ -(Real.log (ν'*c^3))/4 := by
    change ζ/3≤ζ
    linarith
  obtain ⟨A,hA,hsched⟩ := flag_metric_schedule (B:=1) hρ hρ1 hζ
  let a := flagMetricParameters A 1 ρ ζ
  have hs := hsched 1 (by decide)
  have hq0 : ∀ᶠ n : ℕ in atTop,(1:ℝ)*Real.log (n:ℝ)≤((A*logarithmicLength n:ℕ):ℝ) :=
    hs.mono fun n h=>h.2.1
  have hN : ∀ᶠ n in atTop,(a n).flagRootSize≤localChartCutoff n :=
    hs.mono fun n h=>by
      have hroot := h.2.2
      change 3*(a n).flagRootSize≤localChartCutoff n at hroot
      omega
  apply flag_lower_from_actual_code_events hc hc1 β a (hs.mono fun n h=>h.1) hpart
  · exact flag_near_actual_bad_vanish hβ hc hc1 ht ht' hν0 hν01 hδ hslack hρ1
      hζ (by norm_num : (0:ℝ)<1) hζsmall A 1 hA (by decide) hq0 hmass
  · exact flag_small_actual_bad_vanish hβ hc hc1 ht ht' hν0 hν01 hδ hslack hρ1 A 1 ζ hmass
  · exact flag_root_population_strict hc hc1 hβ ht ht' hν0 hν01 hδ hslack hρ1 _ hN hmass

end RandomThresholds
