import RandomThresholds.LowerLMRootActual
import RandomThresholds.LowerLMRelativeActual
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal

/-- Sharp lower threshold for the actual Linial–Meshulam random two-complex:
a nontrivial fundamental group persists with high probability below
the constant sqrt(27)/16. -/
theorem lm_sharp_lower : LMLowerThreshold := by
  intro c hc hcrit
  have hc1 : c≤1 := by
    have H := (lm_subcritical_iff hc.le).mp hcrit
    change (256/27:ℝ)*c^2<1 at H
    by_contra! h
    nlinarith
  obtain ⟨β,hβ,hpart,hmass⟩ := lm_good_terminal_whp hc hcrit
  obtain ⟨δ,ν',hδ,hslack,hρ,hρ1⟩ := lm_relative_entropy_parameters hc hcrit
  let ρ := ν'*c^2
  let ζ := -(Real.log ρ)/4
  have hζ : 0<ζ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) (by norm_num)
  have hζsmall : ζ/2≤ -(Real.log (ν'*c^2))/4 := by
    change ζ/2≤ζ
    linarith
  obtain ⟨A,hA,hsched⟩ := lm_metric_schedule (B:=1) hρ hρ1 hζ
  let a := lmMetricParameters A 1 ρ ζ
  have hs := hsched 1 (by decide)
  have hq0 : ∀ᶠ n : ℕ in atTop,(1:ℝ)*Real.log (n:ℝ)≤((A*logarithmicLength n:ℕ):ℝ) :=
    hs.mono fun n h=>h.2.1
  have hN : ∀ᶠ n in atTop,(a n).lmRootSize≤localChartCutoff n :=
    hs.mono fun n h=>by
      have hroot := h.2.2
      change 3*(a n).lmRootSize≤localChartCutoff n at hroot
      omega
  apply lm_lower_from_actual_code_events hc hc1 β a (hs.mono fun n h=>h.1) hpart
  · exact lm_near_actual_bad_vanish hβ hc hc1 hδ hslack hρ1 hζ
      (by norm_num : (0:ℝ)<1) hζsmall A 1 hA hq0 hmass
  · exact lm_small_actual_bad_vanish hβ hc hc1 hδ hslack hρ1 A 1 ζ
      (hs.mono fun n h=>h.1.hB) hmass
  · exact lm_root_population_strict hc hc1 hβ hδ hslack hρ1 _ hN hmass

end RandomThresholds
