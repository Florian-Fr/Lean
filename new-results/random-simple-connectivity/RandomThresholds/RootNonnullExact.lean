import RandomThresholds.RootNonnullProbability
namespace RandomThresholds
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
open LocalGlobal

/-- For every fixed positive subcritical density multiplier, and every
positive error fraction, the population of null chordless squares among
all three possible cyclic patterns on each four-set is negligible compared
with n⁴p⁴. Null means the genuine loop class in the geometric realization. -/
theorem flag_all_but_negligible_squares_nonnull {c η : ℝ}
    (hc : 0<c) (hcrit : c<flagCritical) (hη : 0<η) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | η*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) ≤ (flagNullRootCount G:ℝ)}) atTop (𝓝 0) := by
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
  apply flag_null_roots_from_actual_events hc hc1 hη a (hs.mono fun n h=>h.1) hpart
  · exact flag_near_actual_bad_vanish hβ hc hc1 ht ht' hν0 hν01 hδ hslack hρ1
      hζ (by norm_num : (0:ℝ)<1) hζsmall A 1 hA (by decide) hq0 hmass
  · exact flag_small_actual_bad_vanish hβ hc hc1 ht ht' hν0 hν01 hδ hslack hρ1 A 1 ζ hmass
  · exact flag_root_population_strict_delta hc hc1 hβ ht ht' hν0 hν01 hδ hslack hρ1 (by positivity) _ hN hmass
  · exact flag_small_partition_exception_whp β c hmass (by positivity)


/-- The corresponding actual topological absent-triangle population is o(n³). -/
theorem lm_all_but_negligible_triangles_nonnull {c η : ℝ}
    (hc : 0<c) (hcrit : c<lmCritical) (hη : 0<η) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | η*(n:ℝ)^3 ≤ (lmNullRootCount Y:ℝ)}) atTop (𝓝 0) := by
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
  apply lm_null_roots_from_actual_events hη a (hs.mono fun n h=>h.1) hpart
  · exact lm_near_actual_bad_vanish hβ hc hc1 hδ hslack hρ1 hζ
      (by norm_num : (0:ℝ)<1) hζsmall A 1 hA hq0 hmass
  · exact lm_small_actual_bad_vanish hβ hc hc1 hδ hslack hρ1 A 1 ζ
      (hs.mono fun n h=>h.1.hB) hmass
  · exact lm_root_population_strict_delta hc hc1 hβ hδ hslack hρ1 (by positivity) _ hN hmass
  · exact lm_small_partition_exception_whp β c hmass (by positivity)


#print axioms flag_all_but_negligible_squares_nonnull
#print axioms lm_all_but_negligible_triangles_nonnull
end
end RandomThresholds
