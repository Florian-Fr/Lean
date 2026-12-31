import RandomThresholds.TopologyFlagGridCoverage

/-! Actual final flag near-surface and small-boundary bad events
vanish in the sharp subcritical range. Entropy, child mass, and code
coverage are all concrete, with no remaining stochastic premise
except the previously proved strict-merger candidate mass. -/
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory Pruning LocalGlobal TriComplex PlanarEnumeration
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

theorem flag_small_actual_bad_vanish {β c t ν δ ν' : ℝ}
    (hβ : 0<β) (hc : 0<c) (hc1 : c≤1)
    (ht : 0<t) (ht' : t<1/2) (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (hδ : 0<δ) (hslack : ν*Real.exp δ<ν') (hρ1 : ν'*c^3<1)
    (A D : ℕ) (ζ : ℝ)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
      (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      (FlagSmallBad β (flagMetricParameters A D (ν'*c^3) ζ n) n)) atTop (𝓝 0) := by
  let ν0 := ν*Real.exp δ
  have hν0 : 0<ν0 := by dsimp [ν0];positivity
  have hν' : 0<ν' := hν0.trans hslack
  have hρ : 0<ν'*c^3 := by positivity
  obtain ⟨E,hE,hTop⟩ := eventually_relative_marked_event_count
    (K:=126002) (k:=4) (b:=0) (C0:=β) (κ:=13000000) (J:=1)
    ht ht' hν hν1 hδ hβ.le (by norm_num) (by norm_num) (by norm_num)
  have hw : ∀ᶠ n : ℕ in atTop, ∀ q<flagLocalGridQ n,∀ j<flagLocalGridQ n,∀ H<flagLocalGridH n,
      (∑ x∈flagSmallGrid β (ν'*c^3) n q j H,
        (scaledParam 3 c n:ℝ)^(flagSmallGridTests β n x).card)≤
          smallBoundaryTerm 3 (ν'*c^3) c E (Real.log (n:ℝ)) (smallBoundaryPenalty β n) q j H := by
    filter_upwards [hTop,flagSmall_grid_role_scale hβ,flag_strict_firstRole_mass hν0 hslack hmass,
      eventually_ge_atTop 2] with n hT hScale hChild hn
    intro q hq j hj H hH
    unfold flagSmallGrid
    split_ifs with hact
    · rw [sum_map]
      have hbudget : flagSmallGridR q j H+j+3=3*q+H := by unfold flagSmallGridR;omega
      have hD := flagSmallCodeBudget_le q j H
      have ht := hT q (H+j+1) 0 (flagSmallCodeBudget q j H) (strictClassCutoff β n)
        (flagSmallCodeBudget_pos q j H) (by simp) (by simpa using hD) (hScale q hq j hj H hH)
      have hT' : (Nat.card (RelativeMarkedAtlas q (flagSmallCodeBudget q j H)
          (strictClassCutoff β n) 0):ℝ)≤ν0^q*Real.exp
          (E*((j:ℝ)+H+1)*smallBoundaryPenalty β n) := by
        have he : ((H+j+1:ℕ):ℝ)=(j:ℝ)+H+1 := by push_cast;ring
        rw [he] at ht
        exact ht
      exact flag_relative_small_weight (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
        j H (flagSmallGridR q j H) (by omega) hc hc1 hν0 hslack.le hbudget hact.1 hT' hChild
    · rw [sum_empty]
      unfold smallBoundaryTerm smallBoundaryWeight
      split <;> positivity
  have hZero := smallBoundary_flag_weighted_vanish hν' hc hE.le hβ.le hρ1
    flagLocalGridQ flagLocalGridQ flagLocalGridH (flagSmallGrid β (ν'*c^3))
    (flagSmallGridTests β) (Eventually.of_forall fun n q _ j _ H _ x hx=>
      flagSmallGrid_no_diag β (ν'*c^3) n q j H x hx) hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  exact flag_small_bad_subset_grid β (ν'*c^3) ζ A D n hρ hρ1
    (smallBoundaryCoefficient_pos hρ hρ1 hn)

theorem flag_near_actual_bad_vanish {β c t ν δ ν' ζ B : ℝ}
    (hβ : 0<β) (hc : 0<c) (hc1 : c≤1)
    (ht : 0<t) (ht' : t<1/2) (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (hδ : 0<δ) (hslack : ν*Real.exp δ<ν') (hρ1 : ν'*c^3<1)
    (hζ : 0<ζ) (hB : 0<B) (hζsmall : ζ/3≤-(Real.log (ν'*c^3))/4)
    (A D : ℕ) (hA : 1≤A) (hD : 1≤D)
    (hq0 : ∀ᶠ n : ℕ in atTop,B*Real.log (n:ℝ)≤(A*logarithmicLength n:ℕ))
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
      (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      (FlagNearBad β (flagMetricParameters A D (ν'*c^3) ζ n) n)) atTop (𝓝 0) := by
  let ν0 := ν*Real.exp δ
  have hν0 : 0<ν0 := by dsimp [ν0];positivity
  have hν' : 0<ν' := hν0.trans hslack
  obtain ⟨E,hE,hTop⟩ := eventually_relative_marked_event_count
    (K:=126001) (k:=4) (b:=0) (C0:=β) (κ:=13000000) (J:=16)
    ht ht' hν hν1 hδ hβ.le (by norm_num) (by norm_num) (by norm_num)
  let R n := metricMargin (8*A) n
  let L0 n := metricDisk D n
  have hw : ∀ᶠ n : ℕ in atTop, ∀ q<flagLocalGridQ n,∀ H<flagLocalGridH n,
      (∑ x∈flagNearGrid β ζ B (A*logarithmicLength n) (R n) (L0 n) n q H,
        (scaledParam 3 c n:ℝ)^(flagNearGridTests β ζ (R n) (L0 n) n x).card)≤
          nearSurfaceTerm 3 (ν'*c^3) c E 0 ζ B (Real.log (n:ℝ)) (smallBoundaryPenalty β n) q H := by
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [hTop,flagNear_grid_role_scale hβ hζ.le A D,flag_strict_firstRole_mass hν0 hslack hmass,
      eventually_ge_atTop 2,eventually_logarithmicLength_pos,hlog.eventually_ge_atTop 1] with
      n hT hScale hChild hn hl hlogn
    intro q hq H hH
    unfold flagNearGrid
    split_ifs with hact
    · rw [sum_map]
      let r := flagNearGridR ζ n q H
      let d := flagNearCodeFree q (R n) (L0 n)
      have hr : r≤3*q+H := by
        unfold r flagNearGridR
        have h := nearSurfaceBudget_le_three q hζ.le (show 0<Real.log (n:ℝ) by
          change 1≤Real.log (n:ℝ) at hlogn;linarith)
        omega
      have hFree : (d:ℝ)*Real.log (n:ℝ)≤16*q :=
        flagNear_grid_free_log hA hD hl hact.2
      have hD' := flagNearCodeBudget_le (R:=R n) (L0:=L0 n) hr
      have ht := hT q H d (flagNearCodeBudget q r (R n) (L0 n)) (strictClassCutoff β n)
        (flagNearCodeBudget_pos q r (R n) (L0 n)) hFree hD' (hScale q hq H hH)
      have hT' : (Nat.card (RelativeMarkedAtlas q (flagNearCodeBudget q r (R n) (L0 n))
          (strictClassCutoff β n) 0):ℝ)≤ν0^q*Real.exp
          (0*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*smallBoundaryPenalty β n) := by simpa only [zero_mul,zero_add] using ht
      exact flag_relative_near_weight (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
        H hn hc hc1 hν0 hslack.le hact.1 hT' hChild
    · rw [sum_empty]
      unfold nearSurfaceTerm nearSurfaceWeight
      split <;> positivity
  have hZero := nearSurface_flag_weighted_vanish hν' hc hρ1 hE.le (by norm_num : (0:ℝ)≤0)
    hζ.le hB hζsmall hβ.le flagLocalGridQ flagLocalGridH
    (fun n=>flagNearGrid β ζ B (A*logarithmicLength n) (R n) (L0 n) n)
    (fun n=>flagNearGridTests β ζ (R n) (L0 n) n)
    (Eventually.of_forall fun n q _ H _ x hx=>
      flagNearGrid_no_diag β ζ B (A*logarithmicLength n) (R n) (L0 n) n q H x hx) hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards [hq0] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  exact flag_near_bad_subset_grid β (ν'*c^3) ζ B A D n hn

end
end RandomThresholds
