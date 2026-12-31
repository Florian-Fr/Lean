import RandomThresholds.LowerFlagRootActual
import RandomThresholds.LMRelativeEventCoverage
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal Pruning PlanarEnumeration TriComplex

theorem lm_strict_firstRole_mass {β c ν ν' : ℝ} (hν : 0<ν) (hν' : ν<ν')
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
      (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n),
        (scaledParam 2 c n:ℝ)^(firstRoleCandidate (lmStrictAugmentedCandidate n) y).tests.card)≤(ν'/ν)*n := by
  have hm := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hm
  exact augmented_firstRole_weight_eventually_le (scaledParam 2 c) (lmStrictCodeSmall β)
    (fun n w=>lmDecodedCandidate w.2.2) hν hν' hm

theorem lm_good_terminal_cover_cutoff {n : ℕ} {β : ℝ}
    {Y : Set (Finset (Fin n))} {P : MergePartition (Fin n)}
    (hP : LMGoodTerminal β Y P) :
    LMSparseCovered Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n)
      (strictClassCutoff β n) := by
  refine ⟨?_,hP.2.1.2⟩
  intro V hV
  exact (hP.2.1.1 V hV).trans (by unfold strictClassCutoff; omega)

/-- The exceptional-label budget leaves two genuine singleton labels, whose
original complete-skeleton edge survives the digon quotient. -/
theorem lm_good_terminal_edge_nonempty {n : ℕ} (hn : 2≤n) {β : ℝ}
    {Y : Set (Finset (Fin n))} {P : MergePartition (Fin n)}
    (hP : LMGoodTerminal β Y P) : Nonempty (LMEdge Y P) := by
  let U := (univ : Finset (Fin n)) \ partitionExceptionalLabels P
  have hU : U.card+(partitionExceptionalLabels P).card=n := by
    unfold U
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have hExc := hP.1.2.2.2
  have hnR : 2≤(n:ℝ) := by exact_mod_cast hn
  have hU2 : 1<U.card := by
    by_contra! h
    have hh : (U.card:ℝ)≤1 := by exact_mod_cast h
    have hU' : (U.card:ℝ)+(partitionExceptionalLabels P).card=n := by exact_mod_cast hU
    linarith
  obtain ⟨u,v,hu,hv,huv⟩:=one_lt_card_iff.mp hU2
  have hu' := (mem_sdiff.mp hu).2
  have hv' := (mem_sdiff.mp hv).2
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  have make (u v : Fin n) (hlt : u<v) (hu : u∉partitionExceptionalLabels P)
      (hv : v∉partitionExceptionalLabels P) : Nonempty (LMEdge Y P) := by
    have he : K.IsEdge u v := by
      apply K.isEdge_iff.mpr
      refine ⟨{u,v},?_,by simp,by simp⟩
      apply (TopComb.LinialMeshulam.mem_lmSimplicial (by omega)).mpr
      exact ⟨insert_nonempty _ _,Or.inl (by exact card_le_two)⟩
    let e : OriginalEdge K := ⟨(u,v),hlt,he⟩
    let e' : (LMX Y).CrossEdge P.classLabel := ⟨e,by
      change P.classLabel u≠P.classLabel v
      rw [P.classLabel_of_nonexceptional hu,P.classLabel_of_nonexceptional hv]
      exact hlt.ne⟩
    exact ⟨(LMX Y).foldEdge P.classLabel e'⟩
  rcases lt_or_gt_of_ne huv with h|h
  · exact make u v h hu' hv'
  · exact make v u h hv' hu'

theorem lm_small_actual_bad_vanish {β c ε ν' : ℝ}
    (hβ : 0<β) (hc : 0<c) (hc1 : c≤1)
    (hε : 0<ε) (hslack : (256/27:ℝ)*Real.exp ε<ν') (hρ1 : ν'*c^2<1)
    (A D : ℕ) (ζ : ℝ)
    (hB : ∀ᶠ n : ℕ in atTop,1≤(lmMetricParameters A D (ν'*c^2) ζ n).B)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
      (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      (LMSmallBad β (lmMetricParameters A D (ν'*c^2) ζ n) n)) atTop (𝓝 0) := by
  have hν : 0<(256/27:ℝ)*Real.exp ε := by positivity
  have hν' := hν.trans hslack
  have hρ : 0<ν'*c^2 := by positivity
  let cap := strictRoleCap β
  let Q n := localChartCutoff n+1
  let H n := 2*(cap n)^3+10
  have hQ : ∀ᶠ n in atTop,Q n≤crudeRoleCap (β+1) n+1 :=
    (chartCutoff_le_crude hβ).mono fun n h=>Nat.add_le_add_right h 1
  have hH : ∀ᶠ n in atTop,H n≤2*(crudeRoleCap (β+1) n)^3+10 :=
    (strictRoleCap_eventually_le_crude hβ).mono fun n h=>by dsimp [H,cap]; gcongr
  have hgrid := lm_small_relative_bad_vanish hc hc1 hε hslack.le hρ1
    (show 0≤β+1 by linarith) (strictClassCutoff β) Q Q H
    (lmStrictAugmentedFamily β) lmStrictAugmentedCandidate
    (strictCutoff_le_crude hβ) hQ hQ hH
    (lm_strict_firstRole_mass hν hslack hmass)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgrid
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards [hB,eventually_ge_atTop (2:ℕ)] with n hB hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Y hY
  obtain ⟨P,hP,hbad⟩ := hY
  by_contra habs
  apply hbad
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  letI : Nonempty (LMEdge Y P) := lm_good_terminal_edge_nonempty hn hP
  let a := lmMetricParameters A D (ν'*c^2) ζ n
  have hcap : localChartCutoff n≤cap n :=
    (Nat.le_mul_of_pos_right _ (by unfold strictClassCutoff; omega : 0<strictClassCutoff β n)).trans
      (strictRoleCap_bounds β n).2
  exact lmSmallCodeExcluded_of_event Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n)
    (localChartCutoff n) a.B (strictClassCutoff β n) (cap n) (ν'*c^2) hB
    (lm_good_terminal_cover_cutoff hP) hcap (strictRoleCap_bounds β n).2
    (fun q j h=>smallBoundaryCut_of_size_violation hρ hρ1 h) habs

theorem lm_near_actual_bad_vanish {β c ε ν' ζ B : ℝ}
    (hβ : 0<β) (hc : 0<c) (hc1 : c≤1)
    (hε : 0<ε) (hslack : (256/27:ℝ)*Real.exp ε<ν') (hρ1 : ν'*c^2<1)
    (hζ : 0<ζ) (hB : 0<B) (hζsmall : ζ/2≤-(Real.log (ν'*c^2))/4)
    (A D : ℕ) (hA : 1≤A)
    (hq0 : ∀ᶠ n : ℕ in atTop,B*Real.log (n:ℝ)≤(A*logarithmicLength n:ℕ))
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
      (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      (LMNearBad β (lmMetricParameters A D (ν'*c^2) ζ n) n)) atTop (𝓝 0) := by
  have hν : 0<(256/27:ℝ)*Real.exp ε := by positivity
  let cap := strictRoleCap β
  let Q n := localChartCutoff n+1
  let H n := 2*(cap n)^3+10
  let R := metricMargin (9*A)
  have hQ : ∀ᶠ n in atTop,Q n≤crudeRoleCap (β+1) n+1 :=
    (chartCutoff_le_crude hβ).mono fun n h=>Nat.add_le_add_right h 1
  have hH : ∀ᶠ n in atTop,H n≤2*(crudeRoleCap (β+1) n)^3+10 :=
    (strictRoleCap_eventually_le_crude hβ).mono fun n h=>by dsimp [H,cap]; gcongr
  have hR : ∀ᶠ n : ℕ in atTop,Real.log (n:ℝ)≤(R n:ℝ) := by
    filter_upwards [eventually_logarithmicLength_pos] with n hl
    have h : logarithmicLength n≤R n := by
      unfold R metricMargin
      have hpow := le_self_pow₀ hl (by decide : 2≠0)
      exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega : 0<9*A))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hgrid := lm_near_relative_bad_vanish hc hc1 hε hslack.le hρ1
    (show 0≤β+1 by linarith) hζ.le hB hζsmall (strictClassCutoff β) R Q H
    (lmStrictAugmentedFamily β) lmStrictAugmentedCandidate
    (strictCutoff_le_crude hβ) hR hQ hH (lm_strict_firstRole_mass hν hslack hmass)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgrid
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards [hq0,eventually_ge_atTop (2:ℕ)] with n hq0 hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Y hY
  obtain ⟨P,hP,hbad⟩ := hY
  by_contra habs
  apply hbad
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  letI : Nonempty (LMEdge Y P) := lm_good_terminal_edge_nonempty hn hP
  let a := lmMetricParameters A D (ν'*c^2) ζ n
  exact lmNearCodeExcluded_of_event Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n)
    (localChartCutoff n) a.q0 a.R (strictClassCutoff β n) (cap n) ζ B
    (lm_good_terminal_cover_cutoff hP) (strictRoleCap_bounds β n).2
    (fun q h=>hq0.trans (by exact_mod_cast h.le)) habs

end RandomThresholds
