import RandomThresholds.FlagStrictProbability
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal Pruning TopComb.RandomGraph

theorem flag_small_partition_exception_whp (β c : ℝ)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
        (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0<ε) :
    WHP (scaledParam 3 c) (fun n G => ∀ P : MergePartition (Fin n),
      PartitionCertified (flagMergerObstruction G (localChartCutoff n)) P →
      PartitionSmall (strictClassCutoff β n) P →
      ((partitionExceptionalLabels P).card : ℝ) ≤ ε*(n:ℝ)) := by
  have hz := realized_candidate_labels_fraction_vanish
    (V:=fun n=>Fin n) (ι:=fun n=>Sym2 (Fin n))
    (fun _=>Set.univ) (scaledParam 3 c) (flagStrictCodeSmall β) (fun _ w=>w.2.2)
    (fun _ _ _=>Set.subset_univ _) (by filter_upwards [eventually_gt_atTop 0] with n hn; simpa using hn)
    (by simpa using hmass) hε
  apply whp_iff_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _=>measureReal_nonneg) (Eventually.of_forall fun n=>?_ )
  change (flagGraphLaw n (scaledParam 3 c n)).real _ ≤ _
  rw [flagGraphLaw,←bernoulli_all_map_graph,measureReal_def,Measure.map_apply
    (measurable_of_finite _) (Set.toFinite _).measurableSet,←measureReal_def]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change ¬ _ at hω
  by_contra hbad
  apply hω
  intro P hcert hs
  have hsub := partitionExceptionalLabels_subset _ _ P hcert hs
  have hcover : ∀ A ∈ smallCandidateSets (flagMergerObstruction (SimpleGraph.fromEdgeSet ω)
      (localChartCutoff n)) (strictClassCutoff β n), ∃ w ∈ flagStrictCodeSmall β n,
      A=w.2.2.labels ∧ ω∈testEvent w.2.2.tests := by
    intro A hA
    let B := fun q W h=>BoundedMarkedMergerAtlas flagMergerAtlasConstant (strictRoleCap β n) q W h
    letI (q W h : ℕ) : Fintype (B q W h) := Fintype.ofFinite _
    obtain ⟨w,hw,hl,hr⟩ := flag_small_bin_coverage (SimpleGraph.fromEdgeSet ω)
      (localChartCutoff n) (strictClassCutoff β n) (strictRoleCap β n)
      (strictRoleCap_bounds β n).1 B (flagStrictDecode n (strictRoleCap β n))
      (fun F T h hq hH=>flag_top_eligible_bounded_atlas _ F T h hq hH) hA
    exact ⟨w,hw,hl,fun e he => by have hh:=hr e he; rw [SimpleGraph.edgeSet_fromEdgeSet] at hh; exact hh.1⟩
  have hcard := card_le_card (hsub.trans (all_small_candidates_covered_by_test_family _ _ _ _ _ hcover))
  have hh : ((partitionExceptionalLabels P).card : ℝ) ≤ (realizedCandidateLabels (flagStrictCodeSmall β n) (fun w=>w.2.2) ω).card := by exact_mod_cast hcard
  exact hh.trans (le_of_lt (lt_of_not_ge (by simpa using hbad)))

theorem lm_small_partition_exception_whp (β c : ℝ)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
        (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∀ P : MergePartition (Fin n),
        PartitionCertified (lmMergerObstruction Y (localChartCutoff n) (fun _=>0)) P →
        PartitionSmall (strictClassCutoff β n) P →
        ((partitionExceptionalLabels P).card : ℝ) ≤ ε*(n:ℝ)}) atTop (𝓝 1) := by
  have hz := realized_candidate_labels_fraction_vanish
    (V:=fun n=>Fin n) (ι:=fun n=>Finset (Fin n))
    (fun n=>{t : Finset (Fin n) | t.card=3}) (scaledParam 2 c) (lmStrictCodeSmall β)
    (fun _ w=>lmDecodedCandidate w.2.2)
    (fun _ w _=>lmDecodedCandidate_tests_valid w.2.2)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; simpa using hn)
    (by simpa using hmass) hε
  refine tendsto_prob_one_of_bad (fun n=>lmLaw n (scaledParam 2 c n)) _ _
    (fun _=>(Set.toFinite _).measurableSet) hz (Eventually.of_forall fun n=>?_ )
  intro Y hY
  by_contra hbad
  apply hY
  intro P hcert hs
  have hsub := partitionExceptionalLabels_subset _ _ P hcert hs
  have hcover : ∀ A ∈ smallCandidateSets (lmMergerObstruction Y
      (localChartCutoff n) (fun _=>0)) (strictClassCutoff β n), ∃ w ∈ lmStrictCodeSmall β n,
      A=(lmDecodedCandidate w.2.2).labels ∧ Y∈testEvent (lmDecodedCandidate w.2.2).tests := by
    intro A hA
    let B := fun q W h=>BoundedOrdinaryMergerAtlas 2000000 (strictRoleCap β n) q W h
    letI (q W h : ℕ) : Fintype (B q W h) := Fintype.ofFinite _
    exact lm_small_bin_coverage Y (localChartCutoff n) (strictClassCutoff β n) (strictRoleCap β n)
      (fun _=>0) (strictRoleCap_bounds β n).1 B (lmStrictDecode n (strictRoleCap β n))
      (fun _ _ h hq hH=>lm_strict_bounded_supplier Y h hq hH) hA
  have hcard := card_le_card (hsub.trans (all_small_candidates_covered_by_test_family _ _ _ _ _ hcover))
  have hh : ((partitionExceptionalLabels P).card : ℝ) ≤
      (realizedCandidateLabels (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) Y).card := by exact_mod_cast hcard
  exact hh.trans (le_of_lt (lt_of_not_ge (by simpa using hbad)))

end RandomThresholds
