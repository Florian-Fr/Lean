import RandomThresholds.RootNonnullFractions
import RandomThresholds.LocalGlobalRootPopulationFraction
import RandomThresholds.AllSquareRobustness
import RandomThresholds.LowerLMRootActual
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex TopComb.RandomGraph LocalGlobal Pruning
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ}
def lmNullRootCount (Y : Set (Finset (Fin n))) : ℕ :=
  ((triangleRoots n).filter (ActualNullTriangle Y)).card
def flagNullRootCount (G : SimpleGraph (Fin n)) : ℕ :=
  ((allSquareCopies G).filter (ActualNullSquare G)).card
theorem flag_actual_null_root_certificate (G : SimpleGraph (Fin n)) (β : ℝ)
    (P : MergePartition (Fin n)) (hP : FlagGoodTerminal β G P)
    (a : LowerMetricParameters) (ha : a.FlagOK (localChartCutoff n))
    (hnear : FlagNearSurfaceCodeExcluded G P (localChartCutoff n) a.q0 a.R a.L a.ε)
    (hsmall : FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) a.B)
    (S : Finset (Fin n)) (hS : S∈allSquareCopies G)
    (hD : Disjoint S (partitionExceptionalLabels P))
    (hnull : ActualNullSquare G S) :
    G∈flagAllRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
      (strictClassCutoff β) (fun _=>a.flagRootSize) n S := by
  obtain ⟨C,hC,hN⟩:=hnull
  have hi := root_class_injective G.cliqueComplex P (C.cycle _) S hC hD
  have hproj := flag_actual_null_root_project G P C hi hN
  have hfill := flag_good_terminal_root_compress β G P hP a ha hnear hsmall C hi hproj
  have hcert := TriComplex.ActualCycle.smallCertificate_of_null_smallFill _ _ hproj hfill
  exact ⟨(mem_filter.mp hS).1,P,hP.1.1,hP.1.2.1,hD,C,hC,hi,hcert⟩

theorem lm_null_root_count_le (Y : Set (Finset (Fin n))) (β : ℝ)
    (P : MergePartition (Fin n)) (hP : LMGoodTerminal β Y P)
    (a : LowerMetricParameters) (ha : a.LMOK (localChartCutoff n))
    (hnear : LMNearSurfaceCodeExcluded Y P (localChartCutoff n) a.q0 a.R a.ε)
    (hsmall : LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) a.B) :
    lmNullRootCount Y ≤ (triangleRootsHit (partitionExceptionalLabels P)).card+
      (realizedRoots (triangleRoots n) (lmActualRootEvent
        (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
        (strictClassCutoff β) (fun _=>a.lmRootSize) n) Y).card := by
  unfold lmNullRootCount
  refine (card_le_card (t:=(triangleRootsHit (partitionExceptionalLabels P)) ∪ _ ) ?_).trans (card_union_le _ _)
  intro S hS
  obtain ⟨hS,hnull⟩:=mem_filter.mp hS
  by_cases hD : Disjoint S (partitionExceptionalLabels P)
  · exact mem_union_right _ (mem_filter.mpr ⟨hS,lm_actual_null_root_certificate Y β P hP a ha hnear hsmall S hD hnull⟩)
  · apply mem_union_left
    exact mem_filter.mpr ⟨hS,Finset.not_disjoint_iff_nonempty_inter.mp hD⟩

theorem flag_null_root_count_le (G : SimpleGraph (Fin n)) (β : ℝ)
    (P : MergePartition (Fin n)) (hP : FlagGoodTerminal β G P)
    (a : LowerMetricParameters) (ha : a.FlagOK (localChartCutoff n))
    (hnear : FlagNearSurfaceCodeExcluded G P (localChartCutoff n) a.q0 a.R a.L a.ε)
    (hsmall : FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) a.B) :
    flagNullRootCount G ≤ (allSquareCopiesHit G (partitionExceptionalLabels P)).card+
      (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (flagAllRootEvent
        (fun n G=>flagMergerObstruction G (localChartCutoff n))
        (strictClassCutoff β) (fun _=>a.flagRootSize) n) G).card := by
  unfold flagNullRootCount
  refine (card_le_card (t:=(allSquareCopiesHit G (partitionExceptionalLabels P)) ∪ _ ) ?_).trans (card_union_le _ _)
  intro S hS
  obtain ⟨hS,hnull⟩:=mem_filter.mp hS
  by_cases hD : Disjoint S (partitionExceptionalLabels P)
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hS).1,
      flag_actual_null_root_certificate G β P hP a ha hnear hsmall S hS hD hnull⟩)
  · apply mem_union_left
    exact mem_filter.mpr ⟨hS,Finset.not_disjoint_iff_nonempty_inter.mp hD⟩

theorem flag_root_population_strict_delta {c β t ν0 ε ν' δ : ℝ}
    (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (ht : 0<t) (ht' : t<1/2) (hν0 : ν0=(fuseZ t)⁻¹) (hν01 : 1≤ν0)
    (hε : 0<ε) (hν' : ν0*Real.exp ε<ν') (hρ : ν'*c^3<1)
    (hδ : 0<δ) (N : ℕ→ℕ) (hN : ∀ᶠ n in atTop,N n≤localChartCutoff n)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
        (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | δ*((n : ℝ)^4*(scaledParam 3 c n : ℝ)^4) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagAllRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
            (strictClassCutoff β) N n) G).card}) atTop (𝓝 0) := by
  have hν : 0<ν0*Real.exp ε := by positivity
  have hmass' := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hmass'
  have hchild := augmented_firstRole_weight_eventually_le (scaledParam 3 c) (flagStrictCodeSmall β)
    (fun _ w=>w.2.2) hν hν' hmass'
  let κ (n : ℕ) := {w // w∈flagStrictAugmentedFamily β n}
  let F (n : ℕ) : Finset (κ n) := univ
  let C (n : ℕ) (w : κ n) := flagStrictAugmentedCandidate n w.val
  have hchild' : ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 3 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card) ≤ 
        (ν'/(ν0*Real.exp ε))*n := by
    filter_upwards [hchild] with n hn
    rw [firstRoleCandidates_weight] at hn ⊢
    change (∑ y : κ n,((flagStrictAugmentedCandidate n y.val).labels.card:ℝ)*
      (scaledParam 3 c n:ℝ)^(flagStrictAugmentedCandidate n y.val).tests.card) ≤ _
    rw [←Finset.sum_attach] at hn
    exact hn
  apply flag_all_root_population_relative_delta ht ht' hν0 hν01 hε hν'.le hc hc1 hρ
    (show 0≤β+1 by linarith) hδ (fun n G=>flagMergerObstruction G (localChartCutoff n))
    (strictClassCutoff β) N F C
    (strictCutoff_le_crude hβ)
    (by filter_upwards [hN,chartCutoff_le_crude hβ] with n hn hcap; exact hn.trans hcap)
    (Eventually.of_forall fun n w _=>flag_strict_augmented_internal β n w.val w.property) _ hchild'
  filter_upwards with n
  intro G P hcert hsmall V hV
  obtain ⟨w,hw,hl,_,_,ht⟩ := (flag_certified_small_covered β G P hcert hsmall).2 V hV
  exact ⟨⟨w,hw⟩,mem_univ _,hl,ht⟩

theorem lm_root_population_strict_delta {c β ε ν' δ : ℝ}
    (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (hε : 0<ε) (hν' : (256/27:ℝ)*Real.exp ε<ν') (hρ : ν'*c^2<1)
    (hδ : 0<δ) (N : ℕ→ℕ) (hN : ∀ᶠ n in atTop,N n≤localChartCutoff n)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
        (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | δ*(n:ℝ)^3 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
            (strictClassCutoff β) N n) Y).card}) atTop (𝓝 0) := by
  have hν : 0<(256/27:ℝ)*Real.exp ε := by positivity
  have hmass' := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hmass'
  have hchild := augmented_firstRole_weight_eventually_le (scaledParam 2 c) (lmStrictCodeSmall β)
    (fun _ w=>lmDecodedCandidate w.2.2) hν hν' hmass'
  apply lm_actual_root_population_relative_delta hε hν'.le hc hc1 hρ
    (show 0≤β+1 by linarith) hδ (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
    (strictClassCutoff β) N (lmStrictAugmentedFamily β) lmStrictAugmentedCandidate
    (strictCutoff_le_crude hβ)
    (by filter_upwards [hN,chartCutoff_le_crude hβ] with n hn hcap; exact hn.trans hcap)
    _ hchild
  filter_upwards with n
  intro Y P hcert hsmall
  have h := lm_certified_small_covered β Y P hcert hsmall
  refine ⟨?_,h.2⟩
  intro V hV
  exact (h.1 V hV).trans (by unfold strictClassCutoff; omega)

#print axioms lm_null_root_count_le
#print axioms flag_null_root_count_le
#print axioms flag_root_population_strict_delta
#print axioms lm_root_population_strict_delta
end
end RandomThresholds
