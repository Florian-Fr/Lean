import RandomThresholds.RootNonnullCounts
import RandomThresholds.StrictExceptionFraction
import RandomThresholds.FlagLowerExact
import RandomThresholds.LMLowerExact
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex TopComb.RandomGraph LocalGlobal Pruning
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- The actual bad-root count in the original topology is o(n³) in probability. -/
theorem lm_null_roots_from_actual_events {c β δ : ℝ} (_hδ : 0<δ)
    (a : ℕ→LowerMetricParameters)
    (hmetric : ∀ᶠ n in atTop,(a n).LMOK (localChartCutoff n))
    (hterminal : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P,LMGoodTerminal β Y P}) atTop (𝓝 1))
    (hnear : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMNearBad β (a n) n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMSmallBad β (a n) n)) atTop (𝓝 0))
    (hroot : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (δ/2)*(n : ℝ)^3 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
            (strictClassCutoff β) (fun n=>(a n).lmRootSize) n) Y).card})
      atTop (𝓝 0))
    (hex : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∀ P : MergePartition (Fin n),
        PartitionCertified (lmMergerObstruction Y (localChartCutoff n) (fun _=>0)) P →
        PartitionSmall (strictClassCutoff β n) P →
        ((partitionExceptionalLabels P).card : ℝ) ≤ (δ/2)*(n:ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | δ*(n:ℝ)^3 ≤ (lmNullRootCount Y:ℝ)}) atTop (𝓝 0) := by
  let μ := fun n=>lmLaw n (scaledParam 2 c n)
  let G0 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P}
  let G1 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P ∧
    LMNearSurfaceCodeExcluded Y P (localChartCutoff n) (a n).q0 (a n).R (a n).ε}
  let G2 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P ∧
    LMNearSurfaceCodeExcluded Y P (localChartCutoff n) (a n).q0 (a n).R (a n).ε ∧
    LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) (a n).B}
  have hG1 : Tendsto (fun n => (μ n).real (G1 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G0 _ _ hterminal hnear
    filter_upwards with n
    intro Y hY
    obtain ⟨P,hP⟩ := hY.1
    refine ⟨P,hP,?_⟩
    by_contra H
    exact hY.2 ⟨P,hP,H⟩
  have hG2 : Tendsto (fun n => (μ n).real (G2 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G1 _ _ hG1 hsmall
    filter_upwards with n
    intro Y hY
    obtain ⟨P,hP,hN⟩ := hY.1
    refine ⟨P,hP,hN,?_⟩
    by_contra H
    exact hY.2 ⟨P,hP,H⟩
  let X (n : ℕ) : Set (Set (Finset (Fin n))) :=
    {Y | ∀ P : MergePartition (Fin n),
        PartitionCertified (lmMergerObstruction Y (localChartCutoff n) (fun _=>0)) P →
        PartitionSmall (strictClassCutoff β n) P →
        ((partitionExceptionalLabels P).card : ℝ) ≤ (δ/2)*(n:ℝ)}
  let R (n : ℕ) : Set (Set (Finset (Fin n))) :=
    {Y | (δ/2)*(n : ℝ)^3 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
            (strictClassCutoff β) (fun n=>(a n).lmRootSize) n) Y).card}
  have hbad := negligible_union μ (fun n=>(G2 n)ᶜ) (fun n=>(X n)ᶜ)
    (complement_probability_zero μ G2 hG2) (complement_probability_zero μ X hex)
  have hbad' := negligible_union μ _ R hbad hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad'
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards [hmetric] with n ha
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Y hY
  by_contra H
  have hgood : Y∈G2 n := by by_contra hn; exact H (Or.inl (Or.inl hn))
  have hX : Y∈X n := by by_contra hn; exact H (Or.inl (Or.inr hn))
  have hR : Y∉R n := fun h=>H (Or.inr h)
  obtain ⟨P,hP,hN,hS⟩:=hgood
  have hcount := lm_null_root_count_le Y β P hP (a n) ha hN hS
  have hExc := hX P hP.1.1 hP.1.2.1
  have hTouch : ((triangleRootsHit (partitionExceptionalLabels P)).card:ℝ)≤(δ/2)*(n:ℝ)^3 := by
    have ht : ((triangleRootsHit (partitionExceptionalLabels P)).card:ℝ)≤
      ((partitionExceptionalLabels P).card:ℝ)*(n:ℝ)^2 := by exact_mod_cast triangleRootsHit_bound _
    exact ht.trans (by calc
      _≤(δ/2)*(n:ℝ)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hExc (by positivity)
      _=_ := by ring)
  change ¬ (δ/2)*(n:ℝ)^3≤_ at hR
  have hR' := lt_of_not_ge hR
  have hcount' := (Nat.cast_le (α:=ℝ)).mpr hcount
  push_cast at hcount'
  change δ*(n:ℝ)^3≤(lmNullRootCount Y:ℝ) at hY
  have hR'' : ((realizedRoots (triangleRoots n)
      (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
        (strictClassCutoff β) (fun _=>(a n).lmRootSize) n) Y).card:ℝ) < (δ/2)*(n:ℝ)^3 := hR'
  have hlt := add_lt_add_of_le_of_lt hTouch hR''
  have he : (δ/2)*(n:ℝ)^3+(δ/2)*(n:ℝ)^3=δ*(n:ℝ)^3 := by ring
  exact (not_lt_of_ge hY) (hcount'.trans_lt (he ▸ hlt))

/-- The actual bad-root count among all chordless square patterns is o(n⁴p⁴)
in probability. The exceptional set is allowed to depend on the entire graph. -/
theorem flag_null_roots_from_actual_events {c β δ : ℝ} (hc : 0<c) (hc1 : c≤1) (_hδ : 0<δ)
    (a : ℕ→LowerMetricParameters)
    (hmetric : ∀ᶠ n in atTop,(a n).FlagOK (localChartCutoff n))
    (hterminal : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ P,FlagGoodTerminal β G P}) atTop (𝓝 1))
    (hnear : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNearBad β (a n) n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagSmallBad β (a n) n)) atTop (𝓝 0))
    (hroot : Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (δ/2)*((n : ℝ)^4*(scaledParam 3 c n : ℝ)^4) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagAllRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
            (strictClassCutoff β) (fun n=>(a n).flagRootSize) n) G).card})
      atTop (𝓝 0))
    (hex : WHP (scaledParam 3 c) (fun n G => ∀ P : MergePartition (Fin n),
      PartitionCertified (flagMergerObstruction G (localChartCutoff n)) P →
      PartitionSmall (strictClassCutoff β n) P →
      ((partitionExceptionalLabels P).card : ℝ) ≤ (δ/1458)*(n:ℝ))) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) ≤ (flagNullRootCount G:ℝ)}) atTop (𝓝 0) := by
  let μ := fun n=>flagGraphLaw n (scaledParam 3 c n)
  let G0 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P}
  let G1 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P ∧
    FlagNearSurfaceCodeExcluded G P (localChartCutoff n) (a n).q0 (a n).R (a n).L (a n).ε}
  let G2 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P ∧
    FlagNearSurfaceCodeExcluded G P (localChartCutoff n) (a n).q0 (a n).R (a n).L (a n).ε ∧
    FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) (a n).B}
  have hG1 : Tendsto (fun n => (μ n).real (G1 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G0 _ _ hterminal hnear
    filter_upwards with n
    intro G hG
    obtain ⟨P,hP⟩ := hG.1
    refine ⟨P,hP,?_⟩
    by_contra H
    exact hG.2 ⟨P,hP,H⟩
  have hG2 : Tendsto (fun n => (μ n).real (G2 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G1 _ _ hG1 hsmall
    filter_upwards with n
    intro G hG
    obtain ⟨P,hP,hN⟩ := hG.1
    refine ⟨P,hP,hN,?_⟩
    by_contra H
    exact hG.2 ⟨P,hP,H⟩
  let X (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ P : MergePartition (Fin n),
      PartitionCertified (flagMergerObstruction G (localChartCutoff n)) P →
      PartitionSmall (strictClassCutoff β n) P →
      ((partitionExceptionalLabels P).card : ℝ) ≤ (δ/1458)*(n:ℝ)}
  let D (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | degreeCodegreeGood (scaledParam 3 c n) G}
  let R (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | (δ/2)*((n : ℝ)^4*(scaledParam 3 c n : ℝ)^4) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagAllRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
            (strictClassCutoff β) (fun n=>(a n).flagRootSize) n) G).card}
  have hbad := negligible_union μ (fun n=>(G2 n)ᶜ) (fun n=>(X n)ᶜ)
    (complement_probability_zero μ G2 hG2) (whp_iff_tendsto_zero.mp hex)
  have hbad' := negligible_union μ _ (fun n=>(D n)ᶜ) hbad
    (whp_iff_tendsto_zero.mp (degreeCodegreeGood_whp hc hc1))
  have hbad'' := negligible_union μ _ R hbad' hroot
  have hnp : Tendsto (fun n : ℕ => (n : ℝ)*(scaledParam 3 c n : ℝ)^2) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ)<1/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (h.const_mul_atTop (show 0 < c^2 by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (scaled_flag_np_sq hc.le hc1 hn).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad''
    (Eventually.of_forall fun _=>measureReal_nonneg) ?_
  filter_upwards [hmetric,hnp.eventually_ge_atTop 1] with n ha hnpn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  by_contra H
  have hgood : G∈G2 n := by by_contra hn; exact H (Or.inl (Or.inl (Or.inl hn)))
  have hX : G∈X n := by by_contra hn; exact H (Or.inl (Or.inl (Or.inr hn)))
  have hD : G∈D n := by by_contra hn; exact H (Or.inl (Or.inr hn))
  have hR : G∉R n := fun h=>H (Or.inr h)
  obtain ⟨P,hP,hN,hS⟩:=hgood
  have hcount := flag_null_root_count_le G β P hP (a n) ha hN hS
  have hExc := hX P hP.1.1 hP.1.2.1
  have hTouch : ((allSquareCopiesHit G (partitionExceptionalLabels P)).card:ℝ)≤
      (δ/2)*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) := by
    have ht := allSquareCopiesHit_good_bound (scaledParam 3 c n) G (partitionExceptionalLabels P) hD hnpn
    refine ht.trans ?_
    calc
      _=(729*((partitionExceptionalLabels P).card:ℝ))*((n:ℝ)^3*(scaledParam 3 c n:ℝ)^4) := by ring
      _≤(729*((δ/1458)*(n:ℝ)))*((n:ℝ)^3*(scaledParam 3 c n:ℝ)^4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExc (by norm_num)) (by positivity)
      _=_ := by ring
  change ¬ (δ/2)*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4)≤_ at hR
  have hR' := lt_of_not_ge hR
  have hcount' := (Nat.cast_le (α:=ℝ)).mpr hcount
  push_cast at hcount'
  change δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4)≤(flagNullRootCount G:ℝ) at hG
  have hR'' : ((realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
      (flagAllRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
        (strictClassCutoff β) (fun _=>(a n).flagRootSize) n) G).card:ℝ) <
          (δ/2)*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) := hR'
  have hlt := add_lt_add_of_le_of_lt hTouch hR''
  have he : (δ/2)*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4)+(δ/2)*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4)
      =δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) := by ring
  exact (not_lt_of_ge hG) (hcount'.trans_lt (he ▸ hlt))
#print axioms lm_null_roots_from_actual_events
#print axioms flag_null_roots_from_actual_events
end
end RandomThresholds
