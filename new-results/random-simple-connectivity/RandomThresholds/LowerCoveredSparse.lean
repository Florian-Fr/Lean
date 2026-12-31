import RandomThresholds.FlagStrictProbability
import RandomThresholds.LocalGlobalActualSparseEvent
import RandomThresholds.LocalGlobalSharpChildWeights

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace RandomThresholds
open LocalGlobal Pruning

/-- The unweighted total mass of the augmented candidate family is
at most its first-role decorated mass. Nonempty labels are essential. -/
theorem augmented_unweighted_mass_le {ι κ : ℕ→Type*} [∀ n,DecidableEq (ι n)]
    (p : ℕ→unitInterval) (F : ∀ n,Finset (κ n))
    (C : ∀ n,κ n→TestedCandidate (Fin n) (ι n))
    (hnonempty : ∀ n w,w∈F n→(C n w).labels.Nonempty)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (p n) (F n) (C n) v)/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (∑ w∈singletonAugmentedFamily (V:=Fin n) (F n),
        (p n:ℝ)^(singletonAugmentedCandidate (C n) w).tests.card)≤2*(n:ℝ) := by
  have hmass' := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hmass'
  have h := augmented_firstRole_weight_eventually_le p F C (ν:=1) (ν':=2)
    (by norm_num) (by norm_num) hmass'
  filter_upwards [h] with n hn
  refine le_trans ?_ (by simpa using hn)
  rw [firstRoleCandidates_weight]
  apply sum_le_sum
  intro w hw
  have hn : 1 ≤ (singletonAugmentedCandidate (C n) w).labels.card := by
    cases w with
    | inl v => simp [singletonAugmentedCandidate]
    | inr w =>
      have hw' : w∈F n := by
        unfold singletonAugmentedFamily at hw
        rcases mem_union.mp hw with h|h
        · obtain ⟨_,_,he⟩:=mem_image.mp h
          cases he
        · obtain ⟨w',hw',he⟩:=mem_image.mp h
          simpa only [Sum.inr.inj he] using hw'
      exact card_pos.mpr (hnonempty n w hw')
  have hh : (1:ℝ) ≤ (singletonAugmentedCandidate (C n) w).labels.card := by exact_mod_cast hn
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (pow_nonneg (p n).property.1 _)

abbrev LMStrictIndex (n : ℕ) := ℕ×ℕ×TestedCandidate (Fin n) (LMTestCoord n)

def lmStrictAugmentedFamily (β : ℝ) (n : ℕ) :
    Finset (Fin n ⊕ LMStrictIndex n) := singletonAugmentedFamily (lmStrictCodeSmall β n)

def lmStrictAugmentedCandidate (n : ℕ) :
    Fin n ⊕ LMStrictIndex n → TestedCandidate (Fin n) (Finset (Fin n)) :=
  singletonAugmentedCandidate (fun w => lmDecodedCandidate w.2.2)

theorem lmStrictCodeSmall_properties (β : ℝ) (n : ℕ) (w : LMStrictIndex n)
    (hw : w∈lmStrictCodeSmall β n) :
    (lmDecodedCandidate w.2.2).labels.Nonempty ∧
    (lmDecodedCandidate w.2.2).Internal id ∧
    (lmDecodedCandidate w.2.2).tests⊆sparseLMUniverse n := by
  letI (q W h : ℕ) : Fintype (BoundedOrdinaryMergerAtlas 2000000 (strictRoleCap β n) q W h) := Fintype.ofFinite _
  obtain ⟨i,j,t⟩:=w
  have ht := (mem_taggedCandidateFamily_iff _ _ _ i j t).mp hw
  obtain ⟨hsize,hcount,hint⟩ := globalCandidateFamily_properties Subtype.val
    (lmStrictDecode n (strictRoleCap β n)) ht.2.2
  refine ⟨card_pos.mp (by change 0<t.labels.card; omega),?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact hint v hv
  · intro u hu
    exact mem_powersetCard.mpr ⟨subset_univ _,lmDecodedCandidate_tests_valid _ _ hu⟩

theorem lm_certified_small_covered {n : ℕ} (β : ℝ) (Y : Set (Finset (Fin n)))
    (P : MergePartition (Fin n))
    (hcert : PartitionCertified (lmMergerObstruction Y (localChartCutoff n) (fun _=>0)) P)
    (hsmall : PartitionSmall (strictClassCutoff β n) P) :
    LMSparseCovered Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n)
      ⌈β*Real.log (n:ℝ)⌉₊ := by
  refine ⟨?_,?_⟩
  · intro A hA
    have h := hsmall A hA
    unfold strictClassCutoff at h
    omega
  · intro A hA
    have hpos := (hcert A hA).nonempty.card_pos
    by_cases hlarge : 2≤A.card
    · have hA' : A∈smallCandidateSets (lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
          (strictClassCutoff β n) :=
        mem_filter.mpr ⟨mem_univ _,hcert A hA,hlarge,hsmall A hA⟩
      letI (q W h : ℕ) : Fintype (BoundedOrdinaryMergerAtlas 2000000 (strictRoleCap β n) q W h) := Fintype.ofFinite _
      obtain ⟨w,hw,hl,hr⟩ := lm_small_bin_coverage Y (localChartCutoff n)
        (strictClassCutoff β n) (strictRoleCap β n) (fun _=>0) (strictRoleCap_bounds β n).1
        (fun q W h=>BoundedOrdinaryMergerAtlas 2000000 (strictRoleCap β n) q W h)
        (lmStrictDecode n (strictRoleCap β n))
        (fun F T h hq hH=>lm_strict_bounded_supplier Y h hq hH) hA'
      have hw' : w∈lmStrictCodeSmall β n := hw
      have hprops := lmStrictCodeSmall_properties β n w hw'
      have hmem : Sum.inr w∈lmStrictAugmentedFamily β n := by
        unfold lmStrictAugmentedFamily singletonAugmentedFamily
        simp only [mem_union,mem_image,mem_univ,true_and]
        exact Or.inr ⟨w,hw',rfl⟩
      exact ⟨Sum.inr w,hmem,
        hl.symm,hprops.2.1,hprops.2.2,hr⟩
    · have hcard : A.card=1 := by omega
      obtain ⟨v,rfl⟩ := card_eq_one.mp hcard
      have hmem : Sum.inl v∈lmStrictAugmentedFamily β n := by
        unfold lmStrictAugmentedFamily singletonAugmentedFamily
        simp only [mem_union,mem_image,mem_univ,true_and]
        exact Or.inl ⟨v,rfl⟩
      refine ⟨Sum.inl v,hmem,rfl,?_,?_,?_⟩
      all_goals simp [lmStrictAugmentedCandidate,singletonAugmentedCandidate,TestedCandidate.Internal]

theorem lm_strict_partition_covered {n : ℕ} (β : ℝ) (Y : Set (Finset (Fin n)))
    (P : MergePartition (Fin n))
    (hP : LowerTerminal (lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
      (strictClassCutoff β n) ((n:ℝ)/1000) P) :
    LMSparseCovered Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n)
      ⌈β*Real.log (n:ℝ)⌉₊ :=
  lm_certified_small_covered β Y P hP.1 hP.2.1

/-- For the exact LM strict candidate cover, sparse bad charts have
vanishing probability uniformly over every covered partition. -/
theorem lm_strict_sparse_bad_vanish {c β : ℝ} (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
        (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P : MergePartition (Fin n),
        LMSparseCovered Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n) ⌈β*Real.log (n:ℝ)⌉₊ ∧
        ∃ U : Finset (Fin n), U.card≤localChartCutoff n ∧
          3*U.card<Nat.card ((LMQ Y P).ChartF U)}) atTop (𝓝 0) := by
  apply actual_lm_sparse_covered_whp c β hc.le hc1 hβ.le
  exact augmented_unweighted_mass_le (scaledParam 2 c) (lmStrictCodeSmall β)
    (fun n w=>lmDecodedCandidate w.2.2)
    (fun n w hw=>(lmStrictCodeSmall_properties β n w hw).1) hmass


abbrev FlagStrictIndex (n : ℕ) := ℕ×ℕ×TestedCandidate (Fin n) (Sym2 (Fin n))

def flagStrictAugmentedFamily (β : ℝ) (n : ℕ) :
    Finset (Fin n ⊕ FlagStrictIndex n) := singletonAugmentedFamily (flagStrictCodeSmall β n)

def flagStrictAugmentedCandidate (n : ℕ) :
    Fin n ⊕ FlagStrictIndex n → TestedCandidate (Fin n) (Sym2 (Fin n)) :=
  singletonAugmentedCandidate (fun w => w.2.2)

theorem flagStrictCodeSmall_properties (β : ℝ) (n : ℕ) (w : FlagStrictIndex n)
    (hw : w∈flagStrictCodeSmall β n) :
    w.2.2.labels.Nonempty ∧ w.2.2.Internal Sym2.toFinset := by
  letI (q W h : ℕ) : Fintype (BoundedMarkedMergerAtlas flagMergerAtlasConstant (strictRoleCap β n) q W h) := Fintype.ofFinite _
  obtain ⟨i,j,t⟩:=w
  have ht := (mem_taggedCandidateFamily_iff _ _ _ i j t).mp hw
  obtain ⟨hsize,hcount,hint⟩ := globalCandidateFamily_properties Sym2.toFinset
    (flagStrictDecode n (strictRoleCap β n)) ht.2.2
  exact ⟨card_pos.mp (by change 0<t.labels.card; omega),hint⟩

theorem flag_certified_small_covered {n : ℕ} (β : ℝ) (G : SimpleGraph (Fin n))
    (P : MergePartition (Fin n))
    (hcert : PartitionCertified (flagMergerObstruction G (localChartCutoff n)) P)
    (hsmall : PartitionSmall (strictClassCutoff β n) P) :
    FlagSparseCovered G P (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      ⌈β*Real.log (n:ℝ)⌉₊ := by
  refine ⟨?_,?_⟩
  · intro A hA
    have h := hsmall A hA
    unfold strictClassCutoff at h
    omega
  · intro A hA
    have hpos := (hcert A hA).nonempty.card_pos
    by_cases hlarge : 2≤A.card
    · have hA' : A∈smallCandidateSets (flagMergerObstruction G (localChartCutoff n))
          (strictClassCutoff β n) :=
        mem_filter.mpr ⟨mem_univ _,hcert A hA,hlarge,hsmall A hA⟩
      letI (q W h : ℕ) : Fintype (BoundedMarkedMergerAtlas flagMergerAtlasConstant (strictRoleCap β n) q W h) := Fintype.ofFinite _
      obtain ⟨w,hw,hl,hr⟩ := flag_small_bin_coverage G (localChartCutoff n)
        (strictClassCutoff β n) (strictRoleCap β n) (strictRoleCap_bounds β n).1
        (fun q W h=>BoundedMarkedMergerAtlas flagMergerAtlasConstant (strictRoleCap β n) q W h)
        (flagStrictDecode n (strictRoleCap β n))
        (fun F T h hq hH=>flag_top_eligible_bounded_atlas G F T h hq hH) hA'
      have hw' : w∈flagStrictCodeSmall β n := hw
      have hprops := flagStrictCodeSmall_properties β n w hw'
      have hmem : Sum.inr w∈flagStrictAugmentedFamily β n := by
        unfold flagStrictAugmentedFamily singletonAugmentedFamily
        simp only [mem_union,mem_image,mem_univ,true_and]
        exact Or.inr ⟨w,hw',rfl⟩
      refine ⟨Sum.inr w,hmem,hl.symm,hprops.2,?_,hr⟩
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,G.not_isDiag_of_mem_edgeSet (hr t ht)⟩
    · have hcard : A.card=1 := by omega
      obtain ⟨v,rfl⟩ := card_eq_one.mp hcard
      have hmem : Sum.inl v∈flagStrictAugmentedFamily β n := by
        unfold flagStrictAugmentedFamily singletonAugmentedFamily
        simp only [mem_union,mem_image,mem_univ,true_and]
        exact Or.inl ⟨v,rfl⟩
      refine ⟨Sum.inl v,hmem,rfl,?_,?_,?_⟩
      all_goals simp [flagStrictAugmentedCandidate,singletonAugmentedCandidate,TestedCandidate.Internal]

theorem flag_strict_partition_covered {n : ℕ} (β : ℝ) (G : SimpleGraph (Fin n))
    (P : MergePartition (Fin n))
    (hP : LowerTerminal (flagMergerObstruction G (localChartCutoff n))
      (strictClassCutoff β n) ((n:ℝ)/10000000) P) :
    FlagSparseCovered G P (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      ⌈β*Real.log (n:ℝ)⌉₊ :=
  flag_certified_small_covered β G P hP.1 hP.2.1

theorem flag_strict_sparse_bad_vanish {c β : ℝ} (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
        (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ P : MergePartition (Fin n),
        FlagSparseCovered G P (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) ⌈β*Real.log (n:ℝ)⌉₊ ∧
        ∃ U : Finset (Fin n), U.card≤localChartCutoff n ∧
          4*U.card<Nat.card ((FlagQX G P).ChartE U)}) atTop (𝓝 0) := by
  apply actual_flag_sparse_covered_whp c β hc.le hc1 hβ.le
  exact augmented_unweighted_mass_le (scaledParam 3 c) (flagStrictCodeSmall β)
    (fun n w=>w.2.2) (fun n w hw=>(flagStrictCodeSmall_properties β n w hw).1) hmass


/-- A chosen terminal partition retains actual tested candidate witnesses
and the uniform chart-sparsity conclusion. -/
def LMGoodTerminal {n : ℕ} (β : ℝ) (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n)) : Prop :=
  LowerTerminal (lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
    (strictClassCutoff β n) ((n:ℝ)/1000) P ∧
  LMSparseCovered Y P (lmStrictAugmentedFamily β n) (lmStrictAugmentedCandidate n) ⌈β*Real.log (n:ℝ)⌉₊ ∧
  ∀ U : Finset (Fin n),U.card≤localChartCutoff n→Nat.card ((LMQ Y P).ChartF U)≤3*U.card

def FlagGoodTerminal {n : ℕ} (β : ℝ) (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) : Prop :=
  LowerTerminal (flagMergerObstruction G (localChartCutoff n))
    (strictClassCutoff β n) ((n:ℝ)/10000000) P ∧
  FlagSparseCovered G P (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) ⌈β*Real.log (n:ℝ)⌉₊ ∧
  ∀ U : Finset (Fin n),U.card≤localChartCutoff n→Nat.card ((FlagQX G P).ChartE U)≤4*U.card

/-- An eventwise implication plus two negligible bad events suffices,
without any independence assumption for the input events. -/
theorem good_of_negligible_bad {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,Finite (Ω n)]
    [∀ n,MeasurableSingletonClass (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (A B G : ∀ n,Set (Ω n))
    (hA : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n => (μ n).real (B n)) atTop (𝓝 0))
    (himp : ∀ᶠ n in atTop,A n ∩ (B n)ᶜ ⊆ G n) :
    Tendsto (fun n => (μ n).real (G n)) atTop (𝓝 1) := by
  have hAc : Tendsto (fun n => (μ n).real (A n)ᶜ) atTop (𝓝 0) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub hA
    simp only [sub_self] at H
    refine H.congr ?_
    intro n
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hU := negligible_union μ (fun n=>(A n)ᶜ) B hAc hB
  have hGc : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall fun _=>measureReal_nonneg) ?_
    filter_upwards [himp] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    by_contra h
    apply hx
    apply hn
    exact ⟨by by_contra ha; exact h (Set.mem_union_left _ ha),
      fun hb=>h (Set.mem_union_right _ hb)⟩
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub hGc
  simp only [sub_zero] at H
  refine H.congr ?_
  intro n
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,sub_sub_cancel]

theorem lm_good_terminal_whp {c : ℝ} (hc : 0<c) (hcrit : c<lmCritical) :
    ∃ β : ℝ,0<β ∧
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real {Y | ∃ P,LMGoodTerminal β Y P})
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
      (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨β,hβ,hpart,hmass⟩ := lm_strict_terminal_and_mass hc hcrit
  have hc1 : c≤1 := by
    have H := (lm_subcritical_iff hc.le).mp hcrit
    change (256/27:ℝ)*c^2<1 at H
    by_contra! h
    nlinarith
  refine ⟨β,hβ,?_,hmass⟩
  apply good_of_negligible_bad _ _ _ _ hpart (lm_strict_sparse_bad_vanish hc hc1 hβ hmass)
  filter_upwards with n
  intro Y hY
  obtain ⟨P,hP⟩ := hY.1
  have hc := lm_strict_partition_covered β Y P hP
  refine ⟨P,hP,hc,?_⟩
  intro U hU
  by_contra! h
  exact hY.2 ⟨P,hc,U,hU,h⟩

theorem flag_good_terminal_whp {c : ℝ} (hc : 0<c) (hcrit : c<flagCritical) :
    ∃ β : ℝ,0<β ∧
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real {G | ∃ P,FlagGoodTerminal β G P})
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
      (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨β,hβ,hpart,hmass⟩ := flag_strict_terminal_and_mass hc hcrit
  have hc1 : c≤1 := by
    have H := (flag_subcritical_iff hc.le).mp hcrit
    change (27/4:ℝ)*c^3<1 at H
    by_contra! h
    have h' : 1≤c^3 := by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h.le 3
    nlinarith
  refine ⟨β,hβ,?_,hmass⟩
  apply good_of_negligible_bad _ _ _ _ hpart (flag_strict_sparse_bad_vanish hc hc1 hβ hmass)
  filter_upwards with n
  intro G hG
  obtain ⟨P,hP⟩ := hG.1
  have hc := flag_strict_partition_covered β G P hP
  refine ⟨P,hP,hc,?_⟩
  intro U hU
  by_contra! h
  exact hG.2 ⟨P,hc,U,hU,h⟩


theorem flag_strict_augmented_internal (β : ℝ) (n : ℕ) :
    ∀ w∈flagStrictAugmentedFamily β n,(flagStrictAugmentedCandidate n w).Internal Sym2.toFinset := by
  intro w hw
  cases w with
  | inl v => simp [flagStrictAugmentedCandidate,singletonAugmentedCandidate,TestedCandidate.Internal]
  | inr w =>
    have hw' : w∈flagStrictCodeSmall β n := by
      unfold flagStrictAugmentedFamily singletonAugmentedFamily at hw
      simpa only [mem_union,mem_image,mem_univ,true_and,Sum.inl_ne_inr,false_and,exists_false,
        false_or,Sum.inr.injEq,exists_eq_right] using hw
    exact (flagStrictCodeSmall_properties β n w hw').2

theorem lm_strict_augmented_internal (β : ℝ) (n : ℕ) :
    ∀ w∈lmStrictAugmentedFamily β n,(lmStrictAugmentedCandidate n w).Internal id := by
  intro w hw
  cases w with
  | inl v => simp [lmStrictAugmentedCandidate,singletonAugmentedCandidate,TestedCandidate.Internal]
  | inr w =>
    have hw' : w∈lmStrictCodeSmall β n := by
      unfold lmStrictAugmentedFamily singletonAugmentedFamily at hw
      simpa only [mem_union,mem_image,mem_univ,true_and,Sum.inl_ne_inr,false_and,exists_false,
        false_or,Sum.inr.injEq,exists_eq_right] using hw
    exact (lmStrictCodeSmall_properties β n w hw').2.1

end RandomThresholds
