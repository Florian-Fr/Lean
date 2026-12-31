import RandomThresholds.LocalGlobalActualSparseTests

/-! The actual crude local sparsity probability event for every
covered small-block partition and every bounded induced chart.
All distinct original tests are recovered explicitly. The only
remaining random input is the total weight of the candidate classes,
including singleton classes, already used in the merger counting. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped Classical
namespace RandomThresholds
open TriComplex LocalGlobal

variable {n : ℕ} {κ : Type*}

def FlagSparseCovered (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) (v0 : ℕ) : Prop :=
  (∀ b∈P.blocks,b.card≤v0) ∧ ∀ b∈P.blocks,∃ y∈F,
    (C y).labels=b ∧ (C y).Internal Sym2.toFinset ∧
      (C y).tests⊆sparseFlagUniverse n ∧ ∀ t∈(C y).tests,t∈G.edgeSet

def LMSparseCovered (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (v0 : ℕ) : Prop :=
  (∀ b∈P.blocks,b.card≤v0) ∧ ∀ b∈P.blocks,∃ y∈F,
    (C y).labels=b ∧ (C y).Internal id ∧
      (C y).tests⊆sparseLMUniverse n ∧ ∀ t∈(C y).tests,t∈Y

theorem flagSparseViolation_event (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (v0 M : ℕ) (hcover : FlagSparseCovered G P F C v0)
    (U : Finset (Fin n)) (hU : U.card≤M)
    (hbad : 4*U.card<Nat.card ((FlagQX G P).ChartE U)) :
    G∈(⋃ q∈range M, sparseTupleEvent (q:=q+1) (sparseFlagUniverse n) Sym2.toFinset F C
      v0 (4*(q+1)) (fun T => {G' : SimpleGraph (Fin n) | ∀ t∈T,t∈G'.edgeSet})) := by
  classical
  let B := P.blocksUsed U
  let top := flagChartTests P U G
  have hB : B.card≤U.card := Finset.card_image_le
  have hm : 4*B.card≤top.card := by
    rw [flagChartTests_card]
    omega
  have htop : top.Nonempty := Finset.card_pos.mp (by rw [flagChartTests_card]; omega)
  have hB0 : 0<B.card := by
    obtain ⟨t,ht⟩ := htop
    obtain ⟨v,hv⟩ := sym2_support_nonempty t
    have h := (flagChartTests_crossing P U G t ht).1 hv
    obtain ⟨b,hb,_⟩ := mem_biUnion.mp h
    exact Finset.card_pos.mpr ⟨b,hb⟩
  have hsub : B⊆P.blocks := P.blocksUsed_subset U
  have hd : (↑B : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun a ha b hb hne => P.disjoint (hsub ha) (hsub hb) hne
  let q := B.card-1
  have hq : q<M := by dsimp [q]; omega
  have hq' : B.card=q+1 := by dsimp [q]; omega
  have h := sparseTupleEvent_of_crossing (q:=q+1) (m:=4*(q+1))
    (sparseFlagUniverse n) Sym2.toFinset F C v0 B hq' hd
    (fun b hb => hcover.1 b (hsub hb))
    (fun T => {G' : SimpleGraph (Fin n) | ∀ t∈T,t∈G'.edgeSet})
    (fun b hb => hcover.2 b (hsub hb)) top
    (fun t ht => flagChartTests_valid P U G t ht) (by omega)
    (fun t ht => flagChartTests_crossing P U G t ht)
    (fun t ht => flagChartTests_present P U G t ht)
    (fun S T hST hT t ht => hT t (hST ht))
    (by intro S T hS hT t ht; rcases mem_union.mp ht with ht|ht; exact hS t ht; exact hT t ht)
  exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq,h⟩⟩

theorem lmSparseViolation_event (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (v0 M : ℕ) (hcover : LMSparseCovered Y P F C v0)
    (U : Finset (Fin n)) (hU : U.card≤M)
    (hbad : 3*U.card<Nat.card ((LMQ Y P).ChartF U)) :
    Y∈(⋃ q∈range M, sparseTupleEvent (q:=q+1) (sparseLMUniverse n) id F C
      v0 (3*(q+1)) testEvent) := by
  classical
  let B := P.blocksUsed U
  let top := lmChartTests P U Y
  have hB : B.card≤U.card := Finset.card_image_le
  have hm : 3*B.card≤top.card := by rw [lmChartTests_card]; omega
  have htop : top.Nonempty := Finset.card_pos.mp (by rw [lmChartTests_card]; omega)
  have hB0 : 0<B.card := by
    obtain ⟨t,ht⟩ := htop
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [sparseLMUniverse_card t (lmChartTests_valid P U Y t ht)] ; decide)
    have h := (lmChartTests_crossing P U Y t ht).1 hv
    obtain ⟨b,hb,_⟩ := mem_biUnion.mp h
    exact Finset.card_pos.mpr ⟨b,hb⟩
  have hsub : B⊆P.blocks := P.blocksUsed_subset U
  have hd : (↑B : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun a ha b hb hne => P.disjoint (hsub ha) (hsub hb) hne
  let q := B.card-1
  have hq : q<M := by dsimp [q]; omega
  have hq' : B.card=q+1 := by dsimp [q]; omega
  have h := sparseTupleEvent_of_crossing (q:=q+1) (m:=3*(q+1))
    (sparseLMUniverse n) id F C v0 B hq' hd
    (fun b hb => hcover.1 b (hsub hb)) testEvent
    (fun b hb => hcover.2 b (hsub hb)) top
    (fun t ht => lmChartTests_valid P U Y t ht) (by omega)
    (fun t ht => lmChartTests_crossing P U Y t ht)
    (fun t ht => lmChartTests_present P U Y t ht)
    (fun S T hST hT t ht => hT t (hST ht))
    (by intro S T hS hT t ht; rcases mem_union.mp ht with ht|ht; exact hS t ht; exact hT t ht)
  exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq,h⟩⟩

theorem actual_flag_sparse_covered_whp {κ : ℕ→Type*} (c C0 : ℝ)
    (hc : 0≤c) (hc1 : c≤1) (hC0 : 0≤C0)
    (F : ∀ n, Finset (κ n)) (C : ∀ n, κ n→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (hmass : ∀ᶠ n in atTop, (∑ y∈F n,(scaledParam 3 c n:ℝ)^(C n y).tests.card)≤2*(n:ℝ)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ P : MergePartition (Fin n),
        FlagSparseCovered G P (F n) (C n) ⌈C0*Real.log (n:ℝ)⌉₊ ∧
        ∃ U : Finset (Fin n), U.card≤localChartCutoff n ∧
          4*U.card<Nat.card ((FlagQX G P).ChartE U)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sparseTupleEvents_vanish (fun n => flagGraphLaw n (scaledParam 3 c n)) sparseFlagUniverse
      (fun _ => Sym2.toFinset) F C (fun _ T => {G | ∀ t∈T,t∈G.edgeSet})
      3 4 2 (by decide) (by decide) (by decide) c C0 hc hc1 hC0
      (Eventually.of_forall fun n T hT => flagGraphLaw_real_tests n (scaledParam 3 c n) T
        (fun t ht => (mem_filter.mp (hT ht)).2))
      (Eventually.of_forall fun n => sym2_toFinset_inj.injOn)
      (Eventually.of_forall fun n t ht => sparseFlagUniverse_card t ht) hmass)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards with n
  apply measureReal_mono
  intro G hG
  obtain ⟨P,hP,U,hU,hbad⟩ := hG
  exact flagSparseViolation_event G P (F n) (C n) _ _ hP U hU hbad
  exact measure_ne_top _ _

theorem actual_lm_sparse_covered_whp {κ : ℕ→Type*} (c C0 : ℝ)
    (hc : 0≤c) (hc1 : c≤1) (hC0 : 0≤C0)
    (F : ∀ n, Finset (κ n)) (C : ∀ n, κ n→TestedCandidate (Fin n) (Finset (Fin n)))
    (hmass : ∀ᶠ n in atTop, (∑ y∈F n,(scaledParam 2 c n:ℝ)^(C n y).tests.card)≤2*(n:ℝ)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P : MergePartition (Fin n),
        LMSparseCovered Y P (F n) (C n) ⌈C0*Real.log (n:ℝ)⌉₊ ∧
        ∃ U : Finset (Fin n), U.card≤localChartCutoff n ∧
          3*U.card<Nat.card ((LMQ Y P).ChartF U)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sparseTupleEvents_vanish (fun n => lmLaw n (scaledParam 2 c n)) sparseLMUniverse
      (fun _ => id) F C (fun _ => testEvent)
      2 3 3 (by decide) (by decide) (by decide) c C0 hc hc1 hC0
      (Eventually.of_forall fun n T hT => lmLaw_real_tests n (scaledParam 2 c n) T
        (fun t ht => sparseLMUniverse_card t (hT ht)))
      (Eventually.of_forall fun _ => Function.injective_id.injOn)
      (Eventually.of_forall fun n t ht => sparseLMUniverse_card t ht) hmass)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards with n
  apply measureReal_mono
  intro Y hY
  obtain ⟨P,hP,U,hU,hbad⟩ := hY
  exact lmSparseViolation_event Y P (F n) (C n) _ _ hP U hU hbad
  exact measure_ne_top _ _

#print axioms flagSparseViolation_event
#print axioms lmSparseViolation_event
#print axioms actual_flag_sparse_covered_whp
#print axioms actual_lm_sparse_covered_whp
end RandomThresholds
