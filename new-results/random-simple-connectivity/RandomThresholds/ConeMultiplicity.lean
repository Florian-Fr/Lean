import RandomThresholds.RectangleTests
import Mathlib.Probability.ConditionalProbability

/-! # Actual conditional cone tests in the exposed rectangle -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical ENNReal
namespace RandomThresholds

/-- Conditional probability of fresh absence tests after an exact edge
observation, proved from the unconditional signed-test product identity. -/
theorem observedEdges_cond_absence {n : ℕ} (p : unitInterval)
    (X A T : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ e ∈ X, ¬ e.IsDiag) (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hd : Disjoint X T)
    (hpos : (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0) :
    (cond (flagGraphLaw n p) {G | observedEdges X G = A}).real (graphSignedEvent ∅ T) =
      (1-(p:ℝ))^T.card := by
  let μ := flagGraphLaw n p
  let O : Set (SimpleGraph (Fin n)) := {G | observedEdges X G = A}
  have hO : μ.real O ≠ 0 := by
    rw [measureReal_def]
    exact ne_of_gt (ENNReal.toReal_pos hpos (measure_ne_top _ _))
  have h := observedEdges_absence_product p X A T hA hX hT hd
  change (cond μ O).real _ = _
  rw [measureReal_def,cond_apply (Set.toFinite _).measurableSet,ENNReal.toReal_mul,
    ENNReal.toReal_inv,← measureReal_def,← measureReal_def]
  rw [h]
  field_simp; rfl

/-- An actual fresh test group fails if all its edges are absent. -/
def noEdgeGroup {n : ℕ} (T : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
  graphSignedEvent ∅ T

/-- Joint success of fresh test groups (each has at least one present
edge) given an exact observation of a disjoint set, all groups of equal
cardinality m. -/
theorem observed_group_hit_probability {n : ℕ} {ι : Type*} [DecidableEq ι]
    (p : unitInterval) (X A : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ e ∈ X, ¬ e.IsDiag)
    (I : Finset ι) (T : ι → Finset (Sym2 (Fin n))) (m : ℕ)
    (hT : ∀ i ∈ I, ∀ e ∈ T i, ¬ e.IsDiag)
    (hdX : ∀ i ∈ I, Disjoint X (T i))
    (hdT : (↑I : Set ι).PairwiseDisjoint T)
    (hcard : ∀ i ∈ I, (T i).card = m)
    (hpos : (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0) :
    (cond (flagGraphLaw n p) {G | observedEdges X G = A}).real
      {G | ∀ i ∈ I, G ∉ noEdgeGroup (T i)} = (1-(1-(p:ℝ))^m)^I.card := by
  let μ := flagGraphLaw n p
  let O : Set (SimpleGraph (Fin n)) := {G | observedEdges X G = A}
  let μ' := cond μ O
  let : IsProbabilityMeasure μ' := cond_isProbabilityMeasure hpos
  let q : unitInterval := ⟨(1-(p:ℝ))^m,pow_nonneg (sub_nonneg.mpr p.2.2) _,
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])⟩
  have hsub : ∀ J ⊆ I, μ'.real {G | ∀ i ∈ J, G ∈ noEdgeGroup (T i)} = (q:ℝ)^J.card := by
    intro J hJ
    have he : {G : SimpleGraph (Fin n) | ∀ i ∈ J, G ∈ noEdgeGroup (T i)} =
      graphSignedEvent ∅ (J.biUnion T) := by
      ext G
      simp only [noEdgeGroup,graphSignedEvent,Set.mem_ofPred_eq,Finset.notMem_empty,
        IsEmpty.forall_iff,implies_true,true_and,mem_biUnion]
      constructor
      · intro h e he
        obtain ⟨i,hi,ht⟩ := he
        exact h i hi e ht
      · intro h i hi e he
        exact h e ⟨i,hi,he⟩
    rw [he]
    have hT' : ∀ e ∈ J.biUnion T, ¬ e.IsDiag := by
      intro e he
      obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
      exact hT i (hJ hi) e hei
    have hd' : Disjoint X (J.biUnion T) := Finset.disjoint_left.mpr fun e he h =>
      by obtain ⟨i,hi,hei⟩ := mem_biUnion.mp h
         exact (Finset.disjoint_left.mp (hdX i (hJ hi)) he) hei
    have hdd : (↑J : Set ι).PairwiseDisjoint T := fun i hi j hj hne => hdT (hJ hi) (hJ hj) hne
    change (cond μ O).real _ = _
    rw [observedEdges_cond_absence p X A (J.biUnion T) hA hX hT' hd' hpos,
      card_biUnion hdd,sum_congr rfl (fun i hi => hcard i (hJ hi))]
    have hsize : ∑ _i ∈ J, m = m*J.card := by simp [mul_comm]
    rw [hsize,pow_mul]
  have h := signedBlock_probability μ' I (fun i => noEdgeGroup (T i)) q hsub
    ∅ I (empty_subset _) Subset.rfl (by simp)
  simpa [signedBlockEvent,q] using h

/-- If each fresh row comprises three separate groups of m edges, then
the conditional joint law of successful rows is Bernoulli with parameter
(1-(1-p)^m)^3. All groups, between rows and within rows, are disjoint. -/
theorem observed_three_group_lower_tail {n : ℕ} {ι : Type*} [DecidableEq ι]
    (p : unitInterval) (X A : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ e ∈ X, ¬ e.IsDiag) (I : Finset ι)
    (T : ι × Fin 3 → Finset (Sym2 (Fin n))) (m : ℕ)
    (hT : ∀ i ∈ I.product (univ : Finset (Fin 3)), ∀ e ∈ T i, ¬ e.IsDiag)
    (hdX : ∀ i ∈ I.product (univ : Finset (Fin 3)), Disjoint X (T i))
    (hdT : (↑(I.product (univ : Finset (Fin 3))) : Set (ι×Fin 3)).PairwiseDisjoint T)
    (hcard : ∀ i ∈ I.product (univ : Finset (Fin 3)), (T i).card = m)
    (hpos : (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0) :
    (cond (flagGraphLaw n p) {G | observedEdges X G = A}).real {G |
      (blockSuccessCount I (fun i => {G | ∀ j : Fin 3, G ∉ noEdgeGroup (T (i,j))}) G : ℝ) ≤
        (1-(1-(p:ℝ))^m)^3*I.card/4} ≤
      Real.exp (-((1-(1-(p:ℝ))^m)^3)*I.card/4) := by
  let μ' := cond (flagGraphLaw n p) {G | observedEdges X G = A}
  let : IsProbabilityMeasure μ' := cond_isProbabilityMeasure hpos
  let q : unitInterval := ⟨(1-(1-(p:ℝ))^m)^3,
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))) _,
    pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])))
      (by linarith [pow_nonneg (sub_nonneg.mpr p.2.2) m])⟩
  refine block_success_lower_tail μ' I (fun i => {G | ∀ j : Fin 3, G ∉ noEdgeGroup (T (i,j))}) q ?_
  intro J hJ
  have hprod : J.product (univ : Finset (Fin 3)) ⊆ I.product (univ : Finset (Fin 3)) := by
    intro x hx
    exact mem_product.mpr ⟨hJ (mem_product.mp hx).1,mem_univ _⟩
  have he : {G : SimpleGraph (Fin n) | ∀ i ∈ J, ∀ j : Fin 3, G ∉ noEdgeGroup (T (i,j))} =
    {G | ∀ i ∈ J.product (univ : Finset (Fin 3)), G ∉ noEdgeGroup (T i)} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i hi => h i.1 (mem_product.mp hi).1 i.2,
      fun h i hi j => h (i,j) (mem_product.mpr ⟨hi,mem_univ _⟩)⟩
  change μ'.real {G | ∀ i ∈ J, ∀ j : Fin 3, G ∉ noEdgeGroup (T (i,j))} = _
  rw [he]
  have h := observed_group_hit_probability p X A hA hX (J.product (univ : Finset (Fin 3))) T m
    (fun i hi => hT i (hprod hi)) (fun i hi => hdX i (hprod hi))
    (fun i hi j hj hne => hdT (hprod hi) (hprod hj) hne) (fun i hi => hcard i (hprod hi)) hpos
  rw [product_eq_sprod,card_product,card_univ,Fintype.card_fin,mul_comm J.card] at h
  rw [pow_mul] at h
  exact h

/-- Adaptive three-group tests chosen after an exact observation.
On good observations all groups have cardinal m and are fresh and
pairwise disjoint. The bad-observation probability is added separately. -/
theorem observed_adaptive_threeGroup_failure {n : ℕ} {ι : Type*} [DecidableEq ι]
    (p : unitInterval) (X : Finset (Sym2 (Fin n))) (hX : ∀ e ∈ X, ¬ e.IsDiag)
    (I : Finset ι) (T : Finset (Sym2 (Fin n)) → ι×Fin 3 → Finset (Sym2 (Fin n)))
    (m : ℕ) (good : Finset (Sym2 (Fin n)) → Prop)
    (hT : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), ∀ e ∈ T A i, ¬ e.IsDiag)
    (hdX : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), Disjoint X (T A i))
    (hdT : ∀ A ⊆ X, good A → (↑(I.product (univ : Finset (Fin 3))) : Set (ι×Fin 3)).PairwiseDisjoint (T A))
    (hcard : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), (T A i).card = m) :
    (flagGraphLaw n p).real {G | good (observedEdges X G) ∧
      (blockSuccessCount I (fun i => {H | ∀ j : Fin 3, H ∉ noEdgeGroup (T (observedEdges X G) (i,j))}) G : ℝ) ≤
        (1-(1-(p:ℝ))^m)^3*I.card/4} ≤
      Real.exp (-((1-(1-(p:ℝ))^m)^3)*I.card/4) := by
  let μ := flagGraphLaw n p
  let q := (1-(1-(p:ℝ))^m)^3
  let O : Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)) := fun A => {G | observedEdges X G = A}
  let E : Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)) := fun A => {G |
    (blockSuccessCount I (fun i => {H | ∀ j : Fin 3, H ∉ noEdgeGroup (T A (i,j))}) G : ℝ) ≤ q*I.card/4}
  let F := X.powerset.filter good
  have he : {G : SimpleGraph (Fin n) | good (observedEdges X G) ∧
      (blockSuccessCount I (fun i => {H | ∀ j : Fin 3, H ∉ noEdgeGroup (T (observedEdges X G) (i,j))}) G : ℝ) ≤
        q*I.card/4} = ⋃ A ∈ F, O A ∩ E A := by
    ext G
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,O,E]
    constructor
    · rintro ⟨hg,hb⟩
      exact ⟨observedEdges X G,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hg⟩,rfl,hb⟩
    · rintro ⟨A,hA,rfl,hb⟩
      exact ⟨(mem_filter.mp hA).2,hb⟩
  change μ.real _ ≤ Real.exp (-q*I.card/4)
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ A ∈ F, μ.real (O A)*Real.exp (-q*I.card/4) := by
      apply sum_le_sum
      intro A hA
      have hAs := mem_powerset.mp (mem_filter.mp hA).1
      have hg := (mem_filter.mp hA).2
      by_cases hzero : μ (O A) = 0
      · have hm := measure_mono (μ := μ) (Set.inter_subset_left : O A ∩ E A ⊆ O A)
        rw [hzero] at hm
        simp [measureReal_def,hzero,le_zero_iff.mp hm]
      · have hcond := observed_three_group_lower_tail p X A hAs hX I (T A) m
          (hT A hAs hg) (hdX A hAs hg) (hdT A hAs hg) (hcard A hAs hg) hzero
        change (cond μ (O A)).real (E A) ≤ _ at hcond
        rw [measureReal_def,cond_apply (Set.toFinite _).measurableSet,ENNReal.toReal_mul,
          ENNReal.toReal_inv,← measureReal_def,← measureReal_def] at hcond
        have hpos : 0 < μ.real (O A) := ENNReal.toReal_pos hzero (measure_ne_top _ _)
        rwa [← div_eq_inv_mul,div_le_iff₀ hpos,mul_comm] at hcond
    _ ≤ ∑ A ∈ X.powerset, μ.real (O A)*Real.exp (-q*I.card/4) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        mul_nonneg measureReal_nonneg (Real.exp_nonneg _))
    _ = _ := by
      rw [← sum_mul]
      change (∑ A ∈ X.powerset, (flagGraphLaw n p).real {G | observedEdges X G = A}) *
        Real.exp (-q*I.card/4) = _
      rw [observedEdges_partition_mass,one_mul]

/-- The three pairs of a prescribed ordered row triple. -/
def conePair {V : Type*} (z w v : V) (j : Fin 3) : V×V :=
  if j = 0 then (z,w) else if j = 1 then (w,v) else (z,v)

/-- A pair's available common columns as read from a fixed observation. -/
def coneAvailable {n : ℕ} (C : Fin 3 → Finset (Fin n)) (z w v : Fin n)
    (A : Finset (Sym2 (Fin n))) (j : Fin 3) : Finset (Fin n) :=
  (C j).filter fun x =>
    s((conePair z w v j).1,x) ∈ A ∧ s((conePair z w v j).2,x) ∈ A

/-- A fixed row triple, with sufficient pair-common columns in three
predetermined disjoint column blocks, has many actual cone fillers.
The only graph edges exposed first are those of its three row vertices;
all fresh row tests are explicitly disjoint. -/
theorem fixed_triple_cone_lower_tail {n : ℕ} (p : unitInterval)
    (R B : Finset (Fin n)) (hd : Disjoint R B) (C : Fin 3 → Finset (Fin n))
    (hC : ∀ j, C j ⊆ B) (hCd : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j))
    (z w v : Fin n) (hz : z ∈ R) (hw : w ∈ R) (hv : v ∈ R) (m : ℕ) :
    (flagGraphLaw n p).real {G |
      (∀ j : Fin 3, m ≤ (rootNeighborsIn (C j)
        {(conePair z w v j).1,(conePair z w v j).2} G).card) ∧
      ((coneRows R B G.Adj z w v).card : ℝ) ≤
        (1-(1-(p:ℝ))^m)^3*(R \ ({z,w,v} : Finset (Fin n))).card/4} ≤
      Real.exp (-((1-(1-(p:ℝ))^m)^3)*(R \ ({z,w,v} : Finset (Fin n))).card/4) := by
  let U : Finset (Fin n) := {z,w,v}
  let I := R \ U
  let X := crossingPairs U B
  let good := fun A => ∀ j : Fin 3, m ≤ (coneAvailable C z w v A j).card
  have hUR : U ⊆ R := by
    intro x hx
    simpa [U] using (show x=z ∨ x=w ∨ x=v → x∈R from by rintro (rfl|rfl|rfl) <;> assumption)
      (by simpa [U] using hx)
  have hpair (j : Fin 3) : (conePair z w v j).1 ∈ U ∧ (conePair z w v j).2 ∈ U := by
    fin_cases j <;> simp [conePair,U]
  let J (A : Finset (Sym2 (Fin n))) (j : Fin 3) : Finset (Fin n) :=
    if h : good A then Classical.choose (exists_subset_card_eq (h j)) else ∅
  have hJ (A : Finset (Sym2 (Fin n))) (ha : good A) (j : Fin 3) :
      J A j ⊆ coneAvailable C z w v A j ∧ (J A j).card = m := by
    simp only [J,ha,dite_eq_left]
    exact Classical.choose_spec (exists_subset_card_eq (ha j))
  have hJB (A : Finset (Sym2 (Fin n))) (ha : good A) (j : Fin 3) : J A j ⊆ B :=
    (hJ A ha j).1.trans ((filter_subset _ _).trans (hC j))
  let T (A : Finset (Sym2 (Fin n))) (ij : Fin n×Fin 3) :=
    neighborBlock (J A ij.2) ij.1
  have hdis (A : Finset (Sym2 (Fin n))) (ha : good A) (j : Fin 3) :
      Disjoint I (J A j) := hd.mono (sdiff_subset) (hJB A ha j)
  have hTet : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), ∀ e ∈ T A i, ¬ e.IsDiag := by
    intro A hA ha i hi
    exact neighborBlock_notDiag I (J A i.2) (hdis A ha i.2) i.1 (mem_product.mp hi).1
  have hdTet : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), Disjoint X (T A i) := by
    intro A hA ha i hi
    apply Finset.disjoint_left.mpr
    intro e he ht
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨hxU,hyB⟩ := mem_product.mp hxy
    obtain ⟨a,haJ,h⟩ := mem_image.mp ht
    have hiR := (mem_sdiff.mp (mem_product.mp hi).1).1
    have hiU := (mem_sdiff.mp (mem_product.mp hi).1).2
    have haB := hJB A ha i.2 haJ
    rcases Sym2.eq_iff.mp h with h | h
    · exact (Finset.disjoint_left.mp hd (hUR hxU)) (h.1 ▸ haB)
    · exact hiU (h.2.symm ▸ hxU)
  have hpairdis : ∀ A ⊆ X, good A →
      (↑(I.product (univ : Finset (Fin 3))) : Set (Fin n×Fin 3)).PairwiseDisjoint (T A) := by
    intro A hA ha i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a,haJ,heq⟩ := mem_image.mp he
    obtain ⟨b,hbJ,hfq⟩ := mem_image.mp hf
    have haB := hJB A ha i.2 haJ
    have hbB := hJB A ha j.2 hbJ
    have hiR := (mem_sdiff.mp (mem_product.mp hi).1).1
    have hjR := (mem_sdiff.mp (mem_product.mp hj).1).1
    rcases Sym2.eq_iff.mp (heq.trans hfq.symm) with h | h
    · have hijd : i.2 ≠ j.2 := fun hh => hne (Prod.ext h.2 hh)
      exact (Finset.disjoint_left.mp (hCd _ _ hijd)
        ((filter_subset _ _) ((hJ A ha i.2).1 haJ))) (h.1.symm ▸ (filter_subset _ _) ((hJ A ha j.2).1 hbJ))
    · exact (Finset.disjoint_left.mp hd hjR) (h.1 ▸ haB)
  have hcardT : ∀ A ⊆ X, good A → ∀ i ∈ I.product (univ : Finset (Fin 3)), (T A i).card = m := by
    intro A hA ha i hi
    exact (neighborBlock_card I (J A i.2) (hdis A ha i.2) i.1 (mem_product.mp hi).1).trans (hJ A ha i.2).2
  have hbound := observed_adaptive_threeGroup_failure p X (crossingPairs_not_diag U B (hd.mono_left hUR))
    I T m good hTet hdTet hpairdis hcardT
  have hobs (G : SimpleGraph (Fin n)) (j : Fin 3) :
      coneAvailable C z w v (observedEdges X G) j =
        rootNeighborsIn (C j) {(conePair z w v j).1,(conePair z w v j).2} G := by
    ext x
    simp only [coneAvailable,rootNeighborsIn,Finset.mem_filter,Finset.forall_mem_insert]
    constructor
    · rintro ⟨hx,h1,h2⟩
      exact ⟨hx,(mem_observedCross_iff G U B _ x (hpair j).1 (hC j hx)).mp h1,
        fun t ht => by simpa [Finset.mem_singleton.mp ht] using (mem_observedCross_iff G U B _ x (hpair j).2 (hC j hx)).mp h2⟩
    · rintro ⟨hx,h1,h2⟩
      exact ⟨hx,(mem_observedCross_iff G U B _ x (hpair j).1 (hC j hx)).mpr h1,
        (mem_observedCross_iff G U B _ x (hpair j).2 (hC j hx)).mpr (h2 _ (mem_singleton_self _))⟩
  have hsub : {G : SimpleGraph (Fin n) |
      (∀ j : Fin 3, m ≤ (rootNeighborsIn (C j)
        {(conePair z w v j).1,(conePair z w v j).2} G).card) ∧
      ((coneRows R B G.Adj z w v).card : ℝ) ≤ (1-(1-(p:ℝ))^m)^3*I.card/4} ⊆
      {G | good (observedEdges X G) ∧
      (blockSuccessCount I (fun i => {H | ∀ j : Fin 3, H ∉ noEdgeGroup (T (observedEdges X G) (i,j))}) G : ℝ) ≤
        (1-(1-(p:ℝ))^m)^3*I.card/4} := by
    intro G hg
    have hgood : good (observedEdges X G) := fun j => by rw [hobs G j]; exact hg.1 j
    refine ⟨hgood,?_⟩
    have hcount : blockSuccessCount I (fun i => {H | ∀ j : Fin 3, H ∉ noEdgeGroup (T (observedEdges X G) (i,j))}) G ≤
        (coneRows R B G.Adj z w v).card := by
      unfold blockSuccessCount
      apply card_le_card
      intro i hi
      simp only [Finset.mem_filter,Set.mem_ofPred_eq] at hi
      obtain ⟨hiI,hits⟩ := hi
      have hhit (j : Fin 3) : ∃ x ∈ B, G.Adj (conePair z w v j).1 x ∧
          G.Adj (conePair z w v j).2 x ∧ G.Adj i x := by
        have hh := hits j
        simp only [noEdgeGroup,graphSignedEvent,Set.mem_ofPred_eq,Finset.notMem_empty,
          IsEmpty.forall_iff,implies_true,true_and,not_forall,not_not] at hh
        obtain ⟨e,he,heG⟩ := hh
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        have hx' := (hJ _ hgood j).1 hx
        rw [hobs G j] at hx'
        obtain ⟨hxC,hpairadj⟩ := mem_filter.mp hx'
        exact ⟨x,hC j hxC,hpairadj _ (mem_insert_self _ _),
          hpairadj _ (mem_insert_of_mem (mem_singleton_self _)),((mem_edgeSet G).mp heG).symm⟩
      simp only [coneRows,Finset.mem_filter]
      refine ⟨(mem_sdiff.mp hiI).1,?_⟩
      exact ⟨by simpa [conePair] using hhit 0,by simpa [conePair] using hhit 1,by simpa [conePair] using hhit 2⟩
    exact (show (blockSuccessCount I _ G : ℝ) ≤ (coneRows R B G.Adj z w v).card by exact_mod_cast hcount).trans hg.2
  exact (measureReal_mono hsub).trans hbound

/-- Uniform fourth-row cone multiplicity above the fixed-column tail,
with each of the three disjoint column blocks large enough. -/
theorem uniform_cone_lower_tail {n : ℕ} (p : unitInterval)
    (R B : Finset (Fin n)) (hd : Disjoint R B) (C : Fin 3 → Finset (Fin n))
    (hC : ∀ j, C j ⊆ B) (hCd : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j))
    (m L : ℕ) (hm : ∀ j, (m:ℝ) ≤ (p:ℝ)^2*(C j).card/4)
    (hL : (L:ℝ) ≤ (1-(1-(p:ℝ))^m)^3*(R.card-3:ℕ)/4) :
    (flagGraphLaw n p).real {G | ∃ z ∈ R, ∃ w ∈ R, ∃ v ∈ R,
      z ≠ w ∧ z ≠ v ∧ w ≠ v ∧ (coneRows R B G.Adj z w v).card < L} ≤
      (∑ j : Fin 3, (R.card.choose 2 : ℝ)*Real.exp (-(p:ℝ)^2*(C j).card/4)) +
        (R.card:ℝ)^3 * Real.exp (-((1-(1-(p:ℝ))^m)^3)*(R.card-3:ℕ)/4) := by
  let μ := flagGraphLaw n p
  let E j := {G : SimpleGraph (Fin n) | ∃ U ∈ R.powersetCard 2,
    ((rootNeighborsIn (C j) U G).card : ℝ) ≤ (p:ℝ)^2*(C j).card/4}
  let F := ((R.product R).product R).filter (fun t => t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2)
  let D := (1-(1-(p:ℝ))^m)^3
  let H (t : (Fin n×Fin n)×Fin n) :=
    {G : SimpleGraph (Fin n) | (∀ j : Fin 3, m ≤ (rootNeighborsIn (C j)
      {(conePair t.1.1 t.1.2 t.2 j).1,(conePair t.1.1 t.1.2 t.2 j).2} G).card) ∧
      ((coneRows R B G.Adj t.1.1 t.1.2 t.2).card : ℝ) ≤ D*(R.card-3:ℕ)/4}
  have hcover : {G : SimpleGraph (Fin n) | ∃ z ∈ R, ∃ w ∈ R, ∃ v ∈ R,
      z ≠ w ∧ z ≠ v ∧ w ≠ v ∧ (coneRows R B G.Adj z w v).card < L} ⊆
      (⋃ j : Fin 3, E j) ∪ (⋃ t ∈ F, H t) := by
    intro G hg
    obtain ⟨z,hz,w,hw,v,hv,hzw,hzv,hwv,hcone⟩ := hg
    by_cases hgood : ∀ j : Fin 3, m ≤ (rootNeighborsIn (C j)
        {(conePair z w v j).1,(conePair z w v j).2} G).card
    · apply Set.mem_union_right
      exact Set.mem_iUnion.mpr ⟨((z,w),v),Set.mem_iUnion.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hz,hw⟩,hv⟩,hzw,hzv,hwv⟩,
          hgood, (show ((coneRows R B G.Adj z w v).card : ℝ) ≤ L by exact_mod_cast hcone.le).trans hL⟩⟩
    · apply Set.mem_union_left
      push Not at hgood
      obtain ⟨j,hj⟩ := hgood
      have hp : {(conePair z w v j).1,(conePair z w v j).2} ∈ R.powersetCard 2 := by
        fin_cases j <;> simp [conePair,mem_powersetCard,insert_subset_iff,hz,hw,hv,hzw,hzv,hwv]
      exact Set.mem_iUnion.mpr ⟨j,_,hp,(show ((rootNeighborsIn (C j)
        {(conePair z w v j).1,(conePair z w v j).2} G).card : ℝ) ≤ m by exact_mod_cast hj.le).trans (hm j)⟩
  change μ.real _ ≤ _
  refine (measureReal_mono (μ := μ) hcover).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add
  · have he : (⋃ j : Fin 3, E j) = ⋃ j ∈ (univ : Finset (Fin 3)), E j := by simp
    rw [he]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact sum_le_sum (fun j _ => uniform_rootNeighborsIn_lower_tail p (C j) R
      (hd.symm.mono_left (hC j)) 2)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ F, Real.exp (-D*(R.card-3:ℕ)/4) := by
        apply sum_le_sum
        intro t ht
        rcases t with ⟨⟨z,w⟩,v⟩
        obtain ⟨hp,hzw,hzv,hwv⟩ := mem_filter.mp ht
        obtain ⟨hzwR,hv⟩ := mem_product.mp hp
        obtain ⟨hz,hw⟩ := mem_product.mp hzwR
        have hsub : ({z,w,v} : Finset (Fin n)) ⊆ R := by
          intro a ha
          simp only [mem_insert,mem_singleton] at ha
          rcases ha with (rfl|rfl|rfl) <;> assumption
        have hsize : (R \ ({z,w,v} : Finset (Fin n))).card = R.card-3 := by
          rw [card_sdiff_of_subset hsub]
          rw [card_insert_of_notMem (by simp [hzw,hzv]),card_pair hwv]
        have hh := fixed_triple_cone_lower_tail p R B hd C hC hCd z w v hz hw hv m
        rw [hsize] at hh
        exact hh
      _ = (F.card:ℝ)*Real.exp (-D*(R.card-3:ℕ)/4) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast (show F.card ≤ R.card^3 from by
          calc
            _ ≤ (R.product R |>.product R).card := card_le_card (filter_subset _ _)
            _ = _ := by simp [product_eq_sprod,pow_succ,mul_assoc])

end RandomThresholds
