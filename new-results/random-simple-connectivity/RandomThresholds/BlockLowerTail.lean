import RandomThresholds.FiniteQuotient

/-! # Lower tails for disjoint actual test blocks and rectangular sampling -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

variable {ι Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] [DecidableEq ι]

/-- An event with prescribed successful and unsuccessful blocks. -/
def signedBlockEvent (E : ι → Set Ω) (A B : Finset ι) : Set Ω :=
  {ω | (∀ i ∈ A, ω ∈ E i) ∧ (∀ j ∈ B, ω ∉ E j)}

/-- Joint all-success probabilities determine signed block probabilities.
This is inclusion-exclusion by induction on the negative tests. -/
theorem signedBlock_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Finset ι) (E : ι → Set Ω) (q : unitInterval)
    (h : ∀ A ⊆ T, μ.real {ω | ∀ i ∈ A, ω ∈ E i} = (q:ℝ)^A.card)
    (A B : Finset ι) (hA : A ⊆ T) (hB : B ⊆ T) (hdis : Disjoint A B) :
    μ.real (signedBlockEvent E A B) = (q:ℝ)^A.card*(1-(q:ℝ))^B.card := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    simpa [signedBlockEvent] using h A hA
  | @insert j B hj ih =>
    have hjA : j ∉ A := fun he => (Finset.disjoint_left.mp hdis) he (mem_insert_self _ _)
    have hjT : j ∈ T := hB (mem_insert_self _ _)
    have hB' : B ⊆ T := fun i hi => hB (mem_insert_of_mem hi)
    have hA' : insert j A ⊆ T := insert_subset hjT hA
    have hdAB : Disjoint A B := disjoint_left.mpr (fun i hi hbi =>
      (Finset.disjoint_left.mp hdis) hi (mem_insert_of_mem hbi))
    have hdAB' : Disjoint (insert j A) B := disjoint_left.mpr (fun i hi hbi =>
      (mem_insert.mp hi).elim (fun hh => hj (hh ▸ hbi)) (fun hh => (Finset.disjoint_left.mp hdAB) hh hbi))
    have he : signedBlockEvent E A (insert j B) =
        signedBlockEvent E A B \ signedBlockEvent E (insert j A) B := by
      ext ω
      simp only [signedBlockEvent,Set.mem_ofPred_eq,Set.mem_sdiff,Finset.forall_mem_insert]
      tauto
    have hsub : signedBlockEvent E (insert j A) B ⊆ signedBlockEvent E A B := by
      intro ω hw
      exact ⟨fun i hi => hw.1 i (mem_insert_of_mem hi),hw.2⟩
    rw [he,measureReal_sdiff hsub (Set.toFinite _).measurableSet (measure_ne_top _ _),
      ih A hA hB' hdAB,ih (insert j A) hA' hB' hdAB',card_insert_of_notMem hjA,
      card_insert_of_notMem hj,pow_succ,pow_succ]
    ring

/-- Block successes, counted in an actual finite sample. -/
def blockSuccessCount (T : Finset ι) (E : ι → Set Ω) (ω : Ω) : ℕ :=
  (T.filter fun i => ω ∈ E i).card

/-- Lower-tail bound for any family with exact product all-success laws. -/
theorem block_success_lower_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Finset ι) (E : ι → Set Ω) (q : unitInterval)
    (h : ∀ A ⊆ T, μ.real {ω | ∀ i ∈ A, ω ∈ E i} = (q:ℝ)^A.card) :
    μ.real {ω | (blockSuccessCount T E ω : ℝ) ≤ (q:ℝ)*T.card/4} ≤
      Real.exp (-(q:ℝ)*T.card/4) := by
  let F := T.powerset.filter fun A => (A.card : ℝ) ≤ (q : ℝ)*T.card/4
  have hE : {ω : Ω | (blockSuccessCount T E ω : ℝ) ≤ (q : ℝ)*T.card/4} =
      ⋃ A ∈ F, signedBlockEvent E A (T \ A) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,signedBlockEvent]
    constructor
    · intro hω
      let A := T.filter fun i => ω ∈ E i
      exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hω⟩,
        fun e he => (mem_filter.mp he).2,
        fun e he hn => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hn⟩)⟩
    · rintro ⟨A,hA,hpresent,habsent⟩
      have hEq : T.filter (fun i => ω ∈ E i) = A := by
        ext e
        simp only [mem_filter]
        constructor
        · intro hi
          by_contra hn
          exact habsent e (mem_sdiff.mpr ⟨hi.1,hn⟩) hi.2
        · intro hi
          exact ⟨mem_powerset.mp (mem_filter.mp hA).1 hi,hpresent e hi⟩
      simpa [blockSuccessCount,hEq] using (mem_filter.mp hA).2
  rw [hE]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ A ∈ F, (q : ℝ)^A.card*(1-(q : ℝ))^(T \ A).card := by
      apply sum_congr rfl
      intro A hA
      exact signedBlock_probability μ T E q h A (T \ A)
        (mem_powerset.mp (mem_filter.mp hA).1) sdiff_subset
        (Finset.disjoint_left.mpr fun e he h => (mem_sdiff.mp h).2 he)
    _ ≤ ∑ A ∈ F, Real.exp ((q : ℝ)*T.card/4)*((q : ℝ)/2)^A.card*
          (1-(q : ℝ))^(T \ A).card := by
      apply sum_le_sum
      intro A hA
      have h2 : (2 : ℝ)^A.card ≤ Real.exp ((q : ℝ)*T.card/4) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) A.card
        rw [← Real.exp_nat_mul] at hpow
        exact hpow.trans (Real.exp_le_exp.mpr (by simpa using (mem_filter.mp hA).2))
      have hq : (q : ℝ)^A.card = 2^A.card*((q : ℝ)/2)^A.card := by rw [← mul_pow]; congr 1; ring
      rw [hq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (pow_nonneg (div_nonneg q.2.1 (by norm_num)) _)) (pow_nonneg (sub_nonneg.mpr q.2.2) _)
    _ ≤ ∑ A ∈ T.powerset, Real.exp ((q : ℝ)*T.card/4)*((q : ℝ)/2)^A.card*
          (1-(q : ℝ))^(T \ A).card := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (div_nonneg q.2.1 (by norm_num)) _))
          (pow_nonneg (sub_nonneg.mpr q.2.2) _))
    _ = Real.exp ((q : ℝ)*T.card/4)*(1-(q : ℝ)/2)^T.card := by
      simp_rw [mul_assoc]
      rw [← mul_sum,subset_weight_sum]
      congr 2; ring
    _ ≤ Real.exp (-(q : ℝ)*T.card/4) := by
      have hpow : (1-(q : ℝ)/2)^T.card ≤ Real.exp (-(q : ℝ)*T.card/2) := by
        have hpow := pow_le_pow_left₀ (by linarith [q.2.2] : 0 ≤ 1-(q : ℝ)/2)
          (by convert Real.add_one_le_exp (-(q : ℝ)/2) using 1; ring) T.card
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1; ring
      calc
        _ ≤ Real.exp ((q : ℝ)*T.card/4)*Real.exp (-(q : ℝ)*T.card/2) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

omit [DecidableEq ι] in
/-- Exact all-success probability for distinct full graph-test blocks. -/
theorem graph_all_block_success {n : ℕ} (p : unitInterval)
    (A : Finset ι) (T : ι → Finset (Sym2 (Fin n))) (d : ℕ)
    (hT : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag)
    (hcard : ∀ i ∈ A, (T i).card = d)
    (hd : (↑A : Set ι).PairwiseDisjoint T) :
    (flagGraphLaw n p).real {G | ∀ i ∈ A, ∀ e ∈ T i, e ∈ G.edgeSet} =
      ((p:ℝ)^d)^A.card := by
  have hE : {G : SimpleGraph (Fin n) | ∀ i ∈ A, ∀ e ∈ T i, e ∈ G.edgeSet} =
      {G | ∀ e ∈ A.biUnion T, e ∈ G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq,mem_biUnion]
    constructor
    · intro h e he
      obtain ⟨i,hi,hei⟩ := he
      exact h i hi e hei
    · intro h i hi e hei
      exact h e ⟨i,hi,hei⟩
  rw [hE,flagGraphLaw_real_tests n p _ (fun e he => by
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    exact hT i hi e hei),card_biUnion hd]
  have hs : ∑ i ∈ A, (T i).card = d*A.card := by
    rw [sum_congr rfl (fun i hi => hcard i hi),sum_const,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [hs,pow_mul]

/-- Disjoint original edge-test blocks satisfy the actual lower tail. -/
theorem graph_block_lower_tail {n : ℕ} (p : unitInterval)
    (A : Finset ι) (T : ι → Finset (Sym2 (Fin n))) (d : ℕ)
    (hT : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag)
    (hcard : ∀ i ∈ A, (T i).card = d)
    (hd : (↑A : Set ι).PairwiseDisjoint T) :
    (flagGraphLaw n p).real {G | (blockSuccessCount A (fun i => {G | ∀ e ∈ T i, e ∈ G.edgeSet}) G : ℝ) ≤
      (p:ℝ)^d*A.card/4} ≤ Real.exp (-(p:ℝ)^d*A.card/4) := by
  let q : unitInterval := ⟨(p:ℝ)^d,pow_nonneg p.2.1 _,pow_le_one₀ p.2.1 p.2.2⟩
  exact block_success_lower_tail (flagGraphLaw n p) A (fun i => {G | ∀ e ∈ T i, e ∈ G.edgeSet}) q
    (fun B hB => graph_all_block_success p B T d
      (fun i hi => hT i (hB hi)) (fun i hi => hcard i (hB hi))
      (fun i hi j hj hne => hd (hB hi) (hB hj) hne))

/-- No successful block has exact probability (1−p^d)^N. -/
theorem graph_no_block_success {n : ℕ} (p : unitInterval)
    (A : Finset ι) (T : ι → Finset (Sym2 (Fin n))) (d : ℕ)
    (hT : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag)
    (hcard : ∀ i ∈ A, (T i).card = d)
    (hd : (↑A : Set ι).PairwiseDisjoint T) :
    (flagGraphLaw n p).real {G | ∀ i ∈ A, ¬ (∀ e ∈ T i, e ∈ G.edgeSet)} =
      (1-(p:ℝ)^d)^A.card := by
  let q : unitInterval := ⟨(p:ℝ)^d,pow_nonneg p.2.1 _,pow_le_one₀ p.2.1 p.2.2⟩
  have h := signedBlock_probability (flagGraphLaw n p) A (fun i => {G | ∀ e ∈ T i, e ∈ G.edgeSet}) q
    (fun B hB => graph_all_block_success p B T d
      (fun i hi => hT i (hB hi)) (fun i hi => hcard i (hB hi))
      (fun i hi j hj hne => hd (hB hi) (hB hj) hne))
    ∅ A (empty_subset _) Subset.rfl (by simp)
  simpa [signedBlockEvent,q] using h

/-- All cross-edge tests of one possible common neighbor. -/
def neighborBlock {n : ℕ} (U : Finset (Fin n)) (x : Fin n) : Finset (Sym2 (Fin n)) :=
  U.image fun u => s(u,x)

/-- Common neighbors of a root set, restricted to a specified disjoint
population. -/
def rootNeighborsIn {n : ℕ} (B U : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  B.filter fun x => ∀ u ∈ U, G.Adj u x

theorem neighborBlock_card {n : ℕ} (B U : Finset (Fin n)) (hd : Disjoint B U) :
    ∀ x ∈ B, (neighborBlock U x).card = U.card := by
  intro x hx
  apply card_image_of_injOn
  intro u hu v hv h
  rcases Sym2.eq_iff.mp h with he | he
  · exact he.1
  · exact False.elim ((Finset.disjoint_left.mp hd hx) (he.1 ▸ hu))

theorem neighborBlock_notDiag {n : ℕ} (B U : Finset (Fin n)) (hd : Disjoint B U) :
    ∀ x ∈ B, ∀ e ∈ neighborBlock U x, ¬ e.IsDiag := by
  intro x hx e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  intro h
  exact (Finset.disjoint_left.mp hd hx) (Sym2.mk_isDiag_iff.mp h ▸ hu)

theorem neighborBlock_pairwiseDisjoint {n : ℕ} (B U : Finset (Fin n)) (hd : Disjoint B U) :
    (↑B : Set (Fin n)).PairwiseDisjoint (neighborBlock U) := by
  intro x hx y hy hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,h⟩ := mem_image.mp hf
  rcases Sym2.eq_iff.mp h with h | h
  · exact hne h.2.symm
  · exact (Finset.disjoint_left.mp hd hx) (h.1 ▸ hv)

theorem rootNeighborsIn_block_count {n : ℕ} (B U : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (rootNeighborsIn B U G).card =
      blockSuccessCount B (fun x => {G : SimpleGraph (Fin n) | ∀ e ∈ neighborBlock U x, e ∈ G.edgeSet}) G := by
  unfold rootNeighborsIn blockSuccessCount
  congr 1
  ext x
  simp only [mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact (mem_edgeSet G).mpr (h u hu)
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun u hu => (mem_edgeSet G).mp (h _ (mem_image.mpr ⟨u,hu,rfl⟩))⟩

/-- Uniform fixed-population lower tail: exact disjoint block law. -/
theorem rootNeighborsIn_lower_tail {n : ℕ} (p : unitInterval)
    (B U : Finset (Fin n)) (hd : Disjoint B U) :
    (flagGraphLaw n p).real {G | ((rootNeighborsIn B U G).card : ℝ) ≤ (p:ℝ)^U.card*B.card/4} ≤
      Real.exp (-(p:ℝ)^U.card*B.card/4) := by
  simp only [rootNeighborsIn_block_count]
  exact graph_block_lower_tail p B (neighborBlock U) U.card
    (neighborBlock_notDiag B U hd) (neighborBlock_card B U hd) (neighborBlock_pairwiseDisjoint B U hd)

/-- Uniform fixed-population upper tail: actual disjoint blocks. -/
theorem rootNeighborsIn_upper_tail {n : ℕ} (p : unitInterval)
    (B U : Finset (Fin n)) (hd : Disjoint B U) (k : ℕ) :
    (flagGraphLaw n p).real {G | k ≤ (rootNeighborsIn B U G).card} ≤
      Real.exp (2*(B.card : ℝ)*(p:ℝ)^U.card)/2^k := by
  have hsub : {G : SimpleGraph (Fin n) | k ≤ (rootNeighborsIn B U G).card} ⊆
      {G | ∃ A ∈ powersetCard k B, ∀ x ∈ A, ∀ e ∈ neighborBlock U x, e ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq hG
    refine ⟨A,mem_powersetCard.mpr ⟨fun x hx => (mem_filter.mp (hA hx)).1,hsize⟩,?_⟩
    intro x hx e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact (mem_edgeSet G).mpr ((mem_filter.mp (hA hx)).2 u hu)
  refine (measureReal_mono hsub).trans ((graph_block_tail p B (neighborBlock U) U.card k
    (neighborBlock_notDiag B U hd) (neighborBlock_card B U hd) (neighborBlock_pairwiseDisjoint B U hd)).trans ?_)
  rw [pow_mul]
  exact binomial_term_exp_bound _ _ (pow_nonneg p.2.1 _)

/-- Exact absence probability for fixation of a root set. -/
theorem rootNeighborsIn_empty_probability {n : ℕ} (p : unitInterval)
    (B U : Finset (Fin n)) (hd : Disjoint B U) :
    (flagGraphLaw n p).real {G | (rootNeighborsIn B U G).card = 0} =
      (1-(p:ℝ)^U.card)^B.card := by
  have he : {G : SimpleGraph (Fin n) | (rootNeighborsIn B U G).card = 0} =
      {G | ∀ x ∈ B, ¬ ∀ e ∈ neighborBlock U x, e ∈ G.edgeSet} := by
    ext G
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,card_eq_zero,eq_empty_iff_forall_notMem]
    unfold rootNeighborsIn
    constructor
    · intro h x hx hsuccess
      apply h x
      refine mem_filter.mpr ⟨hx,?_⟩
      intro u hu
      exact (mem_edgeSet G).mp (hsuccess _ (mem_image.mpr ⟨u,hu,rfl⟩))
    · intro h x hx
      obtain ⟨hxB,hxadj⟩ := mem_filter.mp hx
      apply h x hxB
      intro e he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      exact (mem_edgeSet G).mpr (hxadj u hu)
  rw [he]
  exact graph_no_block_success p B (neighborBlock U) U.card
    (neighborBlock_notDiag B U hd) (neighborBlock_card B U hd) (neighborBlock_pairwiseDisjoint B U hd)

/-- Uniform lower tail over all fixed-size root sets in a disjoint population. -/
theorem uniform_rootNeighborsIn_lower_tail {n : ℕ} (p : unitInterval)
    (B R : Finset (Fin n)) (hd : Disjoint B R) (d : ℕ) :
    (flagGraphLaw n p).real {G | ∃ U ∈ R.powersetCard d,
      ((rootNeighborsIn B U G).card : ℝ) ≤ (p:ℝ)^d*B.card/4} ≤
      (R.card.choose d : ℝ)*Real.exp (-(p:ℝ)^d*B.card/4) := by
  let F := R.powersetCard d
  let E : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun U =>
    {G | ((rootNeighborsIn B U G).card : ℝ) ≤ (p:ℝ)^d*B.card/4}
  have he : {G : SimpleGraph (Fin n) | ∃ U ∈ F, G ∈ E U} = ⋃ U ∈ F, E U := by
    ext G; simp
  change (flagGraphLaw n p).real {G | ∃ U ∈ F, G ∈ E U} ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ U ∈ F, Real.exp (-(p:ℝ)^d*B.card/4) := by
      apply sum_le_sum
      intro U hu
      have hdis : Disjoint B U := hd.mono_right (mem_powersetCard.mp hu).1
      have h := rootNeighborsIn_lower_tail p B U hdis
      rwa [(mem_powersetCard.mp hu).2] at h
    _ = _ := by simp [F,card_powersetCard]

/-- Uniform upper tail over all fixed-size root sets. -/
theorem uniform_rootNeighborsIn_upper_tail {n : ℕ} (p : unitInterval)
    (B R : Finset (Fin n)) (hd : Disjoint B R) (d k : ℕ) :
    (flagGraphLaw n p).real {G | ∃ U ∈ R.powersetCard d,
      k ≤ (rootNeighborsIn B U G).card} ≤
      (R.card.choose d : ℝ)*Real.exp (2*(B.card : ℝ)*(p:ℝ)^d)/2^k := by
  let F := R.powersetCard d
  let E : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun U =>
    {G | k ≤ (rootNeighborsIn B U G).card}
  have he : {G : SimpleGraph (Fin n) | ∃ U ∈ F, G ∈ E U} = ⋃ U ∈ F, E U := by
    ext G; simp
  change (flagGraphLaw n p).real {G | ∃ U ∈ F, G ∈ E U} ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ U ∈ F, Real.exp (2*(B.card : ℝ)*(p:ℝ)^d)/2^k := by
      apply sum_le_sum
      intro U hu
      have h := rootNeighborsIn_upper_tail p B U (hd.mono_right (mem_powersetCard.mp hu).1) k
      rwa [(mem_powersetCard.mp hu).2] at h
    _ = _ := by simp [F,card_powersetCard,mul_div_assoc]

/-- Uniform probability that some selected root set has no common neighbor. -/
theorem uniform_rootNeighborsIn_empty {n : ℕ} (p : unitInterval)
    (B R : Finset (Fin n)) (hd : Disjoint B R) (d : ℕ) :
    (flagGraphLaw n p).real {G | ∃ U ∈ R.powersetCard d,
      (rootNeighborsIn B U G).card = 0} ≤
      (R.card.choose d : ℝ)*Real.exp (-(p:ℝ)^d*B.card) := by
  let F := R.powersetCard d
  let E : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun U =>
    {G | (rootNeighborsIn B U G).card = 0}
  have he : {G : SimpleGraph (Fin n) | ∃ U ∈ F, G ∈ E U} = ⋃ U ∈ F, E U := by
    ext G; simp
  change (flagGraphLaw n p).real {G | ∃ U ∈ F, G ∈ E U} ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ U ∈ F, (1-(p:ℝ)^d)^B.card := by
      apply sum_congr rfl
      intro U hu
      have h := rootNeighborsIn_empty_probability p B U (hd.mono_right (mem_powersetCard.mp hu).1)
      rwa [(mem_powersetCard.mp hu).2] at h
    _ = (R.card.choose d : ℝ)*(1-(p:ℝ)^d)^B.card := by simp [F,card_powersetCard]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hp := pow_nonneg p.2.1 d
      have hp' := pow_le_one₀ p.2.1 p.2.2 (n := d)
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp')
        (by convert Real.add_one_le_exp (-(p:ℝ)^d) using 1; ring) B.card
      rw [← Real.exp_nat_mul] at hpow
      convert hpow using 1; ring

/-- Exact observed subset of an arbitrary designated graph edge-test set. -/
def observedEdges {n : ℕ} (X : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) :
    Finset (Sym2 (Fin n)) := X.filter fun e => e ∈ G.edgeSet

/-- An exact observed set is a signed-test event. -/
theorem observedEdges_event {n : ℕ} (X A : Finset (Sym2 (Fin n))) (hA : A ⊆ X) :
    {G : SimpleGraph (Fin n) | observedEdges X G = A} = graphSignedEvent A (X \ A) := by
  ext G
  simp only [Set.mem_ofPred_eq,graphSignedEvent]
  constructor
  · intro h
    constructor
    · intro e he; exact (mem_filter.mp (h.symm ▸ he)).2
    · intro e he hn; exact (mem_sdiff.mp he).2 (h ▸ mem_filter.mpr ⟨(mem_sdiff.mp he).1,hn⟩)
  · rintro ⟨hp,ha⟩
    ext e
    simp only [observedEdges,mem_filter]
    exact ⟨fun he => by by_contra hn; exact ha e (mem_sdiff.mpr ⟨he.1,hn⟩) he.2,
      fun he => ⟨hA he,hp e he⟩⟩

/-- For any fixed exact observation, testing absence of wholly fresh edges
has an exact probability factor; no assumption on adaptive choices is needed. -/
theorem observedEdges_absence_product {n : ℕ} (p : unitInterval)
    (X A T : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ e ∈ X, ¬ e.IsDiag) (hT : ∀ e ∈ T, ¬ e.IsDiag) (hd : Disjoint X T) :
    (flagGraphLaw n p).real ({G | observedEdges X G = A} ∩ graphSignedEvent ∅ T) =
      (flagGraphLaw n p).real {G | observedEdges X G = A} * (1-(p:ℝ))^T.card := by
  rw [observedEdges_event X A hA]
  have he : graphSignedEvent A (X \ A) ∩ graphSignedEvent ∅ T =
      graphSignedEvent A ((X \ A) ∪ T) := by
    ext G
    simp only [graphSignedEvent,Set.mem_inter_iff,Set.mem_ofPred_eq,Finset.notMem_empty,
      IsEmpty.forall_iff,implies_true,true_and,Finset.mem_union]
    constructor
    · rintro ⟨⟨hA,hB⟩,hT⟩
      exact ⟨hA,fun e he => he.elim (hB e) (hT e)⟩
    · rintro ⟨hA,hB⟩
      exact ⟨⟨hA,fun e he => hB e (Or.inl he)⟩,fun e he => hB e (Or.inr he)⟩
  rw [he]
  have hdAT : Disjoint A T := hd.mono_left hA
  have hdA : Disjoint A (X \ A) := Finset.disjoint_left.mpr (fun e he hs => (mem_sdiff.mp hs).2 he)
  have hdUnion : Disjoint A ((X \ A) ∪ T) := by exact disjoint_union_right.mpr ⟨hdA,hdAT⟩
  rw [graphSignedEvent_probability p A ((X \ A) ∪ T) (fun e he => hX e (hA he))
    (fun e he => (mem_union.mp he).elim (fun h => hX e (mem_sdiff.mp h).1) (hT e)) hdUnion,
    graphSignedEvent_probability p A (X \ A) (fun e he => hX e (hA he))
      (fun e he => hX e (mem_sdiff.mp he).1) hdA,
    card_union_of_disjoint (hd.mono_left sdiff_subset),pow_add]
  ring

/-- All exact observations of the designated edge set have total mass one. -/
theorem observedEdges_partition_mass {n : ℕ} (p : unitInterval) (X : Finset (Sym2 (Fin n))) :
    ∑ A ∈ X.powerset, (flagGraphLaw n p).real {G | observedEdges X G = A} = 1 := by
  have hdis : (↑X.powerset : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
      (fun A => {G : SimpleGraph (Fin n) | observedEdges X G = A}) := by
    intro A hA B hB hn
    exact Set.disjoint_left.mpr fun G hG hG' => hn (hG.symm.trans hG')
  rw [← measureReal_biUnion_finset hdis (fun _ _ => (Set.toFinite _).measurableSet)
    (fun _ _ => measure_ne_top _ _)]
  have he : (⋃ A ∈ X.powerset, {G : SimpleGraph (Fin n) | observedEdges X G = A}) = Set.univ := by
    ext G
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    exact ⟨observedEdges X G,mem_powerset.mpr (filter_subset _ _),rfl⟩
  rw [he]
  simp [measureReal_def]

/-- Adaptive union bound for a family selected after observing a fixed
edge set. Its tested absent edges must be disjoint from that edge set.
This is a direct finite probability estimate, not a conditional
independence shortcut. -/
theorem observedEdges_adaptive_absence_bound {n : ℕ} {κ : Type*}
    (p : unitInterval) (X : Finset (Sym2 (Fin n)))
    (F : Finset (Sym2 (Fin n)) → Finset κ)
    (T : Finset (Sym2 (Fin n)) → κ → Finset (Sym2 (Fin n))) (M K : ℕ)
    (hX : ∀ e ∈ X, ¬ e.IsDiag)
    (hcount : ∀ A ⊆ X, (F A).card ≤ M)
    (hT : ∀ A ⊆ X, ∀ w ∈ F A, ∀ e ∈ T A w, ¬ e.IsDiag)
    (hd : ∀ A ⊆ X, ∀ w ∈ F A, Disjoint X (T A w))
    (hK : ∀ A ⊆ X, ∀ w ∈ F A, K ≤ (T A w).card) :
    (flagGraphLaw n p).real {G | ∃ w ∈ F (observedEdges X G),
      ∀ e ∈ T (observedEdges X G) w, e ∉ G.edgeSet} ≤
      (M:ℝ)*Real.exp (-(p:ℝ)*K) := by
  let μ := flagGraphLaw n p
  let E A w := {G : SimpleGraph (Fin n) | observedEdges X G = A} ∩ graphSignedEvent ∅ (T A w)
  have he : {G : SimpleGraph (Fin n) | ∃ w ∈ F (observedEdges X G),
      ∀ e ∈ T (observedEdges X G) w, e ∉ G.edgeSet} =
      ⋃ A ∈ X.powerset, ⋃ w ∈ F A, E A w := by
    ext G
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,E,Set.mem_inter_iff,graphSignedEvent,
      Finset.notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
    constructor
    · rintro ⟨w,hw,ht⟩
      exact ⟨observedEdges X G,mem_powerset.mpr (filter_subset _ _),w,hw,rfl,ht⟩
    · rintro ⟨A,hA,w,hw,heq,ht⟩
      exact ⟨w,heq.symm ▸ hw,heq.symm ▸ ht⟩
  change μ.real _ ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ A ∈ X.powerset, (M:ℝ)*Real.exp (-(p:ℝ)*K)*μ.real {G | observedEdges X G = A} := by
      apply sum_le_sum
      intro A hA
      have hAs := mem_powerset.mp hA
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ w ∈ F A, Real.exp (-(p:ℝ)*K)*μ.real {G | observedEdges X G = A} := by
          apply sum_le_sum
          intro w hw
          change μ.real (E A w) ≤ _
          change μ.real ({G | observedEdges X G = A} ∩ graphSignedEvent ∅ (T A w)) ≤ _
          rw [observedEdges_absence_product p X A (T A w) hAs hX (hT A hAs w hw) (hd A hAs w hw)]
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
          have hpow := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
            (by convert Real.add_one_le_exp (-(p:ℝ)) using 1; ring) (T A w).card
          rw [← Real.exp_nat_mul] at hpow
          apply hpow.trans
          apply Real.exp_le_exp.mpr
          have hk : (K:ℝ) ≤ (T A w).card := by exact_mod_cast hK A hAs w hw
          nlinarith [mul_le_mul_of_nonneg_left hk p.2.1]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          calc
            _ = ((F A).card:ℝ)*Real.exp (-(p:ℝ)*K)*μ.real {G | observedEdges X G = A} := by ring
            _ ≤ _ := by gcongr; exact_mod_cast hcount A hAs
    _ = _ := by
      rw [← mul_sum]
      change (M:ℝ)*Real.exp (-(p:ℝ)*K) *
        (∑ A ∈ X.powerset, (flagGraphLaw n p).real {G | observedEdges X G = A}) = _
      rw [observedEdges_partition_mass,mul_one]

end RandomThresholds
