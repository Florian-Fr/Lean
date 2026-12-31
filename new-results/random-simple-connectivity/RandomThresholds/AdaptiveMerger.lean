import RandomThresholds.MarkedEntropyArithmetic

/-!
# Finite adaptive selective merger algorithm

A terminal quotient in the sharp proof is chosen after observing the random
sample. Here the deterministic partition construction is made explicit.
Any eligibility predicate on disjoint child classes is allowed. Starting
from singletons, certified classes are preserved under every merger, and
the number of classes strictly falls. If first oversized mergers are excluded,
all terminal classes remain small. Their exceptional labels belong to the
union of all small nonsingleton candidate classes.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An actual finite partition of the original labels. -/
structure MergePartition (V : Type*) [DecidableEq V] [Fintype V] where
  blocks : Finset (Finset V)
  nonempty : ∀ A ∈ blocks, A.Nonempty
  disjoint : (↑blocks : Set (Finset V)).PairwiseDisjoint id
  cover : blocks.biUnion id = univ

/-- The initial partition is the singleton partition of the original labels. -/
def singletonMergePartition (V : Type*) [DecidableEq V] [Fintype V] : MergePartition V where
  blocks := univ.image fun v => ({v} : Finset V)
  nonempty := by
    intro A hA
    obtain ⟨v,_,rfl⟩ := mem_image.mp hA
    exact singleton_nonempty v
  disjoint := by
    intro A hA B hB hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    change Disjoint ({a} : Finset V) {b}
    rw [Finset.disjoint_left]
    intro x hx hy
    have he : a=b := (mem_singleton.mp hx).symm.trans (mem_singleton.mp hy)
    exact hne (by rw [he])
  cover := by
    ext v
    simp only [mem_biUnion,mem_image,mem_univ,true_and,id_eq]
    exact ⟨fun _ => trivial,fun _ => ⟨{v},⟨v,rfl⟩,mem_singleton_self _⟩⟩

/-- The union of a family of original label blocks. -/
def mergeUnion (F : Finset (Finset V)) : Finset V := F.biUnion id

/-- Blocks after merging a family of children. -/
def mergedBlocks (P : MergePartition V) (F : Finset (Finset V)) : Finset (Finset V) :=
  insert (mergeUnion F) (P.blocks \ F)

theorem mergeUnion_nonempty (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hFn : F.Nonempty) : (mergeUnion F).Nonempty := by
  obtain ⟨A,hA⟩ := hFn
  obtain ⟨v,hv⟩ := P.nonempty A (hF hA)
  exact ⟨v,mem_biUnion.mpr ⟨A,hA,hv⟩⟩

theorem mergeUnion_disjoint_remaining (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) {B : Finset V} (hB : B ∈ P.blocks \ F) :
    Disjoint (mergeUnion F) B := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  have hB' := mem_sdiff.mp hB
  have hne : A ≠ B := fun h => hB'.2 (h ▸ hA)
  have hd : Disjoint A B := P.disjoint (hF hA) hB'.1 hne
  exact Finset.disjoint_left.mp hd hvA hv'

/-- A nontrivial merge gives an actual partition again. -/
def mergePartition (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hFn : F.Nonempty) : MergePartition V where
  blocks := mergedBlocks P F
  nonempty := by
    intro B hB
    rcases mem_insert.mp hB with h | h
    · subst B
      exact mergeUnion_nonempty P F hF hFn
    · exact P.nonempty B (mem_sdiff.mp h).1
  disjoint := by
    intro A hA B hB hne
    change Disjoint A B
    rcases mem_insert.mp hA with hA | hA <;> rcases mem_insert.mp hB with hB | hB
    · exact False.elim (hne (hA.trans hB.symm))
    · subst A
      exact mergeUnion_disjoint_remaining P F hF hB
    · subst B
      exact (mergeUnion_disjoint_remaining P F hF hA).symm
    · exact P.disjoint (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1 hne
  cover := by
    ext v
    simp only [mem_univ, iff_true]
    have hv : v ∈ P.blocks.biUnion id := by rw [P.cover]; exact mem_univ _
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    by_cases hAF : A ∈ F
    · exact mem_biUnion.mpr ⟨mergeUnion F,mem_insert_self _ _,mem_biUnion.mpr ⟨A,hAF,hvA⟩⟩
    · exact mem_biUnion.mpr ⟨A,mem_insert_of_mem (mem_sdiff.mpr ⟨hA,hAF⟩),hvA⟩

/-- The new merged block is not an old remaining block. -/
theorem mergeUnion_not_mem_remaining (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hFn : F.Nonempty) :
    mergeUnion F ∉ P.blocks \ F := by
  intro h
  have hd := mergeUnion_disjoint_remaining P F hF h
  have hn := mergeUnion_nonempty P F hF hFn
  obtain ⟨v,hv⟩ := hn
  exact Finset.disjoint_left.mp hd hv hv

/-- A merge of q children removes exactly q-1 classes. -/
theorem mergePartition_card (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hFn : F.Nonempty) :
    (mergePartition P F hF hFn).blocks.card = P.blocks.card-F.card+1 := by
  change (insert (mergeUnion F) (P.blocks \ F)).card = _
  rw [card_insert_of_notMem (mergeUnion_not_mem_remaining P F hF hFn),card_sdiff_of_subset hF]

theorem mergePartition_decreases (P : MergePartition V) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hF2 : 2 ≤ F.card) :
    (mergePartition P F hF (card_pos.mp (by omega))).blocks.card < P.blocks.card := by
  rw [mergePartition_card]
  have hcard := card_le_card hF
  omega

/-- Certified candidate ancestry. Eligibility E can include actual top test
presence and geometric witness conditions. Singleton leaves require no tests. -/
inductive MergerCandidate (E : Finset (Finset V) → Prop) : Finset V → Prop
  | singleton (v : V) : MergerCandidate E {v}
  | combine (F : Finset (Finset V)) (hF : 2 ≤ F.card)
      (hdisjoint : (↑F : Set (Finset V)).PairwiseDisjoint id)
      (hE : E F) (hc : ∀ A ∈ F, MergerCandidate E A) :
      MergerCandidate E (mergeUnion F)

omit [Fintype V] in
/-- Every certified candidate contains at least one original label. -/
theorem MergerCandidate.nonempty {E : Finset (Finset V) → Prop} {A : Finset V}
    (h : MergerCandidate E A) : A.Nonempty := by
  induction h with
  | singleton v => exact singleton_nonempty v
  | combine F hF hdisj hE hc ih =>
    obtain ⟨B,hB⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨v,hv⟩ := ih B hB
    exact ⟨v,mem_biUnion.mpr ⟨B,hB,hv⟩⟩

/-- All classes of a partition have an eligible merger ancestry. -/
def PartitionCertified (E : Finset (Finset V) → Prop) (P : MergePartition V) : Prop :=
  ∀ A ∈ P.blocks, MergerCandidate E A

/-- All original-label classes are below the size cutoff L. -/
def PartitionSmall (L : ℕ) (P : MergePartition V) : Prop :=
  ∀ A ∈ P.blocks, A.card < L

/-- No eligible nontrivial family of current classes remains. -/
def PartitionTerminal (E : Finset (Finset V) → Prop) (P : MergePartition V) : Prop :=
  ∀ F ⊆ P.blocks, 2 ≤ F.card → ¬ E F

theorem singletonPartition_certified (E : Finset (Finset V) → Prop) :
    PartitionCertified E (singletonMergePartition V) := by
  intro A hA
  obtain ⟨v,_,rfl⟩ := mem_image.mp hA
  exact MergerCandidate.singleton v

theorem singletonPartition_small {L : ℕ} (hL : 1 < L) :
    PartitionSmall L (singletonMergePartition V) := by
  intro A hA
  obtain ⟨v,_,rfl⟩ := mem_image.mp hA
  simpa using hL

theorem mergePartition_certified (E : Finset (Finset V) → Prop) (P : MergePartition V)
    (hc : PartitionCertified E P) (F : Finset (Finset V))
    (hF : F ⊆ P.blocks) (hF2 : 2 ≤ F.card) (hE : E F) :
    PartitionCertified E (mergePartition P F hF (card_pos.mp (by omega))) := by
  intro A hA
  rcases mem_insert.mp hA with h | h
  · subst A
    refine MergerCandidate.combine F hF2 ?_ hE (fun B hB => hc B (hF hB))
    intro B hB C hC hne
    exact P.disjoint (hF hB) (hF hC) hne
  · exact hc A (mem_sdiff.mp h).1

/-- If no first oversized merger of small certified classes exists, every
eligible merge of a small certified partition stays small. -/
theorem mergePartition_small (E : Finset (Finset V) → Prop) (L : ℕ)
    (hsafe : ∀ F : Finset (Finset V), 2 ≤ F.card →
      (↑F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate E A ∧ A.card<L) →
      E F → (mergeUnion F).card<L)
    (P : MergePartition V) (hc : PartitionCertified E P) (hs : PartitionSmall L P)
    (F : Finset (Finset V)) (hF : F ⊆ P.blocks) (hF2 : 2 ≤ F.card) (hE : E F) :
    PartitionSmall L (mergePartition P F hF (card_pos.mp (by omega))) := by
  intro A hA
  rcases mem_insert.mp hA with h | h
  · subst A
    refine hsafe F hF2 ?_ (fun B hB => ⟨hc B (hF hB),hs B (hF hB)⟩) hE
    intro B hB C hC hne
    exact P.disjoint (hF hB) (hF hC) hne
  · exact hs A (mem_sdiff.mp h).1


/-- Any small certified partition can be merged to a terminal one, staying
small and certified, provided the first oversized merger is excluded.
Termination uses the actual strictly decreasing number of blocks. -/
theorem terminal_small_from_partition (E : Finset (Finset V) → Prop) (L : ℕ)
    (hsafe : ∀ F : Finset (Finset V), 2 ≤ F.card →
      (↑F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate E A ∧ A.card<L) →
      E F → (mergeUnion F).card<L)
    (P : MergePartition V) (hc : PartitionCertified E P) (hs : PartitionSmall L P) :
    ∃ Q : MergePartition V, PartitionCertified E Q ∧ PartitionSmall L Q ∧ PartitionTerminal E Q := by
  classical
  have haux : ∀ m : ℕ, ∀ P : MergePartition V, P.blocks.card=m →
      PartitionCertified E P → PartitionSmall L P →
      ∃ Q : MergePartition V, PartitionCertified E Q ∧ PartitionSmall L Q ∧ PartitionTerminal E Q := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hP hc hs
      by_cases ht : PartitionTerminal E P
      · exact ⟨P,hc,hs,ht⟩
      · unfold PartitionTerminal at ht
        push Not at ht
        obtain ⟨F,hF,hF2,hE⟩ := ht
        let Q := mergePartition P F hF (card_pos.mp (show 0 < F.card by omega))
        have hQ : Q.blocks.card < m := by
          rw [← hP]
          exact mergePartition_decreases P F hF hF2
        exact ih Q.blocks.card hQ Q rfl
          (mergePartition_certified E P hc F hF hF2 hE)
          (mergePartition_small E L hsafe P hc hs F hF hF2 hE)
  exact haux P.blocks.card P rfl hc hs

/-- The actual algorithm starts at the singleton partition. Excluding every
first oversized merger yields a terminal partition of certified small classes. -/
theorem terminal_small_partition_exists (E : Finset (Finset V) → Prop) {L : ℕ} (hL : 1 < L)
    (hsafe : ∀ F : Finset (Finset V), 2 ≤ F.card →
      (↑F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate E A ∧ A.card<L) →
      E F → (mergeUnion F).card<L) :
    ∃ Q : MergePartition V, PartitionCertified E Q ∧ PartitionSmall L Q ∧ PartitionTerminal E Q :=
  terminal_small_from_partition E L hsafe (singletonMergePartition V)
    (singletonPartition_certified E) (singletonPartition_small hL)

/-- All small nonsingleton candidate label sets, independently of which
partition the algorithm chooses. This family is finite on the original labels. -/
def smallCandidateSets (E : Finset (Finset V) → Prop) (L : ℕ) : Finset (Finset V) :=
  (univ : Finset (Finset V)).filter (fun A => MergerCandidate E A ∧ 2 ≤ A.card ∧ A.card<L)

/-- The exceptional original labels in a partition: labels contained in
nonsingleton classes. -/
def partitionExceptionalLabels (P : MergePartition V) : Finset V :=
  (P.blocks.filter (fun A => 2 ≤ A.card)).biUnion id

/-- Exceptional labels of any certified small partition lie in the union of
all small nonsingleton candidate label sets. Hence one unconditional mass bound
on all candidates controls every possible adaptive terminal partition. -/
theorem partitionExceptionalLabels_subset (E : Finset (Finset V) → Prop) (L : ℕ)
    (P : MergePartition V) (hc : PartitionCertified E P) (hs : PartitionSmall L P) :
    partitionExceptionalLabels P ⊆ mergeUnion (smallCandidateSets E L) := by
  classical
  intro v hv
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  obtain ⟨hAp,hA2⟩ := mem_filter.mp hA
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hc A hAp,hA2,hs A hAp⟩,hvA⟩

/-- Final deterministic selection theorem, with both the size cutoff and the
unconditional all-candidate exceptional label budget. -/
theorem terminal_partition_with_exceptional_budget (E : Finset (Finset V) → Prop)
    {L m : ℕ} (hL : 1 < L)
    (hsafe : ∀ F : Finset (Finset V), 2 ≤ F.card →
      (↑F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate E A ∧ A.card<L) →
      E F → (mergeUnion F).card<L)
    (hmass : (mergeUnion (smallCandidateSets E L)).card ≤ m) :
    ∃ Q : MergePartition V, PartitionCertified E Q ∧ PartitionSmall L Q ∧
      PartitionTerminal E Q ∧ (partitionExceptionalLabels Q).card ≤ m := by
  obtain ⟨Q,hc,hs,ht⟩ := terminal_small_partition_exists E hL hsafe
  exact ⟨Q,hc,hs,ht,(card_le_card (partitionExceptionalLabels_subset E L Q hc hs)).trans hmass⟩

/-- The deterministic certificate-cover premise that converts actual encoded
test witnesses into all possible small candidates. This lemma ensures that the
algorithm's adaptive label set is covered by the realized finite certificate
family, without any assumption of post-selection independence. -/
theorem all_small_candidates_covered_by_test_family {ι κ : Type*}
    (E : Finset (Finset V) → Prop) (L : ℕ)
    (F : Finset κ) (C : κ → TestedCandidate V ι) (ω : Set ι)
    (hcover : ∀ A ∈ smallCandidateSets E L, ∃ w ∈ F, A = (C w).labels ∧ ω ∈ testEvent (C w).tests) :
    mergeUnion (smallCandidateSets E L) ⊆
      (F.filter (fun w => ω ∈ testEvent (C w).tests)).biUnion (fun w => (C w).labels) := by
  classical
  intro v hv
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  obtain ⟨w,hw,hA',hω⟩ := hcover A hA
  exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,hω⟩,hA' ▸ hvA⟩


/-- Actual union of original labels of all realized certificates. -/
def realizedCandidateLabels {ι κ : Type*}
    (F : Finset κ) (C : κ → TestedCandidate V ι) (ω : Set ι) : Finset V :=
  (F.filter (fun w => ω ∈ testEvent (C w).tests)).biUnion (fun w => (C w).labels)

/-- The root event for a given label v, before any adaptive partition is selected. -/
def candidateLabelEvent {ι κ : Type*}
    (F : Finset κ) (C : κ → TestedCandidate V ι) (v : V) : Set (Set ι) :=
  ⋃ x ∈ F.filter (fun x => v ∈ (C x).labels), testEvent (C x).tests

omit [Fintype V] in
theorem mem_realizedCandidateLabels {ι κ : Type*}
    (F : Finset κ) (C : κ → TestedCandidate V ι) (ω : Set ι) (v : V) :
    v ∈ realizedCandidateLabels F C ω ↔ ω ∈ candidateLabelEvent F C v := by
  classical
  simp only [realizedCandidateLabels,candidateLabelEvent,mem_biUnion,mem_filter,Set.mem_iUnion]
  aesop

/-- The count of labels in the realized union equals the number of corresponding
root events. -/
theorem realizedCandidateLabels_count {ι κ : Type*}
    (F : Finset κ) (C : κ → TestedCandidate V ι) (ω : Set ι) :
    ((realizedCandidateLabels F C ω).card : ℝ) =
      rootEventCount univ (candidateLabelEvent F C) ω := by
  classical
  unfold rootEventCount
  simp only [Set.indicator_apply,Pi.one_apply,← mem_realizedCandidateLabels,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The actual realized-label union is small in probability once its weighted
first moment per original vertex tends to zero. -/
theorem realized_candidate_labels_fraction_vanish {V ι κ : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Finite (ι n)]
    (u : ∀ n, Set (ι n)) (p : ℕ → unitInterval) (F : ∀ n, Finset (κ n))
    (C : ∀ n, κ n → TestedCandidate (V n) (ι n))
    (hT : ∀ n, ∀ x ∈ F n, (↑(C n x).tests : Set (ι n)) ⊆ u n)
    (hV : ∀ᶠ n : ℕ in Filter.atTop, 0 < Fintype.card (V n))
    (hmass : Filter.Tendsto (fun n =>
      (∑ v : V n, rootCandidateWeight (p n) (F n) (C n) v)/(Fintype.card (V n) : ℝ))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n => (ProbabilityTheory.setBernoulli (u n) (p n)).real
      {ω | ε*(Fintype.card (V n) : ℝ) ≤ (realizedCandidateLabels (F n) (C n) ω).card})
      Filter.atTop (nhds 0) := by
  simp_rw [realizedCandidateLabels_count]
  exact root_candidate_fraction_vanish u p F C hT (fun n => candidateLabelEvent (F n) (C n))
    (fun _ _ => rfl) hV hmass hε

open Filter Topology MeasureTheory ProbabilityTheory in
/-- Actual probabilistic terminal-partition selection. The input certificate
families are deterministic enumerations of all possible realizations. If
any first oversized merger must realize a large certificate, and every
small nonsingleton candidate is represented by a realized small certificate,
then the computed terminal partition exists with high probability and has
an arbitrarily small exceptional vertex fraction. -/
theorem terminal_merger_whp_from_certificates {V ι κ κ' : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Finite (ι n)]
    (u : ∀ n, Set (ι n)) (p : ℕ → unitInterval)
    (E : ∀ n, Set (ι n) → Finset (Finset (V n)) → Prop)
    (L : ℕ → ℕ) (small : ∀ n, Finset (κ n))
    (C : ∀ n, κ n → TestedCandidate (V n) (ι n))
    (large : ∀ n, Finset (κ' n)) (T : ∀ n, κ' n → Finset (ι n))
    (hT : ∀ n, ∀ x ∈ small n, (↑(C n x).tests : Set (ι n)) ⊆ u n)
    (hV : ∀ᶠ n : ℕ in atTop, 0 < Fintype.card (V n))
    (hL : ∀ᶠ n : ℕ in atTop, 1 < L n)
    (hlarge : Tendsto (fun n => (setBernoulli (u n) (p n)).real
      (⋃ x ∈ large n, testEvent (T n x))) atTop (𝓝 0))
    (hmass : Tendsto (fun n =>
      (∑ v : V n, rootCandidateWeight (p n) (small n) (C n) v)/(Fintype.card (V n) : ℝ))
      atTop (𝓝 0))
    (hoversize : ∀ n ω (F : Finset (Finset (V n))), 2 ≤ F.card →
      (↑F : Set (Finset (V n))).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate (E n ω) A ∧ A.card<L n) →
      E n ω F → L n ≤ (mergeUnion F).card →
      ∃ w ∈ large n, ω ∈ testEvent (T n w))
    (hcover : ∀ n ω A, A ∈ smallCandidateSets (E n ω) (L n) →
      ∃ w ∈ small n, A=(C n w).labels ∧ ω ∈ testEvent (C n w).tests)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (p n)).real
      {ω | ∃ Q : MergePartition (V n), PartitionCertified (E n ω) Q ∧
        PartitionSmall (L n) Q ∧ PartitionTerminal (E n ω) Q ∧
        ((partitionExceptionalLabels Q).card : ℝ) ≤ ε*(Fintype.card (V n) : ℝ)}) atTop (𝓝 1) := by
  let Bad1 (n : ℕ) := ⋃ x ∈ large n, testEvent (T n x)
  let Bad2 (n : ℕ) : Set (Set (ι n)) := {ω |
    ε*(Fintype.card (V n) : ℝ) ≤ (realizedCandidateLabels (small n) (C n) ω).card}
  have hsmall : Tendsto (fun n => (setBernoulli (u n) (p n)).real (Bad2 n)) atTop (𝓝 0) :=
    realized_candidate_labels_fraction_vanish u p small C hT hV hmass hε
  have hzero := negligible_union (fun n => setBernoulli (u n) (p n)) Bad1 Bad2 hlarge hsmall
  refine tendsto_prob_one_of_bad (fun n => setBernoulli (u n) (p n)) _ _
    (fun _ => (Set.toFinite _).measurableSet) hzero ?_
  filter_upwards [hL] with n hn
  intro ω hω
  by_contra hbad
  have hbad1 : ω ∉ Bad1 n := fun h => hbad (Set.mem_union_left _ h)
  have hbad2 : ω ∉ Bad2 n := fun h => hbad (Set.mem_union_right _ h)
  have hs : ∀ F : Finset (Finset (V n)), 2 ≤ F.card →
      (↑F : Set (Finset (V n))).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate (E n ω) A ∧ A.card<L n) →
      E n ω F → (mergeUnion F).card<L n := by
    intro F hF hd hc he
    by_contra! h
    obtain ⟨w,hw,hω'⟩ := hoversize n ω F hF hd hc he h
    exact hbad1 (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,hω'⟩⟩)
  obtain ⟨Q,hc,hq,ht⟩ := terminal_small_partition_exists (E n ω) hn hs
  have hqMass : (partitionExceptionalLabels Q).card ≤ (realizedCandidateLabels (small n) (C n) ω).card :=
    card_le_card ((partitionExceptionalLabels_subset (E n ω) (L n) Q hc hq).trans
      (all_small_candidates_covered_by_test_family (E n ω) (L n) (small n) (C n) ω (hcover n ω)))
  have hh : ((realizedCandidateLabels (small n) (C n) ω).card : ℝ) ≤
    ε*(Fintype.card (V n) : ℝ) := by
    change ¬ (ε*(Fintype.card (V n) : ℝ) ≤ (realizedCandidateLabels (small n) (C n) ω).card) at hbad2
    exact (lt_of_not_ge hbad2).le
  exact hω ⟨Q,hc,hq,ht,(by exact_mod_cast hqMass :
    ((partitionExceptionalLabels Q).card : ℝ) ≤ (realizedCandidateLabels (small n) (C n) ω).card).trans hh⟩

end RandomThresholds
