module

public import RainbowTrees.Rainbow
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Connected maximin share allocations of chores

Theorem 1.3 and Lemmas 6.1 and 6.3 of arXiv:2609.38628. The costs are functions `Finset V → ℝ`,
and the maximin share `mms G κ n` of a cost `κ` for `n` agents is the minimum, over the connected
partitions of the vertices with at most `n` parts, of the largest cost of a part (`isLeast_mms`,
`isGreatest_maxCost`).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {k n : ℕ}

omit [Fintype V] in
/-- **Monotone costs** (Section 1.1 of arXiv:2609.38628). -/
structure IsMonotoneCost (κ : Finset V → ℝ) : Prop where
  /-- The empty set has cost zero. -/
  empty : κ ∅ = 0
  /-- A larger set has a larger cost. -/
  mono : ∀ X Y, X ⊆ Y → κ X ≤ κ Y

omit [Fintype V] in
/-- **Additive costs** (Section 1.1 of arXiv:2609.38628): the cost of a set is the sum of the
costs of its elements. -/
def additiveCost (a : V → ℝ) (X : Finset V) : ℝ := ∑ v ∈ X, a v

omit [Fintype V] in
theorem isMonotoneCost_additiveCost {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) :
    IsMonotoneCost (additiveCost a) :=
  ⟨sum_empty, fun _ _ h => sum_le_sum_of_subset_of_nonneg h fun v _ _ => ha v⟩

/-- The largest cost of a part of a partition. -/
def maxCost (κ : Finset V → ℝ) (P : Finpartition (univ : Finset V)) : ℝ := ⨆ S : P.parts, κ S

/-- **The maximin share** of a cost `κ` for `n` agents ((1) in arXiv:2609.38628): the minimum of the
largest cost of a part over all connected partitions with at most `n` parts. -/
def mms (G : SimpleGraph V) (κ : Finset V → ℝ) (n : ℕ) : ℝ :=
  ⨅ P : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts ≤ n},
    maxCost κ P.1

theorem le_maxCost (κ : Finset V → ℝ) {P : Finpartition (univ : Finset V)} {S : Finset V}
    (hS : S ∈ P.parts) : κ S ≤ maxCost κ P :=
  le_ciSup (Set.finite_range fun S : P.parts => κ S).bddAbove ⟨S, hS⟩

theorem parts_nonempty [Nonempty V] (P : Finpartition (univ : Finset V)) : P.parts.Nonempty := by
  obtain ⟨S, hS, -⟩ := P.exists_mem (mem_univ (Classical.arbitrary V))
  exact ⟨S, hS⟩

theorem maxCost_le [Nonempty V] {κ : Finset V → ℝ} {P : Finpartition (univ : Finset V)} {x : ℝ}
    (h : ∀ S ∈ P.parts, κ S ≤ x) : maxCost κ P ≤ x := by
  have : Nonempty P.parts := (parts_nonempty P).to_subtype
  exact ciSup_le fun S => h S S.2

/-- `maxCost` is the largest cost of a part. -/
theorem isGreatest_maxCost [Nonempty V] (κ : Finset V → ℝ) (P : Finpartition (univ : Finset V)) :
    IsGreatest (κ '' (P.parts : Set (Finset V))) (maxCost κ P) := by
  have : Nonempty P.parts := (parts_nonempty P).to_subtype
  obtain ⟨S, hS⟩ := exists_eq_ciSup_of_finite (f := fun S : P.parts => κ S)
  exact ⟨⟨S, S.2, hS⟩, fun _ ⟨S, hS, h⟩ => h ▸ le_maxCost κ hS⟩

theorem mms_le (κ : Finset V → ℝ) {P : Finpartition (univ : Finset V)}
    (hP : IsConnectedPartition G P) (hn : #P.parts ≤ n) : mms G κ n ≤ maxCost κ P :=
  ciInf_le (Set.finite_range _).bddBelow
    (⟨P, hP, hn⟩ : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts ≤ n})

/-- A connected graph has the connected partition with one part. -/
theorem exists_isConnectedPartition_one (hG : G.Connected) (hn : 1 ≤ n) :
    ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts ≤ n := by
  have := hG.nonempty
  refine ⟨Finpartition.indiscrete univ_nonempty.ne_empty, fun S hS => ?_, by simpa using hn⟩
  rw [Finpartition.indiscrete_parts, mem_singleton] at hS
  subst hS
  rw [IsConnectedSet, coe_univ]
  exact (induceUnivIso G).connected_iff.2 hG

/-- `mms` is the minimum of the largest costs over the connected partitions with at most `n`
parts. -/
theorem isLeast_mms (hG : G.Connected) (κ : Finset V → ℝ) (hn : 1 ≤ n) :
    IsLeast (maxCost κ '' {P | IsConnectedPartition G P ∧ #P.parts ≤ n}) (mms G κ n) := by
  have : Nonempty {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts ≤ n} :=
    nonempty_subtype.2 (exists_isConnectedPartition_one hG hn)
  obtain ⟨P, hP⟩ := exists_eq_ciInf_of_finite
    (f := fun P : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧
      #P.parts ≤ n} => maxCost κ P.1)
  exact ⟨⟨P, P.2, hP⟩, fun _ ⟨Q, hQ, h⟩ => h ▸ mms_le κ hQ.1 hQ.2⟩

omit [Fintype V] in
/-- **Connected allocations** (Section 1.1 of arXiv:2609.38628): allocations in which every nonempty
bundle is connected. -/
structure IsConnectedAllocation {ι : Type*} (G : SimpleGraph V) (B : ι → Finset V) : Prop where
  /-- The bundles are pairwise disjoint and cover the vertices. -/
  allocation : IsAllocation B
  /-- Every nonempty bundle is connected. -/
  connected : ∀ i, (B i).Nonempty → IsConnectedSet G (B i)

/-- **Connected MMS allocations of chores** (Section 1.1 of arXiv:2609.38628): connected
allocations in which the bundle of every agent costs at most the maximin share of this agent. -/
structure IsMMSAllocation (G : SimpleGraph V) (κ : Fin n → Finset V → ℝ) (B : Fin n → Finset V) :
    Prop where
  /-- The allocation is connected. -/
  connected : IsConnectedAllocation G B
  /-- Every agent receives a bundle of at most the cost of the maximin share. -/
  cost_le : ∀ i, κ i (B i) ≤ mms G (κ i) n

omit [Fintype V] in
theorem nonneg_of_isMonotoneCost {κ : Finset V → ℝ} (h : IsMonotoneCost κ) (X : Finset V) :
    0 ≤ κ X := h.empty ▸ h.mono _ _ (empty_subset X)

/-- A rainbow partition for partitions that attain the maximin shares is an MMS allocation. This
holds for every connected graph. -/
theorem IsRainbow.isMMSAllocation (hG : G.Connected) {κ : Fin n → Finset V → ℝ}
    (hκ : ∀ i, IsMonotoneCost (κ i)) {P : Fin n → Finpartition (univ : Finset V)}
    (hP : ∀ i, maxCost (κ i) (P i) = mms G (κ i) n) {B : Fin n → Finset V}
    (hB : IsRainbow G P B) : IsMMSAllocation G κ B := by
  have := hG.nonempty
  refine ⟨⟨hB.allocation, hB.connected⟩, fun i => ?_⟩
  rw [← hP i]
  rcases (B i).eq_empty_or_nonempty with h | h
  · obtain ⟨S, hS⟩ := parts_nonempty (P i)
    rw [h, (hκ i).empty]
    exact (nonneg_of_isMonotoneCost (hκ i) S).trans (le_maxCost _ hS)
  · obtain ⟨S, hS, hBS⟩ := hB.subset i h
    exact ((hκ i).mono _ _ hBS).trans (le_maxCost _ hS)

/-- **Theorem 1.3 (a)** of arXiv:2609.38628, for prescribed partitions: if the connected
partitions `P 1, …, P n` with at most `n` parts attain the maximin shares of the agents, then
there is a connected MMS allocation in which every nonempty bundle `B i` is contained in a member
of `P i`. If there are at least `n` vertices, then the bundles can be chosen nonempty. -/
theorem theorem_1_3_a_strong (hT : T.IsTree) (hn : 1 ≤ n) (κ : Fin n → Finset V → ℝ)
    (hκ : ∀ i, IsMonotoneCost (κ i)) (P : Fin n → Finpartition (univ : Finset V))
    (hP : ∀ i, IsConnectedPartition T (P i)) (hcard : ∀ i, #(P i).parts ≤ n)
    (hmms : ∀ i, maxCost (κ i) (P i) = mms T (κ i) n) :
    (∃ B, IsMMSAllocation T κ B ∧ IsRainbow T P B) ∧
      (n ≤ Fintype.card V →
        ∃ B, IsMMSAllocation T κ B ∧ IsRainbow T P B ∧ ∀ i, (B i).Nonempty) := by
  obtain ⟨⟨B, hB⟩, h⟩ := theorem_1_1 hT hn P hP hcard
  refine ⟨⟨B, hB.isMMSAllocation hT.connected hκ hmms, hB⟩, fun hV => ?_⟩
  obtain ⟨B, hB, hne⟩ := h hV
  exact ⟨B, hB.isMMSAllocation hT.connected hκ hmms, hB, hne⟩

/-- **Theorem 1.3 (a)** of arXiv:2609.38628: for monotone costs of `n` agents on the vertices of a
finite tree there is a connected MMS allocation. If there are at least `n` vertices, then the
bundles can be chosen nonempty. -/
theorem theorem_1_3_a (hT : T.IsTree) (hn : 1 ≤ n) (κ : Fin n → Finset V → ℝ)
    (hκ : ∀ i, IsMonotoneCost (κ i)) :
    (∃ B, IsMMSAllocation T κ B) ∧
      (n ≤ Fintype.card V → ∃ B, IsMMSAllocation T κ B ∧ ∀ i, (B i).Nonempty) := by
  choose P hP hmms using fun i => (isLeast_mms hT.connected (κ i) hn).1
  obtain ⟨⟨B, hB, -⟩, h⟩ := theorem_1_3_a_strong hT hn κ hκ P (fun i => (hP i).1)
    (fun i => (hP i).2) hmms
  refine ⟨⟨B, hB⟩, fun hV => ?_⟩
  obtain ⟨B, hB, -, hne⟩ := h hV
  exact ⟨B, hB, hne⟩

/-! ### Exactly `n` bundles -/

theorem maxCost_le_maxCost [Nonempty V] {κ : Finset V → ℝ} (hκ : IsMonotoneCost κ)
    {P P' : Finpartition (univ : Finset V)} (h : ∀ S ∈ P'.parts, ∃ S' ∈ P.parts, S ⊆ S') :
    maxCost κ P' ≤ maxCost κ P :=
  maxCost_le fun S hS => by
    obtain ⟨S', hS', hSS⟩ := h S hS
    exact (hκ.mono _ _ hSS).trans (le_maxCost κ hS')

/-- **Lemma 6.1** of arXiv:2609.38628: if there are at least `n` vertices, then the maximin share is
also the minimum of the largest cost over the connected partitions with exactly `n` parts. -/
theorem lemma_6_1 (hT : T.IsTree) (hn : 1 ≤ n) (hV : n ≤ Fintype.card V) {κ : Finset V → ℝ}
    (hκ : IsMonotoneCost κ) :
    IsLeast (maxCost κ '' {P | IsConnectedPartition T P ∧ #P.parts = n}) (mms T κ n) := by
  have := hT.connected.nonempty
  have hleast := isLeast_mms hT.connected κ hn
  refine ⟨?_, fun x hx => hleast.2 ?_⟩
  · obtain ⟨P, hP, hmms⟩ := hleast.1
    obtain ⟨P', h1, h2, h3⟩ := exists_connected_refinement hT P hP.1 hP.2 hV
    refine ⟨P', ⟨h1, h2⟩, le_antisymm ?_ (mms_le κ h1 h2.le)⟩
    exact hmms ▸ maxCost_le_maxCost hκ h3
  · obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, ⟨hP.1, hP.2.le⟩, rfl⟩

/-- **Lemma 6.1** of arXiv:2609.38628, second assertion: if there are fewer than `n` vertices, then
there is no partition with exactly `n` parts. -/
theorem lemma_6_1_empty (hV : Fintype.card V < n) (P : Finpartition (univ : Finset V)) :
    #P.parts ≠ n :=
  fun h => by
    have := P.card_parts_le_card
    rw [card_univ] at this
    omega

/-- The nonempty members of an allocation form a partition. -/
def IsAllocation.toFinpartition {ι : Type*} [Fintype ι] {B : ι → Finset V} (hB : IsAllocation B) :
    Finpartition (univ : Finset V) :=
  Finpartition.ofExistsUnique ((univ.image B).erase ∅) (fun _ _ => subset_univ _)
    (fun x _ => by
      obtain ⟨c, hc⟩ := hB.exists_mem x
      refine ⟨B c, ⟨mem_erase.2 ⟨ne_empty_of_mem hc, mem_image_of_mem B (mem_univ c)⟩, hc⟩, ?_⟩
      rintro S ⟨hS, hxS⟩
      obtain ⟨c', -, rfl⟩ := mem_image.1 (mem_of_mem_erase hS)
      rw [hB.eq_of_mem hxS hc])
    (notMem_erase ∅ _)

/-- **Lemma 6.1** of arXiv:2609.38628, third assertion: the maximin share is the minimum, over all
connected allocations to `n` indices, of the largest cost of a bundle. -/
theorem lemma_6_1_allocations (hT : T.IsTree) (hn : 1 ≤ n) {κ : Finset V → ℝ}
    (hκ : IsMonotoneCost κ) :
    IsLeast {x | ∃ B : Fin n → Finset V, IsConnectedAllocation T B ∧ x = ⨆ i, κ (B i)}
      (mms T κ n) := by
  have hne := hT.connected.nonempty
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hleast := isLeast_mms hT.connected κ hn
  constructor
  · obtain ⟨P, ⟨hP, hcard⟩, hmms⟩ := hleast.1
    -- an enumeration of the parts
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := P.parts) (β := Fin n)
      (by simpa using hcard)
    let B : Fin n → Finset V := fun i => if h : ∃ S, g S = i then h.choose.1 else ∅
    have hBg : ∀ S, B (g S) = S := fun S => by
      have h : ∃ S', g S' = g S := ⟨S, rfl⟩
      change (if h : ∃ S', g S' = g S then h.choose.1 else ∅) = S.1
      rw [dite_eq_left h, g.injective h.choose_spec]
    have hB : ∀ i, (∃ S, g S = i) ∨ B i = ∅ := fun i => by
      by_cases h : ∃ S, g S = i
      exacts [.inl h, .inr (dite_eq_right h)]
    refine ⟨B, ⟨⟨fun i j hij => ?_, fun x => ?_⟩, fun i hi => ?_⟩, ?_⟩
    · rcases hB i with ⟨S, rfl⟩ | h
      · rcases hB j with ⟨S', rfl⟩ | h'
        · rw [hBg, hBg]
          exact P.disjoint S.2 S'.2 fun h => hij (by rw [Subtype.ext h])
        · rw [h']; exact disjoint_empty_right _
      · rw [h]; exact disjoint_empty_left _
    · obtain ⟨S, hS, hx⟩ := P.exists_mem (mem_univ x)
      exact ⟨g ⟨S, hS⟩, by rwa [hBg]⟩
    · rcases hB i with ⟨S, rfl⟩ | h
      · rw [hBg]; exact hP _ S.2
      · exact absurd h hi.ne_empty
    · rw [← hmms]
      refine le_antisymm (maxCost_le fun S hS => ?_) (ciSup_le fun i => ?_)
      · exact (congrArg κ (hBg ⟨S, hS⟩)).symm.trans_le
          (le_ciSup (f := fun i => κ (B i)) (Set.finite_range _).bddAbove (g ⟨S, hS⟩))
      · rcases hB i with ⟨S, rfl⟩ | h
        · rw [hBg]; exact le_maxCost κ S.2
        · obtain ⟨S, hS⟩ := parts_nonempty P
          rw [h, hκ.empty]
          exact (nonneg_of_isMonotoneCost hκ S).trans (le_maxCost κ hS)
  · rintro x ⟨B, hB, rfl⟩
    have hmem : ∀ S ∈ (IsAllocation.toFinpartition hB.allocation).parts,
        S ≠ ∅ ∧ ∃ i, B i = S := fun S hS => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hS
      obtain ⟨i, -, h⟩ := mem_image.1 h2
      exact ⟨h1, i, h⟩
    have h1 : IsConnectedPartition T (IsAllocation.toFinpartition hB.allocation) := fun S hS => by
      obtain ⟨h1, i, rfl⟩ := hmem S hS
      exact hB.connected i (nonempty_iff_ne_empty.2 h1)
    have h2 : #(IsAllocation.toFinpartition hB.allocation).parts ≤ n :=
      (card_erase_le.trans card_image_le).trans (by simp)
    refine (mms_le κ h1 h2).trans (maxCost_le fun S hS => ?_)
    obtain ⟨-, i, rfl⟩ := hmem S hS
    exact le_ciSup (f := fun i => κ (B i)) (Set.finite_range _).bddAbove i

/-! ### The converse -/

/-- **Lemma 6.3** of arXiv:2609.38628: for a connected partition `P` with `k` parts there is an
additive cost for which every member of `P` costs at most `1 - η` with `η = 1 / (4 k)`, and every
connected set of cost at most `1 - η` is contained in a member of `P`. -/
theorem lemma_6_3 (hT : T.IsTree) (P : Finpartition (univ : Finset V))
    (hP : IsConnectedPartition T P) (hk : #P.parts = k) :
    ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧
      (∀ S ∈ P.parts, additiveCost a S ≤ 1 - 1 / (4 * k)) ∧
      ∀ S, IsConnectedSet T S → additiveCost a S ≤ 1 - 1 / (4 * k) → ∃ S' ∈ P.parts, S ⊆ S' :=
  exists_additive_cost hT P hP hk

/-- **Theorem 1.3 (b)** of arXiv:2609.38628: if there are connected MMS allocations for all
additive costs of `n` agents on the vertices of a tree `T`, then the conclusion of Theorem 1.1
holds for `T` and `k = n`. -/
theorem theorem_1_3_b (hT : T.IsTree)
    (h : ∀ a : Fin n → V → ℝ, (∀ i v, 0 ≤ a i v) →
      ∃ B, IsMMSAllocation T (fun i => additiveCost (a i)) B) : RainbowConclusion T n := by
  have hne := hT.connected.nonempty
  intro P hP hcard
  suffices hB : ∃ B, IsRainbow T P B from ⟨hB, fun hV => proposition_2_4 hT hV P hB⟩
  by_cases hV : Fintype.card V ≤ n
  · -- the vertices are assigned to different indices
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin n) (by simpa using hV)
    obtain ⟨B, hB, hBg⟩ : ∃ B : Fin n → Finset V, IsAllocation B ∧ ∀ i, ∀ x ∈ B i, g x = i :=
      ⟨_, isAllocation_fibres g, fun i x hx => by simpa using hx⟩
    have hsingle : ∀ i, (B i).Nonempty → ∃ v, B i = {v} := fun i ⟨v, hv⟩ =>
      ⟨v, eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw =>
        g.injective ((hBg i w hw).trans (hBg i v hv).symm)⟩⟩
    refine ⟨B, hB, fun i hi => ?_, fun i hi => ?_⟩ <;>
      obtain ⟨v, hv⟩ := hsingle i hi <;> rw [hv]
    · rw [IsConnectedSet, coe_singleton]
      exact (induce_singleton_eq_top _ _).symm ▸ connected_top
    · exact ⟨(P i).part v, (P i).part_mem.2 (mem_univ v),
        singleton_subset_iff.2 ((P i).mem_part (mem_univ v))⟩
  · choose P' hP' hcard' hsub using fun i =>
      exists_connected_refinement hT (P i) (hP i) (hcard i) (not_le.1 hV).le
    choose a ha hle hmem using fun i => lemma_6_3 hT (P' i) (hP' i) (hcard' i)
    obtain ⟨B, hB, hcost⟩ := h a ha
    refine ⟨B, hB.allocation, hB.connected, fun i hi => ?_⟩
    obtain ⟨S, hS, hBS⟩ := hmem i (B i) (hB.connected i hi) ((hcost i).trans
      ((mms_le _ (hP' i) (hcard' i).le).trans (maxCost_le (hle i))))
    obtain ⟨S', hS', hSS⟩ := hsub i S hS
    exact ⟨S', hS', hBS.trans hSS⟩

end RainbowTrees
