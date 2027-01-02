module

public import RainbowTrees.Characterization

/-!
# Connected maximin share allocations of goods

The assertions on goods after Proposition 6.4 and Theorem 7.4 of arXiv:2609.38628. The maximin share
`goodsMms G u n` of a valuation `u` for `n` agents is the maximum, over the connected partitions of
the vertices into exactly `n` parts, of the least value of a part, and it is zero if there are fewer
than `n` vertices (`isGreatest_goodsMms`, `goodsMms_eq_zero`).

* `proposition_6_4_goods`: on trees there are connected maximin share allocations of goods.
* `theorem_7_4_goods`: a connected graph has connected maximin share allocations of goods for all
  monotone valuations and all numbers of agents if and only if it is a triangular cactus.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {n : ℕ}

/-- The least value of a part of a partition. -/
def minValue (u : Finset V → ℝ) (P : Finpartition (univ : Finset V)) : ℝ := ⨅ S : P.parts, u S

/-- **The maximin share of a valuation** `u` for `n` agents (Section 6.3 of arXiv:2609.38628): the
maximum of the least value of a part over all connected partitions with exactly `n` parts. It is
zero if there is no such partition. -/
def goodsMms (G : SimpleGraph V) (u : Finset V → ℝ) (n : ℕ) : ℝ :=
  ⨆ P : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts = n},
    minValue u P.1

theorem minValue_le (u : Finset V → ℝ) {P : Finpartition (univ : Finset V)} {S : Finset V}
    (hS : S ∈ P.parts) : minValue u P ≤ u S :=
  ciInf_le (Set.finite_range fun S : P.parts => u S).bddBelow ⟨S, hS⟩

/-- `minValue` is the least value of a part. -/
theorem isLeast_minValue [Nonempty V] (u : Finset V → ℝ) (P : Finpartition (univ : Finset V)) :
    IsLeast (u '' (P.parts : Set (Finset V))) (minValue u P) := by
  have : Nonempty P.parts := (parts_nonempty P).to_subtype
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite (f := fun S : P.parts => u S)
  exact ⟨⟨S, S.2, hS⟩, fun _ ⟨S, hS, h⟩ => h ▸ minValue_le u hS⟩

theorem le_goodsMms (u : Finset V → ℝ) {P : Finpartition (univ : Finset V)}
    (hP : IsConnectedPartition G P) (hn : #P.parts = n) : minValue u P ≤ goodsMms G u n :=
  le_ciSup (f := fun P : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧
      #P.parts = n} => minValue u P.1) (Set.finite_range _).bddAbove
    (⟨P, hP, hn⟩ : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts = n})

/-- `goodsMms` is the maximum of the least values over the connected partitions with `n` parts. -/
theorem isGreatest_goodsMms (u : Finset V → ℝ)
    (h : ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts = n) :
    IsGreatest (minValue u '' {P | IsConnectedPartition G P ∧ #P.parts = n}) (goodsMms G u n) := by
  have : Nonempty {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts = n} :=
    nonempty_subtype.2 h
  obtain ⟨P, hP⟩ := exists_eq_ciSup_of_finite
    (f := fun P : {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧
      #P.parts = n} => minValue u P.1)
  exact ⟨⟨P, P.2, hP⟩, fun _ ⟨Q, hQ, h⟩ => h ▸ le_goodsMms u hQ.1 hQ.2⟩

/-- The maximin share is zero if there is no connected partition with `n` parts. -/
theorem goodsMms_eq_zero (u : Finset V → ℝ)
    (h : ¬ ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts = n) :
    goodsMms G u n = 0 := by
  have : IsEmpty {P : Finpartition (univ : Finset V) // IsConnectedPartition G P ∧ #P.parts = n} :=
    isEmpty_subtype _ |>.2 (not_exists.1 h)
  exact Real.iSup_of_isEmpty _

/-- The maximin share is zero if there are fewer than `n` vertices. -/
theorem goodsMms_eq_zero_of_card_lt (u : Finset V → ℝ) (h : Fintype.card V < n) :
    goodsMms G u n = 0 :=
  goodsMms_eq_zero u fun ⟨P, _, hP⟩ => lemma_6_1_empty h P hP

/-- **Connected MMS allocations of goods** (Section 6.3 of arXiv:2609.38628): connected allocations
in which every agent receives a bundle of at least the value of the maximin share. -/
structure IsGoodsMMSAllocation (G : SimpleGraph V) (u : Fin n → Finset V → ℝ)
    (B : Fin n → Finset V) : Prop where
  /-- The allocation is connected. -/
  connected : IsConnectedAllocation G B
  /-- Every agent receives at least the value of the maximin share. -/
  le_value : ∀ i, goodsMms G (u i) n ≤ u i (B i)

/-- Connected graphs with the packing property have connected MMS allocations of goods. A valuation
is a monotone set function that is zero on the empty set, as a cost is. -/
theorem PackingProperty.exists_isGoodsMMSAllocation (hG : G.Connected) (h : PackingProperty G)
    (hn : 1 ≤ n) {u : Fin n → Finset V → ℝ} (hu : ∀ i, IsMonotoneCost (u i)) :
    ∃ B, IsGoodsMMSAllocation G u B := by
  by_cases hP : ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts = n
  · have hV : n ≤ Fintype.card V := not_lt.1 fun h =>
      let ⟨P, _, hP⟩ := hP; lemma_6_1_empty h P hP
    choose P hP hmms using fun i => (isGreatest_goodsMms (u i) hP).1
    obtain ⟨A, hA, hAP⟩ := h n hn hV P (fun i => (hP i).1) fun i => (hP i).2
    refine ⟨A, ⟨hA, fun i _ => (hAP i).1⟩, fun i => ?_⟩
    obtain ⟨S, hS, hSA⟩ := (hAP i).2
    exact hmms i ▸ (minValue_le (u i) hS).trans ((hu i).mono _ _ hSA)
  · -- all maximin shares are zero, and one agent can receive everything
    have h0 : ∀ i, goodsMms G (u i) n ≤ 0 := fun i => (goodsMms_eq_zero (u i) hP).le
    refine ⟨fun i => if i = ⟨0, hn⟩ then univ else ∅, ⟨?_, fun i hi => ?_⟩, fun i =>
      (h0 i).trans (nonneg_of_isMonotoneCost (hu i) _)⟩
    · refine ⟨fun i j hij => ?_, ?_⟩
      · dsimp only
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hij
        all_goals simp
      · exact fun x => ⟨⟨0, hn⟩, by simp⟩
    · split_ifs at hi ⊢ with h1
      · rw [IsConnectedSet, coe_univ]
        exact (induceUnivIso G).connected_iff.2 hG
      · simp at hi

/-- **Goods on trees** (after Proposition 6.4 of arXiv:2609.38628): for monotone valuations there
are connected MMS allocations of goods on a tree. -/
theorem proposition_6_4_goods (hT : T.IsTree) (hn : 1 ≤ n) {u : Fin n → Finset V → ℝ}
    (hu : ∀ i, IsMonotoneCost (u i)) : ∃ B, IsGoodsMMSAllocation T u B := by
  refine PackingProperty.exists_isGoodsMMSAllocation hT.connected (fun k hk _ P hP hcard => ?_)
    hn hu
  exact proposition_6_4 hT hk (fun i => (P i).parts) (fun i => (hcard i).ge) hP fun i =>
    (P i).disjoint

/-- **Theorem 7.4 and goods** (the remark after Theorem 7.4 of arXiv:2609.38628): a finite connected
graph admits connected MMS allocations of goods for all monotone valuations and all numbers of
agents if and only if it is a triangular cactus. -/
theorem theorem_7_4_goods (hG : G.Connected) :
    IsTriangularCactus G ↔ ∀ n, 1 ≤ n → ∀ u : Fin n → Finset V → ℝ, (∀ i, IsMonotoneCost (u i)) →
      ∃ B, IsGoodsMMSAllocation G u B := by
  have := hG.nonempty
  refine ⟨fun h n hn u hu => (lemma_7_3_packing h).exists_isGoodsMMSAllocation hG hn hu,
    fun h => ?_⟩
  by_contra hcactus
  obtain ⟨P, hP, hcard, -, hno⟩ := lemma_7_1 hG (not_not.1 (mt (lemma_7_2 hG).1 hcactus))
  -- a set has the value one if it contains a member of the partition, and zero otherwise
  let u : Fin 2 → Finset V → ℝ := fun i X => if ∃ S ∈ (P i).parts, S ⊆ X then 1 else 0
  have hu : ∀ i, IsMonotoneCost (u i) := fun i => by
    refine ⟨ite_eq_right ?_, fun X Y hXY => ?_⟩
    · rintro ⟨S, hS, h⟩
      exact ((P i).nonempty_of_mem_parts hS).ne_empty (subset_empty.1 h)
    · dsimp only [u]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨S, hS, hX⟩ := h1
        exact absurd ⟨S, hS, hX.trans hXY⟩ h2
      · exact zero_le_one
      · exact le_rfl
  obtain ⟨B, hB, hval⟩ := h 2 (by omega) u hu
  have hcontain : ∀ i, ∃ S ∈ (P i).parts, S ⊆ B i := fun i => by
    by_contra hi
    have h1 : u i (B i) = 0 := ite_eq_right hi
    obtain ⟨S, hS, hmin⟩ := (isLeast_minValue (u i) (P i)).1
    have h2 : u i S = 1 := ite_eq_left ⟨S, hS, Subset.rfl⟩
    have h3 := le_goodsMms (u i) (hP i) (hcard i)
    linarith [hval i]
  refine hno ⟨B, hB.allocation, fun i => ⟨hB.connected i ?_, hcontain i⟩⟩
  obtain ⟨S, hS, h⟩ := hcontain i
  exact ((P i).nonempty_of_mem_parts hS).mono h

end RainbowTrees
