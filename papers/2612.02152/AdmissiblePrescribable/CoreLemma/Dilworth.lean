module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

/-!
# Dilworth truncation for intersections of sets (Core Lemma, combinatorial step)

Let `A : ι → Finset U` with `#(A j) ≤ D`. For nonempty `I ⊆ ι` write `A_I = ⋂_{j ∈ I} A j` and
`g I = D - #A_I`. A weight `δ : ι → ℕ` is *feasible* if `∑_{i ∈ I} δ i ≤ g I` for all nonempty
`I`.

`exists_dilworth`: there are a feasible `δ` and a partition `𝓑` of `ι` (into nonempty blocks) with
`∑ δ + ∑_{B ∈ 𝓑} #A_B = #𝓑 * D`, i.e. `∑ δ = ∑_{B ∈ 𝓑} g B`.

This is the classical greedy argument for the intersecting-submodular function `g`
(`#A_{I ∪ J} + #A_{I ∩ J} ≥ #A_I + #A_J` when `I ∩ J ≠ ∅`): a feasible `δ` of maximal total weight
puts every index into a tight set, tight sets that meet have a tight union, and the maximal tight
sets partition `ι`. It replaces Lemma 2.8 of Brakensiek–Gopi–Makam (arXiv:2206.05256) in the
proof of the upper bound of their Theorem 1.16.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace CoreLemma

variable {ι U : Type*} [Fintype U] [DecidableEq U]

/-- `A_I = ⋂_{j ∈ I} A j` (the whole of `U` for `I = ∅`). -/
def interS (A : ι → Finset U) (I : Finset ι) : Finset U := I.inf A

/-- Feasible weights: `∑_{i ∈ I} δ i + #A_I ≤ D` for all nonempty `I`. -/
def Feasible (A : ι → Finset U) (D : ℕ) (δ : ι → ℕ) : Prop :=
  ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, δ i + (interS A I).card ≤ D

/-- A tight set: `∑_{i ∈ I} δ i + #A_I = D`. -/
def Tight (A : ι → Finset U) (D : ℕ) (δ : ι → ℕ) (I : Finset ι) : Prop :=
  I.Nonempty ∧ ∑ i ∈ I, δ i + (interS A I).card = D

theorem interS_union [DecidableEq ι] (A : ι → Finset U) (I J : Finset ι) :
    interS A (I ∪ J) = interS A I ∩ interS A J := by
  simp [interS, Finset.inf_union]

theorem interS_anti (A : ι → Finset U) {I J : Finset ι} (h : I ⊆ J) :
    interS A J ⊆ interS A I :=
  Finset.inf_mono h

theorem interS_subset (A : ι → Finset U) {I : Finset ι} {j : ι} (hj : j ∈ I) :
    interS A I ⊆ A j :=
  Finset.inf_le hj

theorem card_interS_le (A : ι → Finset U) {D : ℕ} (hA : ∀ j, (A j).card ≤ D) {I : Finset ι}
    (hI : I.Nonempty) : (interS A I).card ≤ D := by
  obtain ⟨j, hj⟩ := hI
  exact (card_le_card (interS_subset A hj)).trans (hA j)

/-- Supermodularity of `I ↦ #A_I`. -/
theorem card_interS_supermod [DecidableEq ι] (A : ι → Finset U) (I J : Finset ι) :
    (interS A I).card + (interS A J).card ≤
      (interS A (I ∪ J)).card + (interS A (I ∩ J)).card := by
  have hsub : interS A I ∪ interS A J ⊆ interS A (I ∩ J) :=
    union_subset (interS_anti A inter_subset_left) (interS_anti A inter_subset_right)
  rw [interS_union, ← card_union_add_card_inter (interS A I) (interS A J), add_comm]
  exact Nat.add_le_add_left (card_le_card hsub) _

/-- Tight sets that meet have a tight union. -/
theorem Tight.union [DecidableEq ι] {A : ι → Finset U} {D : ℕ} {δ : ι → ℕ} (hδ : Feasible A D δ)
    {I J : Finset ι} (hI : Tight A D δ I) (hJ : Tight A D δ J) (h : (I ∩ J).Nonempty) :
    Tight A D δ (I ∪ J) := by
  refine ⟨hI.1.mono subset_union_left, ?_⟩
  have hs := sum_union_inter (s₁ := I) (s₂ := J) (f := δ)
  have hU := hδ (I ∪ J) (hI.1.mono subset_union_left)
  have hV := hδ (I ∩ J) h
  have hm := card_interS_supermod A I J
  have h1 := hI.2
  have h2 := hJ.2
  omega

/-- A nonempty finite family of tight sets all containing `i` has a tight union. -/
theorem tight_sup [DecidableEq ι] {A : ι → Finset U} {D : ℕ} {δ : ι → ℕ} (hδ : Feasible A D δ) (i : ι)
    (S : Finset (Finset ι)) (hS : S.Nonempty) (hT : ∀ I ∈ S, Tight A D δ I ∧ i ∈ I) :
    Tight A D δ (S.sup id) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert I S hIS ih =>
    rw [sup_insert]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using (hT I (mem_insert_self _ _)).1
    · have hS' := ih hne fun J hJ => hT J (mem_insert_of_mem hJ)
      have hI := hT I (mem_insert_self _ _)
      obtain ⟨J, hJ⟩ := hne
      refine Tight.union hδ hI.1 hS' ⟨i, mem_inter.2 ⟨hI.2, ?_⟩⟩
      exact (le_sup (f := id) hJ) (hT J (mem_insert_of_mem hJ)).2

theorem feasible_le {A : ι → Finset U} {D : ℕ} {δ : ι → ℕ} (hδ : Feasible A D δ) (i : ι) :
    δ i ≤ D := by
  have := hδ {i} (singleton_nonempty i)
  simp only [sum_singleton] at this
  omega

/-- A feasible weight of maximal total weight. -/
theorem exists_max_feasible [Fintype ι] (A : ι → Finset U) {D : ℕ} (hA : ∀ j, (A j).card ≤ D) :
    ∃ δ, Feasible A D δ ∧ ∀ δ', Feasible A D δ' → ∑ i, δ' i ≤ ∑ i, δ i := by
  classical
  let S := (Fintype.piFinset fun _ : ι => range (D + 1)).filter (Feasible A D)
  have h0 : (fun _ : ι => 0) ∈ S := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => by simp, fun I hI => ?_⟩
    simpa using card_interS_le A hA hI
  obtain ⟨δ, hδS, hmax⟩ := S.exists_max_image (fun δ => ∑ i, δ i) ⟨_, h0⟩
  refine ⟨δ, (mem_filter.1 hδS).2, fun δ' hδ' => hmax δ' (mem_filter.2 ⟨?_, hδ'⟩)⟩
  exact Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (feasible_le hδ' i))

/-- For a maximal feasible weight, every index lies in a tight set. -/
theorem exists_tight_of_max [Fintype ι] [DecidableEq ι] {A : ι → Finset U} {D : ℕ} {δ : ι → ℕ} (hδ : Feasible A D δ)
    (hmax : ∀ δ', Feasible A D δ' → ∑ i, δ' i ≤ ∑ i, δ i) (i : ι) :
    ∃ I, Tight A D δ I ∧ i ∈ I := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  let δ' : ι → ℕ := fun j => δ j + if j = i then 1 else 0
  have hsum : ∀ I : Finset ι, ∑ j ∈ I, δ' j = ∑ j ∈ I, δ j + if i ∈ I then 1 else 0 := by
    intro I
    simp only [δ', sum_add_distrib, sum_ite_eq']
  have hfeas : Feasible A D δ' := by
    intro I hI
    rw [hsum]
    by_cases hi : i ∈ I
    · have h1 := hδ I hI
      have h2 : ∑ j ∈ I, δ j + (interS A I).card ≠ D := fun h => hne I ⟨hI, h⟩ hi
      simp only [hi, ↓reduceIte]
      omega
    · simpa [hi] using hδ I hI
  have := hmax δ' hfeas
  rw [hsum] at this
  simp only [mem_univ, ↓reduceIte] at this
  omega

/-- **Dilworth truncation.** There are a feasible `δ` and a partition `𝓑` of `ι` into nonempty
blocks with `∑ δ + ∑_{B ∈ 𝓑} #A_B = #𝓑 * D`. -/
theorem exists_dilworth [Fintype ι] [DecidableEq ι] (A : ι → Finset U) {D : ℕ} (hA : ∀ j, (A j).card ≤ D) :
    ∃ δ : ι → ℕ, Feasible A D δ ∧ ∃ 𝓑 : Finset (Finset ι), (∀ B ∈ 𝓑, B.Nonempty) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧ (∀ i, ∃ B ∈ 𝓑, i ∈ B) ∧
      ∑ i, δ i + ∑ B ∈ 𝓑, (interS A B).card = 𝓑.card * D := by
  classical
  obtain ⟨δ, hδ, hmax⟩ := exists_max_feasible A hA
  refine ⟨δ, hδ, ?_⟩
  -- the maximal tight set through `i`
  let T : ι → Finset (Finset ι) := fun i => univ.filter fun I => Tight A D δ I ∧ i ∈ I
  have hTne : ∀ i, (T i).Nonempty := fun i => by
    obtain ⟨I, hI⟩ := exists_tight_of_max hδ hmax i
    exact ⟨I, mem_filter.2 ⟨mem_univ _, hI⟩⟩
  let blk : ι → Finset ι := fun i => (T i).sup id
  have hblk : ∀ i, Tight A D δ (blk i) := fun i =>
    tight_sup hδ i _ (hTne i) fun I hI => (mem_filter.1 hI).2
  have hmem : ∀ i, i ∈ blk i := fun i => by
    obtain ⟨I, hI⟩ := hTne i
    exact (le_sup (f := id) hI) (mem_filter.1 hI).2.2
  have hmaxl : ∀ i I, Tight A D δ I → i ∈ I → I ⊆ blk i := fun i I hI hi =>
    le_sup (f := id) (mem_filter.2 ⟨mem_univ _, hI, hi⟩)
  have hdisj : ∀ i j, (blk i ∩ blk j).Nonempty → blk i = blk j := by
    intro i j h
    have hu := Tight.union hδ (hblk i) (hblk j) h
    apply le_antisymm
    · refine (subset_union_left).trans (hmaxl j _ hu ?_)
      exact mem_union_right _ (hmem j)
    · refine (subset_union_right).trans (hmaxl i _ hu ?_)
      exact mem_union_left _ (hmem i)
  let 𝓑 := univ.image blk
  have hne : ∀ B ∈ 𝓑, B.Nonempty := by
    intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact ⟨i, hmem i⟩
  have hpd : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B' := by
    intro B hB B' hB' hBB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    obtain ⟨j, -, rfl⟩ := mem_image.1 hB'
    rw [disjoint_iff_inter_eq_empty]
    by_contra h
    exact hBB (hdisj i j (nonempty_iff_ne_empty.2 h))
  refine ⟨𝓑, hne, hpd, fun i => ⟨blk i, mem_image_of_mem _ (mem_univ _), hmem i⟩, ?_⟩
  have hcover : (univ : Finset ι) = 𝓑.biUnion id := by
    ext i
    simp only [mem_univ, mem_biUnion, id, true_iff]
    exact ⟨blk i, mem_image_of_mem _ (mem_univ _), hmem i⟩
  have hsum : ∑ i, δ i = ∑ B ∈ 𝓑, ∑ i ∈ B, δ i := by
    rw [hcover, sum_biUnion]
    · rfl
    · intro B hB B' hB' h
      exact hpd B hB B' hB' h
  have htight : ∀ B ∈ 𝓑, ∑ i ∈ B, δ i + (interS A B).card = D := by
    intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact (hblk i).2
  rw [hsum, ← sum_add_distrib, sum_congr rfl htight, sum_const]
  rfl

end CoreLemma

end AdmissiblePrescribable
