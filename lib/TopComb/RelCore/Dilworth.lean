module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Dilworth truncation for a supermodular function

Let `c : Finset ι → ℕ` be supermodular on intersecting pairs and bounded by `D` on nonempty sets.
A weight `δ : ι → ℕ` is *feasible* if `∑_{i ∈ I} δ i + c I ≤ D` for all nonempty `I`.

`exists_dilworth`: there are a feasible `δ` and a partition `𝓑` of `ι` (into nonempty blocks)
with `∑ δ + ∑_{B ∈ 𝓑} c B = #𝓑 * D`.

The proof is the classical greedy argument: a feasible `δ` of maximal total weight puts every index
into a tight set, tight sets that meet have a tight union, and the maximal tight sets partition `ι`.

The case `c I = #⋂_{j ∈ I} A_j` is `CoreLemma.exists_dilworth`. For the relative
Core Lemma, `c I = dim ⋂_{j ∈ I} V_j + #⋂_{j ∈ I} G_j`.
-/

noncomputable section

open Finset

namespace TopComb

namespace RelCore

variable {ι : Type*}

/-- Feasible weights: `∑_{i ∈ I} δ i + c I ≤ D` for all nonempty `I`. -/
def Feasible (c : Finset ι → ℕ) (D : ℕ) (δ : ι → ℕ) : Prop :=
  ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, δ i + c I ≤ D

/-- A tight set: `∑_{i ∈ I} δ i + c I = D`. -/
def Tight (c : Finset ι → ℕ) (D : ℕ) (δ : ι → ℕ) (I : Finset ι) : Prop :=
  I.Nonempty ∧ ∑ i ∈ I, δ i + c I = D

/-- Supermodularity on intersecting pairs. -/
def Supermod [DecidableEq ι] (c : Finset ι → ℕ) : Prop :=
  ∀ I J : Finset ι, (I ∩ J).Nonempty → c I + c J ≤ c (I ∪ J) + c (I ∩ J)

/-- Tight sets that meet have a tight union. -/
theorem Tight.union [DecidableEq ι] {c : Finset ι → ℕ} (hc : Supermod c) {D : ℕ} {δ : ι → ℕ}
    (hδ : Feasible c D δ) {I J : Finset ι} (hI : Tight c D δ I) (hJ : Tight c D δ J)
    (h : (I ∩ J).Nonempty) : Tight c D δ (I ∪ J) := by
  refine ⟨hI.1.mono subset_union_left, ?_⟩
  have hs := sum_union_inter (s₁ := I) (s₂ := J) (f := δ)
  have hU := hδ (I ∪ J) (hI.1.mono subset_union_left)
  have hV := hδ (I ∩ J) h
  have hm := hc I J h
  have h1 := hI.2
  have h2 := hJ.2
  omega

/-- A nonempty finite family of tight sets all containing `i` has a tight union. -/
theorem tight_sup [DecidableEq ι] {c : Finset ι → ℕ} (hc : Supermod c) {D : ℕ} {δ : ι → ℕ}
    (hδ : Feasible c D δ) (i : ι) (S : Finset (Finset ι)) (hS : S.Nonempty)
    (hT : ∀ I ∈ S, Tight c D δ I ∧ i ∈ I) : Tight c D δ (S.sup id) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert I S hIS ih =>
    rw [sup_insert]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using (hT I (mem_insert_self _ _)).1
    · have hS' := ih hne fun J hJ => hT J (mem_insert_of_mem hJ)
      have hI := hT I (mem_insert_self _ _)
      obtain ⟨J, hJ⟩ := hne
      refine Tight.union hc hδ hI.1 hS' ⟨i, mem_inter.2 ⟨hI.2, ?_⟩⟩
      exact (le_sup (f := id) hJ) (hT J (mem_insert_of_mem hJ)).2

theorem feasible_le {c : Finset ι → ℕ} {D : ℕ} {δ : ι → ℕ} (hδ : Feasible c D δ) (i : ι) :
    δ i ≤ D := by
  have := hδ {i} (singleton_nonempty i)
  simp only [sum_singleton] at this
  omega

/-- A feasible weight of maximal total weight. -/
theorem exists_max_feasible [Fintype ι] (c : Finset ι → ℕ) {D : ℕ}
    (hcD : ∀ I : Finset ι, I.Nonempty → c I ≤ D) :
    ∃ δ, Feasible c D δ ∧ ∀ δ', Feasible c D δ' → ∑ i, δ' i ≤ ∑ i, δ i := by
  classical
  let S := (Fintype.piFinset fun _ : ι => range (D + 1)).filter (Feasible c D)
  have h0 : (fun _ : ι => 0) ∈ S := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => by simp, fun I hI => ?_⟩
    simpa using hcD I hI
  obtain ⟨δ, hδS, hmax⟩ := S.exists_max_image (fun δ => ∑ i, δ i) ⟨_, h0⟩
  refine ⟨δ, (mem_filter.1 hδS).2, fun δ' hδ' => hmax δ' (mem_filter.2 ⟨?_, hδ'⟩)⟩
  exact Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (feasible_le hδ' i))

/-- For a maximal feasible weight, every index lies in a tight set. -/
theorem exists_tight_of_max [Fintype ι] [DecidableEq ι] {c : Finset ι → ℕ} {D : ℕ}
    {δ : ι → ℕ} (hδ : Feasible c D δ)
    (hmax : ∀ δ', Feasible c D δ' → ∑ i, δ' i ≤ ∑ i, δ i) (i : ι) :
    ∃ I, Tight c D δ I ∧ i ∈ I := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  let δ' : ι → ℕ := fun j => δ j + if j = i then 1 else 0
  have hsum : ∀ I : Finset ι, ∑ j ∈ I, δ' j = ∑ j ∈ I, δ j + if i ∈ I then 1 else 0 := by
    intro I
    simp only [δ', sum_add_distrib, sum_ite_eq']
  have hfeas : Feasible c D δ' := by
    intro I hI
    rw [hsum]
    by_cases hi : i ∈ I
    · have h1 := hδ I hI
      have h2 : ∑ j ∈ I, δ j + c I ≠ D := fun h => hne I ⟨hI, h⟩ hi
      simp only [hi, ↓reduceIte]
      omega
    · simpa [hi] using hδ I hI
  have := hmax δ' hfeas
  rw [hsum] at this
  simp only [mem_univ, ↓reduceIte] at this
  omega

/-- **Dilworth truncation.** There are a feasible `δ` and a partition `𝓑` of `ι` into nonempty
blocks with `∑ δ + ∑_{B ∈ 𝓑} c B = #𝓑 * D`. -/
theorem exists_dilworth [Fintype ι] [DecidableEq ι] (c : Finset ι → ℕ) (hc : Supermod c)
    {D : ℕ} (hcD : ∀ I : Finset ι, I.Nonempty → c I ≤ D) :
    ∃ δ : ι → ℕ, Feasible c D δ ∧ ∃ 𝓑 : Finset (Finset ι), (∀ B ∈ 𝓑, B.Nonempty) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧ (∀ i, ∃ B ∈ 𝓑, i ∈ B) ∧
      ∑ i, δ i + ∑ B ∈ 𝓑, c B = 𝓑.card * D := by
  classical
  obtain ⟨δ, hδ, hmax⟩ := exists_max_feasible c hcD
  refine ⟨δ, hδ, ?_⟩
  let T : ι → Finset (Finset ι) := fun i => univ.filter fun I => Tight c D δ I ∧ i ∈ I
  have hTne : ∀ i, (T i).Nonempty := fun i => by
    obtain ⟨I, hI⟩ := exists_tight_of_max hδ hmax i
    exact ⟨I, mem_filter.2 ⟨mem_univ _, hI⟩⟩
  let blk : ι → Finset ι := fun i => (T i).sup id
  have hblk : ∀ i, Tight c D δ (blk i) := fun i =>
    tight_sup hc hδ i _ (hTne i) fun I hI => (mem_filter.1 hI).2
  have hmem : ∀ i, i ∈ blk i := fun i => by
    obtain ⟨I, hI⟩ := hTne i
    exact (le_sup (f := id) hI) (mem_filter.1 hI).2.2
  have hmaxl : ∀ i I, Tight c D δ I → i ∈ I → I ⊆ blk i := fun i I hI hi =>
    le_sup (f := id) (mem_filter.2 ⟨mem_univ _, hI, hi⟩)
  have hdisj : ∀ i j, (blk i ∩ blk j).Nonempty → blk i = blk j := by
    intro i j h
    have hu := Tight.union hc hδ (hblk i) (hblk j) h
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
  have htight : ∀ B ∈ 𝓑, ∑ i ∈ B, δ i + c B = D := by
    intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact (hblk i).2
  rw [hsum, ← sum_add_distrib, sum_congr rfl htight, sum_const]
  rfl

end RelCore

end TopComb
