module

public import TopComb.RelCore.Dilworth

@[expose] public section

/-!
# Dilworth truncation for intersections of sets (Core Lemma, combinatorial step)

Let `A : ι → Finset U` with `#(A j) ≤ D`. For nonempty `I ⊆ ι` write `A_I = ⋂_{j ∈ I} A j` and
`g I = D - #A_I`. A weight `δ : ι → ℕ` is *feasible* if `∑_{i ∈ I} δ i ≤ g I` for all nonempty
`I`.

`exists_dilworth`: there are a feasible `δ` and a partition `𝓑` of `ι` (into nonempty blocks) with
`∑ δ + ∑_{B ∈ 𝓑} #A_B = #𝓑 * D`, i.e. `∑ δ = ∑_{B ∈ 𝓑} g B`.

This is the Dilworth truncation `RelCore.exists_dilworth` for the function `c I = #A_I`, which is
supermodular: `#A_{I ∪ J} + #A_{I ∩ J} ≥ #A_I + #A_J`. It replaces Lemma 2.8 of
Brakensiek–Gopi–Makam (arXiv:2206.05256) in the proof of the upper bound of their Theorem 1.16.
-/

noncomputable section

open Finset

namespace TopComb

namespace CoreLemma

variable {ι U : Type*} [Fintype U] [DecidableEq U]

/-- `A_I = ⋂_{j ∈ I} A j` (the whole of `U` for `I = ∅`). -/
def interS (A : ι → Finset U) (I : Finset ι) : Finset U := I.inf A

/-- Feasible weights: `∑_{i ∈ I} δ i + #A_I ≤ D` for all nonempty `I`. -/
def Feasible (A : ι → Finset U) (D : ℕ) (δ : ι → ℕ) : Prop :=
  ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, δ i + (interS A I).card ≤ D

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

/-- **Dilworth truncation.** There are a feasible `δ` and a partition `𝓑` of `ι` into nonempty
blocks with `∑ δ + ∑_{B ∈ 𝓑} #A_B = #𝓑 * D`. -/
theorem exists_dilworth [Fintype ι] [DecidableEq ι] (A : ι → Finset U) {D : ℕ} (hA : ∀ j, (A j).card ≤ D) :
    ∃ δ : ι → ℕ, Feasible A D δ ∧ ∃ 𝓑 : Finset (Finset ι), (∀ B ∈ 𝓑, B.Nonempty) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧ (∀ i, ∃ B ∈ 𝓑, i ∈ B) ∧
      ∑ i, δ i + ∑ B ∈ 𝓑, (interS A B).card = 𝓑.card * D :=
  RelCore.exists_dilworth (fun I => (interS A I).card) (fun I J _ => card_interS_supermod A I J)
    fun _ hI => card_interS_le A hA hI

end CoreLemma

end TopComb
