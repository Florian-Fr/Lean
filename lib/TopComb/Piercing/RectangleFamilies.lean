module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

/-!
# Finite families of axis-parallel rectangles

An axis-parallel *rectangle* is a product `I ×ˢ J` of two nonempty order-connected subsets of the
real line (`TopComb.Piercing.Rectangles.IsRectangle`). The intervals `I` and `J` may be open,
closed, half-open, degenerate or unbounded.

A finite family is a function `F : ι → Set X` on a finite type, so that members may be repeated.

* `TopComb.Piercing.Rectangles.DepthLE F D`: no point lies in more than `D` members.
* `TopComb.Piercing.Rectangles.MatchingLE F k`: there are no `k + 1` pairwise disjoint members.
* `TopComb.Piercing.Rectangles.depth F`, `TopComb.Piercing.Rectangles.matchingNumber F`: the least
  numbers with these properties.
* `TopComb.Piercing.Rectangles.DepthBound A`: every finite family of rectangles of depth at most `D`
  without `k + 1` pairwise disjoint members has at most `A * D * k` members.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

/-- An axis-parallel *rectangle* in the plane: the product of two nonempty intervals of any
kind. -/
def IsRectangle (R : Set (ℝ × ℝ)) : Prop :=
  ∃ I J : Set ℝ, I.Nonempty ∧ I.OrdConnected ∧ J.Nonempty ∧ J.OrdConnected ∧ R = I ×ˢ J

theorem IsRectangle.nonempty {R : Set (ℝ × ℝ)} (h : IsRectangle R) : R.Nonempty := by
  obtain ⟨I, J, hI, -, hJ, -, rfl⟩ := h
  exact hI.prod hJ

section

variable {ι κ X : Type*}

open scoped Classical in
/-- The family `F` has *depth* at most `D`: every point lies in at most `D` members. -/
def DepthLE [Fintype ι] (F : ι → Set X) (D : ℕ) : Prop :=
  ∀ p, #{i | p ∈ F i} ≤ D

/-- The family `F` has *matching number* at most `k`: no `k + 1` members are pairwise disjoint. -/
def MatchingLE (F : ι → Set X) (k : ℕ) : Prop :=
  ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint F → #s ≤ k

open scoped Classical in
/-- The *depth* of a finite family: the largest number of members with a common point. -/
def depth [Fintype ι] (F : ι → Set X) : ℕ :=
  ({s | ∃ p, ∀ i ∈ s, p ∈ F i} : Finset (Finset ι)).sup card

open scoped Classical in
/-- The *matching number* `ν` of a finite family: the largest number of pairwise disjoint
members. -/
def matchingNumber [Fintype ι] (F : ι → Set X) : ℕ :=
  ({s | (s : Set ι).PairwiseDisjoint F} : Finset (Finset ι)).sup card

theorem depthLE_iff [Fintype ι] {F : ι → Set X} {D : ℕ} : DepthLE F D ↔ depth F ≤ D := by
  classical
  simp only [DepthLE, depth, Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  refine ⟨fun h s ⟨p, hp⟩ => (card_le_card fun i hi => ?_).trans (h p), fun h p => ?_⟩
  · simpa using hp i hi
  · exact h _ ⟨p, fun i hi => by simpa using hi⟩

theorem matchingLE_iff [Fintype ι] {F : ι → Set X} {k : ℕ} :
    MatchingLE F k ↔ matchingNumber F ≤ k := by
  classical
  simp [MatchingLE, matchingNumber, Finset.sup_le_iff]

theorem depthLE_depth [Fintype ι] (F : ι → Set X) : DepthLE F (depth F) :=
  depthLE_iff.2 le_rfl

theorem matchingLE_matchingNumber [Fintype ι] (F : ι → Set X) : MatchingLE F (matchingNumber F) :=
  matchingLE_iff.2 le_rfl

/-- The depth does not increase if members are replaced by subsets and members are left out. -/
theorem DepthLE.of_subset [Fintype ι] [Fintype κ] {F : ι → Set X} {G : κ → Set X} {D : ℕ}
    (h : DepthLE F D) (f : κ → ι) (hf : f.Injective) (hG : ∀ k, G k ⊆ F (f k)) : DepthLE G D := by
  classical
  intro p
  rw [← card_image_of_injective _ hf]
  refine (card_le_card fun i hi => ?_).trans (h p)
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
  exact mem_filter.2 ⟨mem_univ _, hG k (mem_filter.1 hk).2⟩

/-- The matching number does not increase if members are enlarged and members are left out. -/
theorem MatchingLE.of_subset {F : ι → Set X} {G : κ → Set X} {k : ℕ}
    (h : MatchingLE F k) (f : κ → ι) (hf : f.Injective) (hG : ∀ k, F (f k) ⊆ G k) :
    MatchingLE G k := by
  classical
  intro s hs
  rw [← card_image_of_injective _ hf]
  refine h _ fun i hi j hj hij => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hi)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hj)
  exact (hs ha hb fun h => hij (h ▸ rfl)).mono (hG a) (hG b)

end

/-- The statement that `A` is a constant for the *depth bound*: every finite family of axis-parallel
rectangles in which no point lies in more than `D` members and no `k + 1` members are pairwise
disjoint has at most `A * D * k` members. -/
def DepthBound (A : ℕ) : Prop :=
  ∀ (n : ℕ) (F : Fin n → Set (ℝ × ℝ)) (D k : ℕ), (∀ i, IsRectangle (F i)) → DepthLE F D →
    MatchingLE F k → n ≤ A * D * k

/-- The depth bound for families indexed by an arbitrary finite type. -/
theorem DepthBound.card_le {A : ℕ} (hA : DepthBound A) {ι : Type*} [Fintype ι]
    {F : ι → Set (ℝ × ℝ)} {D k : ℕ} (hF : ∀ i, IsRectangle (F i)) (hD : DepthLE F D)
    (hk : MatchingLE F k) : Fintype.card ι ≤ A * D * k :=
  let e := (Fintype.equivFin ι).symm
  hA _ (F ∘ e) D k (fun i => hF (e i)) (hD.of_subset e e.injective fun _ => subset_rfl)
    (hk.of_subset e e.injective fun _ => subset_rfl)

/-- The depth bound in terms of the depth and the matching number: `|F| ≤ A · D · ν(F)`. -/
theorem DepthBound.card_le_depth_mul_matchingNumber {A : ℕ} (hA : DepthBound A) {ι : Type*}
    [Fintype ι] {F : ι → Set (ℝ × ℝ)} (hF : ∀ i, IsRectangle (F i)) :
    Fintype.card ι ≤ A * depth F * matchingNumber F :=
  hA.card_le hF (depthLE_depth F) (matchingLE_matchingNumber F)

end TopComb.Piercing.Rectangles
