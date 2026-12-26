module

public import TopComb.Greedoids.Basic

/-!
# Free intervals of feasible sets

Let `A ⊆ B` be sets. The interval `[A, B]` is *free* in a greedoid if every set between `A` and `B`
is feasible. A greedoid of rank `r` is `k`-connected if every feasible set `A` is the lower end of a
free interval `[A, B]` with `|B ∖ A| = min (k, r - |A|)`.

* `TopComb.HigherBasisComplexes.IsFree`: free intervals.
* `TopComb.HigherBasisComplexes.isFree_iff`: in an interval greedoid `[A, B]` is free if `B` and
  `A ∪ {x}` are feasible for all `x ∈ B ∖ A`.
* `TopComb.HigherBasisComplexes.fullCell F A S`: the bases `B` that contain `S` and for which
  `[A, B]` is free.
* `TopComb.HigherBasisComplexes.fullCell_nonempty`: a base of this kind exists if the greedoid is a
  `k`-connected interval greedoid, `A` has at least `r - k` elements, and `S` arises from `A` by
  adding elements `x` with `A ∪ {x}` feasible.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
-/

@[expose] public section

open Finset

namespace TopComb.HigherBasisComplexes

open Greedoids Greedoid

variable {E : Type*} [DecidableEq E] {F : Greedoid E} {A A' B S : Finset E} {k : ℕ}

/-- The interval `[A, B]` is **free**: `A ⊆ B`, and all sets between `A` and `B` are feasible. -/
def IsFree (F : Greedoid E) (A B : Finset E) : Prop :=
  A ⊆ B ∧ ∀ C, A ⊆ C → C ⊆ B → F.Feasible C

theorem IsFree.subset (h : IsFree F A B) : A ⊆ B := h.1

theorem IsFree.feasible_left (h : IsFree F A B) : F.Feasible A := h.2 A Subset.rfl h.1

theorem IsFree.feasible_right (h : IsFree F A B) : F.Feasible B := h.2 B h.1 Subset.rfl

theorem isFree_self (h : F.Feasible A) : IsFree F A A :=
  ⟨Subset.rfl, fun _ h1 h2 => h1.antisymm h2 ▸ h⟩

/-- A subinterval of a free interval with the same upper end is free. -/
theorem IsFree.of_subset (h : IsFree F A B) (h1 : A ⊆ A') (h2 : A' ⊆ B) : IsFree F A' B :=
  ⟨h2, fun C h3 h4 => h.2 C (h1.trans h3) h4⟩

/-- Every element of `B ∖ A` can be added to `A`. -/
theorem IsFree.insert_feasible (h : IsFree F A B) {x : E} (hx : x ∈ B) : F.Feasible (insert x A) :=
  h.2 _ (subset_insert _ _) (insert_subset hx h.1)

/-- The lower ends of the free intervals with a given upper end are closed under unions. -/
theorem IsFree.union (h : IsFree F A B) (h' : IsFree F A' B) : IsFree F (A ∪ A') B :=
  h.of_subset subset_union_left (union_subset h.1 h'.1)

/-- **Free intervals in interval greedoids.** -/
theorem isFree_iff (hF : F.IsInterval) (hA : F.Feasible A) (hB : F.Feasible B) (hAB : A ⊆ B) :
    IsFree F A B ↔ ∀ x ∈ B, x ∉ A → F.Feasible (insert x A) := by
  refine ⟨fun h x hx _ => h.insert_feasible hx, fun h => ⟨hAB, fun C hAC hCB => ?_⟩⟩
  have key : (F.contract A hA).Feasible (C \ A) := by
    refine (hF.contract hA).feasible_of_forall_singleton (contract_feasible_sdiff hA hB hAB)
      (sdiff_subset_sdiff hCB Subset.rfl) fun x hx => ?_
    rw [mem_sdiff] at hx
    refine contract_feasible_iff.2 ⟨disjoint_singleton_right.2 hx.2, ?_⟩
    rw [union_comm, ← insert_eq]
    exact h x (hCB hx.1) hx.2
  have h1 := key.2
  rwa [union_sdiff_of_subset hAC] at h1

variable (F) in
/-- **The full cells**: the set of the bases `B` that contain `S` and for which the interval
`[A, B]` is free. -/
def fullCell (A S : Finset E) : Set (Finset E) := {B | F.IsBase B ∧ S ⊆ B ∧ IsFree F A B}

theorem mem_fullCell : B ∈ fullCell F A S ↔ F.IsBase B ∧ S ⊆ B ∧ IsFree F A B := Iff.rfl

/-- If the greedoid is `k`-connected and `A` has at least `r - k` elements, there is a free interval
from `A` to a base, and its upper end can be chosen such that it contains a given feasible set `S`
that arises from `A` by adding elements `x` with `A ∪ {x}` feasible. -/
theorem fullCell_nonempty [Finite E] (hF : F.IsInterval) (hk : F.IsKConnected k)
    (hAk : F.rank ≤ A.card + k) (hA : F.Feasible A) (hS : F.Feasible S) (hAS : A ⊆ S)
    (hx : ∀ x ∈ S, x ∉ A → F.Feasible (insert x A)) : (fullCell F A S).Nonempty := by
  obtain ⟨B₀, hB₀, hAB₀, hc, hfree⟩ := hk hA
  have hle := card_le_rank hA
  have hbase : F.IsBase B₀ := by
    refine isBase_iff.2 ⟨hB₀, ?_⟩
    rw [card_sdiff_of_subset hAB₀] at hc
    have := card_le_card hAB₀
    omega
  obtain ⟨B, hB, hSB, hBS⟩ := exists_isBase_superset hS hbase
  refine ⟨B, hB, hSB, (isFree_iff hF hA hB.feasible (hAS.trans hSB)).2 fun x hxB hxA => ?_⟩
  rcases mem_union.1 (hBS hxB) with h | h
  · exact hx x h hxA
  · exact hfree _ (subset_insert _ _) (insert_subset h hAB₀)

end TopComb.HigherBasisComplexes
