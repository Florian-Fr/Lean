module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid

/-!
# Weights of the sets of largest coordinates

For a vector `x` with nonnegative coordinates and a finite set `S` of indices, the weight
`dominanceWeight x S` is nonnegative and depends continuously on `x`. It is positive if and only if
the coordinates in `S` are positive and larger than all coordinates outside `S`
(`dominanceWeight_pos_iff`).

* `subset_or_subset_of_dominanceWeight_pos`: the sets of positive weight form a chain. In particular
  there is at most one of each cardinality.
* `dominanceWeight_support_pos`: the support of a nonnegative vector has positive weight.

Up to a normalization these are the barycentric coordinates of a point in the barycentric
subdivision of a simplex.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.OverlapHelly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {S T : Finset ι}

/-- The weight of a set `S` of indices with respect to a vector `x`: the product of the positive
parts of the coordinates in `S` and of the positive parts of the differences of the coordinates in
`S` and outside `S`. -/
def dominanceWeight (x : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, max 0 (x i)) * ∏ i ∈ S, ∏ j ∈ Sᶜ, max 0 (x i - x j)

theorem dominanceWeight_nonneg (x : ι → ℝ) (S : Finset ι) : 0 ≤ dominanceWeight x S :=
  mul_nonneg (prod_nonneg fun _ _ => le_max_left _ _)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => le_max_left _ _)

theorem dominanceWeight_pos_iff :
    0 < dominanceWeight x S ↔ (∀ i ∈ S, 0 < x i) ∧ ∀ i ∈ S, ∀ j ∉ S, x j < x i := by
  rw [(dominanceWeight_nonneg x S).lt_iff_ne', dominanceWeight, mul_ne_zero_iff, prod_ne_zero_iff,
    prod_ne_zero_iff]
  refine and_congr (forall₂_congr fun i _ => ?_) (forall₂_congr fun i _ => ?_)
  · rw [ne_comm, ← (le_max_left (0 : ℝ) (x i)).lt_iff_ne, lt_max_iff]
    simp
  · rw [prod_ne_zero_iff]
    refine forall_congr' fun j => imp_congr mem_compl ?_
    rw [ne_comm, ← (le_max_left (0 : ℝ) (x i - x j)).lt_iff_ne, lt_max_iff]
    simp

theorem continuous_dominanceWeight (S : Finset ι) :
    Continuous fun x : ι → ℝ => dominanceWeight x S := by
  unfold dominanceWeight
  fun_prop

/-- The sets of positive weight form a chain. -/
theorem subset_or_subset_of_dominanceWeight_pos (hS : 0 < dominanceWeight x S)
    (hT : 0 < dominanceWeight x T) : S ⊆ T ∨ T ⊆ S := by
  by_contra! h
  obtain ⟨i, hi, hi'⟩ := not_subset.1 h.1
  obtain ⟨j, hj, hj'⟩ := not_subset.1 h.2
  exact lt_asymm ((dominanceWeight_pos_iff.1 hS).2 i hi j hj')
    ((dominanceWeight_pos_iff.1 hT).2 j hj i hi')

/-- The set of the positive coordinates of a nonnegative vector has positive weight. -/
theorem dominanceWeight_support_pos (hx : ∀ i, 0 ≤ x i) (hS : ∀ i, i ∈ S ↔ 0 < x i) :
    0 < dominanceWeight x S := by
  refine dominanceWeight_pos_iff.2 ⟨fun i hi => (hS i).1 hi, fun i hi j hj => ?_⟩
  have h : x j = 0 := ((hx j).eq_of_not_lt fun h => hj ((hS j).2 h)).symm
  exact h ▸ (hS i).1 hi

end TopComb.OverlapHelly
