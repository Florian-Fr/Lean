module

public import TopComb.PeckPosets.ErdosMoser

/-!
# Peck posets, representations of `sl₂`, and the Erdős–Moser conjecture: overview

This is the entry module of the folder `TopComb.PeckPosets`. A finite poset with a rank function is
a *Peck poset* if it is rank-symmetric, rank-unimodal and strongly Sperner
(`TopComb.PeckPosets.IsPeck`).

## The main theorems

* `TopComb.PeckPosets.card_le_finrank_ker_pow`: a set without chains of `k + 1` elements has at most
  `dim ker X ^ k` elements, for every strictly raising matrix `X` over a field.
* `TopComb.PeckPosets.HasLefschetzProperty.isPeck`: **Stanley's criterion**. A poset with a raising
  matrix whose powers are bijections of opposite ranks is a Peck poset. The bound with the middle
  ranks is `TopComb.PeckPosets.HasLefschetzProperty.card_le_sum_middle`.
* `TopComb.PeckPosets.IsSlTwoPair.isPeck`: **Proctor's theorem**. A poset with a representation of
  `sl₂` in characteristic zero is a Peck poset. Products are treated in
  `TopComb.PeckPosets.IsSlTwoPair.prod`.
* `TopComb.PeckPosets.DistinctParts.isPeck`: the poset `M(n)` of the subsets of `{1, …, n}` with the
  comparison of decreasing sequences is a Peck poset.
* `TopComb.PeckPosets.subsetSumCount_le_symmetric`, `TopComb.PeckPosets.subsetSumCount_le`,
  `TopComb.PeckPosets.subsetSumCount_le_of_pos`: the **Erdős–Moser conjecture** on the number of
  subsets with equal sums, for `2 l + 1` numbers, for all finite sets of numbers, and for positive
  numbers.

## An example

Among five real numbers at most eight subsets have the same sum (`card_filter_sum_eq_le_eight`).
The set `{-2, -1, 0, 1, 2}` has eight subsets with the sum zero.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, 1980.
* R. A. Proctor, *Representations of `sl(2, ℂ)` on posets and the Sperner property*, 1982.
-/

public section

open Finset

namespace TopComb.PeckPosets

theorem subsetSumCount_five : subsetSumCount (Icc (-2 : ℤ) 2) 0 = 8 := by decide

/-- Among five elements of a linearly ordered abelian group, for instance five real numbers, at most
eight subsets have the same sum. -/
theorem card_filter_sum_eq_le_eight {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {S : Finset R} (hS : S.card = 5) (α : R) :
    (S.powerset.filter fun T => ∑ x ∈ T, x = α).card ≤ 8 :=
  (subsetSumCount_le_symmetric (l := 2) hS α).trans_eq subsetSumCount_five

end TopComb.PeckPosets
