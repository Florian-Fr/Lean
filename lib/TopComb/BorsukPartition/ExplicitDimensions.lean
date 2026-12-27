module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.NormNum.Prime
public import TopComb.BorsukPartition.BinomialQuotient
public import TopComb.BorsukPartition.Construction

@[expose] public section

/-!
# Dimensions in which more than `d + 1` parts are needed

K. Borsuk asked whether every bounded set in `ℝ^d` can be divided into `d + 1` parts of smaller
diameter. By Remark 1 of J. Kahn and G. Kalai, *A counterexample to Borsuk's conjecture*
(arXiv:math/9307229), the answer is negative for `d = 1325` and for every `d > 2014`.

* `TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller`: for `1325 ≤ d ≤ 1560` and for
  every `d > 2014` there is a finite set in `ℝ^d` that is not covered by `d + 1` sets of smaller
  diameter.
* `TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber`: `f(d) > d + 1` for these `d`.
* `TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325` and
  `TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt`: the two cases of Remark 1.

The set for the parameter `k` is used for `k = 13` if `1325 ≤ d ≤ 1560`, for `k = 16` if
`2015 ≤ d ≤ 7501`, and for the largest prime `k` with `(4k).choose 2 ≤ d + 1` if `d ≥ 2277`. In the
last case `d + 1 < (8k).choose 2` by Bertrand's postulate.
-/

open Finset Metric Nat

namespace TopComb.BorsukPartition

/-- The criterion for one parameter: if `k` is a prime power, `(4k).choose 2 ≤ d + 1` and
`n * (4k - 1).choose (k - 1) < (4k - 1).choose (2k - 1)`, then some finite set in `ℝ^d` is not
covered by `n` sets of smaller diameter. -/
theorem exists_finset_not_isCoveredBySmaller_of_lt {k d n : ℕ} (hk : IsPrimePow k)
    (hd : (4 * k).choose 2 ≤ d + 1)
    (hn : n * (4 * k - 1).choose (k - 1) < (4 * k - 1).choose (2 * k - 1)) :
    ∃ K : Finset (EuclideanSpace ℝ (Fin d)), 0 < diam (K : Set (EuclideanSpace ℝ (Fin d))) ∧
      ¬ IsCoveredBySmaller (K : Set (EuclideanSpace ℝ (Fin d))) n := by
  obtain ⟨K, hpos, hK⟩ := exists_finset_choose_le_mul hk hd
  exact ⟨K, hpos, fun h => (hK n h).not_gt hn⟩

private theorem mul_choose_lt_thirteen : 1561 * (51).choose 12 < (51).choose 25 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num),
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

private theorem mul_choose_lt_sixteen : 7502 * (63).choose 15 < (63).choose 31 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num),
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

/-- For `d ≥ 2277` there is a prime `k ≥ 17` with `(4k).choose 2 ≤ d + 1 < (8k).choose 2`. -/
theorem exists_prime_choose_two_le {d : ℕ} (hd : 2277 ≤ d) :
    ∃ k, k.Prime ∧ 17 ≤ k ∧ (4 * k).choose 2 ≤ d + 1 ∧ d + 1 < (8 * k).choose 2 := by
  let P : ℕ → Prop := fun k => k.Prime ∧ (4 * k).choose 2 ≤ d + 1
  have h17 : P 17 := ⟨by norm_num, le_trans (b := 2278) (by decide +kernel) (by omega)⟩
  have hbound : ∀ k, P k → k ≤ d + 1 := by
    intro k hk
    have h2 := hk.2
    rw [Nat.choose_two_right, Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul two_pos] at h2
    have h1 := hk.1.pos
    have h3 : 4 * k * 3 ≤ 4 * k * (4 * k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  classical
  have hk := Nat.findGreatest_spec (P := P) (hbound 17 h17) h17
  have hle := Nat.le_findGreatest (P := P) (hbound 17 h17) h17
  have hmax : ∀ q, P q → q ≤ Nat.findGreatest P (d + 1) := fun q hq =>
    Nat.le_findGreatest (hbound q hq) hq
  generalize Nat.findGreatest P (d + 1) = k at hk hle hmax
  refine ⟨k, hk.1, hle, hk.2, ?_⟩
  obtain ⟨q, hq, hkq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  by_contra! h
  exact hkq.not_ge (hmax q ⟨hq, (Nat.choose_le_choose 2 (by omega)).trans h⟩)

/-- **More than `d + 1` parts** (Remark 1 of arXiv:math/9307229). For `1325 ≤ d ≤ 1560` and for
every `d > 2014` there is a finite set of positive diameter in `ℝ^d` that is not covered by `d + 1`
sets of smaller diameter. -/
theorem exists_finset_not_isCoveredBySmaller {d : ℕ} (hd : 1325 ≤ d ∧ d ≤ 1560 ∨ 2014 < d) :
    ∃ K : Finset (EuclideanSpace ℝ (Fin d)), 0 < diam (K : Set (EuclideanSpace ℝ (Fin d))) ∧
      ¬ IsCoveredBySmaller (K : Set (EuclideanSpace ℝ (Fin d))) (d + 1) := by
  rcases hd with ⟨h1, h2⟩ | h1
  · refine exists_finset_not_isCoveredBySmaller_of_lt (k := 13)
      (Nat.Prime.isPrimePow (by norm_num)) ?_ ?_
    · exact le_trans (b := 1326) (by decide +kernel) (by omega)
    · exact (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ 1561)).trans_lt mul_choose_lt_thirteen
  rcases Nat.lt_or_ge d 2277 with h2 | h2
  · refine exists_finset_not_isCoveredBySmaller_of_lt (k := 16)
      ((isPrimePow_nat_iff 16).2 ⟨2, 4, Nat.prime_two, by norm_num, by norm_num⟩) ?_ ?_
    · exact le_trans (b := 2016) (by decide +kernel) (by omega)
    · exact (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ 7502)).trans_lt mul_choose_lt_sixteen
  · obtain ⟨k, hk, hk17, hle, hlt⟩ := exists_prime_choose_two_le h2
    refine exists_finset_not_isCoveredBySmaller_of_lt hk.isPrimePow hle ?_
    have hpos : (0 : ℝ) < (4 * k - 1).choose (k - 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h := (Nat.cast_lt (α := ℝ)).2 hlt |>.trans_le (choose_two_le_binomialQuotient hk17)
    rw [binomialQuotient, lt_div_iff₀ hpos] at h
    exact_mod_cast h

/-- **Remark 1 of arXiv:math/9307229 in terms of `f(d)`**, the smallest number `n` such that every
set of diameter one in `ℝ^d` can be partitioned into `n` sets of smaller diameter: `f(d) > d + 1`
for `1325 ≤ d ≤ 1560` and for every `d > 2014`. -/
theorem add_one_lt_euclideanBorsukNumber {d : ℕ} (hd : 1325 ≤ d ∧ d ≤ 1560 ∨ 2014 < d) :
    d + 1 < euclideanBorsukNumber d := by
  obtain ⟨K, hpos, hK⟩ := exists_finset_not_isCoveredBySmaller hd
  exact lt_euclideanBorsukNumber hpos hK

/-- Remark 1 of arXiv:math/9307229, first case: `f(1325) > 1326`. -/
theorem lt_euclideanBorsukNumber_1325 : 1326 < euclideanBorsukNumber 1325 :=
  add_one_lt_euclideanBorsukNumber (.inl (by norm_num))

/-- Remark 1 of arXiv:math/9307229, second case: `f(d) > d + 1` for every `d > 2014`. -/
theorem add_one_lt_euclideanBorsukNumber_of_lt {d : ℕ} (hd : 2014 < d) :
    d + 1 < euclideanBorsukNumber d :=
  add_one_lt_euclideanBorsukNumber (.inr hd)

end TopComb.BorsukPartition
