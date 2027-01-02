module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import TopComb.GeometryOfNumbers.SubsetWeights

/-!
# Sums of the weights of finite sets

The sums of the weights `gapWeight S` over sets `S` of natural numbers, for a nonincreasing sequence
`a` of nonnegative numbers.

* `orderedSum a k n`: the sum of `gapWeight S * ∏ s ∈ S, a s` over the `k`-element subsets `S` of
  `{0, …, n - 1}`; `harmonicSum a k n`: the sum of `∏ s ∈ S, a s / (s + 1)` over the same sets;
* `layerSum_div_factorial_le`, `orderedSum_div_factorial_le`: **the comparison in each degree**,
  `orderedSum a k n / k! ≤ harmonicSum a k n`, also for the sets with a given largest element;
* `sum_powerset_gapWeight_le`: **the sum over all sets** is at most `∏ i < n, (1 + a i / (i + 1))`;
* `sum_powerset_gapWeight_eq_one`: for `b ≥ 1` the numbers `gapWeight S / |S|!` of the sets
  `S ⊆ {0, …, b - 1}` that contain `b - 1` have the sum `1`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Proposition 5.1 and Corollary 5.2.
-/

@[expose] public section

open Finset

namespace TopComb.GeometryOfNumbers

variable {a : ℕ → ℝ}

/-- The sum of `gapWeight S * ∏ s ∈ S, a s` over the `k`-element subsets of `{0, …, n - 1}`. -/
noncomputable def orderedSum (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ S ∈ powersetCard k (range n), gapWeight S * ∏ s ∈ S, a s

/-- The sum of `∏ s ∈ S, a s / (s + 1)` over the `k`-element subsets of `{0, …, n - 1}`. -/
noncomputable def harmonicSum (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ S ∈ powersetCard k (range n), ∏ s ∈ S, a s / (s + 1)

theorem orderedSum_eq (a : ℕ → ℝ) (k n : ℕ) :
    orderedSum a k n = ∑ j ∈ range (n + 1), layerSum a k j := by
  simpa [orderedSum] using sum_powersetCard_gapWeight a k n fun _ => 1

/-- The sets with the largest element `m`. -/
theorem layerSum_eq_sum (a : ℕ → ℝ) (k m : ℕ) : layerSum a k (m + 1) =
    ∑ S ∈ powersetCard k (range (m + 1)) with m ∈ S, gapWeight S * ∏ s ∈ S, a s := by
  have h := sum_powersetCard_gapWeight a k (m + 1) fun j => if j = m + 1 then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [sum_ite_eq' (range (m + 1 + 1)) (m + 1) fun j => layerSum a k j] at h
  simp only [mem_range, lt_add_iff_pos_right, zero_lt_one, ite_true] at h
  rw [← h, sum_filter]
  refine sum_congr rfl fun S hS => ?_
  have h1 : ∀ s ∈ S, s ≤ m := fun s hs =>
    Nat.lt_succ_iff.1 (mem_range.1 ((mem_powersetCard.1 hS).1 hs))
  have h2 : S.sup (· + 1) = m + 1 ↔ m ∈ S := by
    refine ⟨fun h => ?_, fun h => le_antisymm
      (Finset.sup_le fun s hs => Nat.succ_le_succ (h1 s hs)) (le_sup (f := (· + 1)) h)⟩
    have hne : S.Nonempty := by
      by_contra h3
      rw [not_nonempty_iff_eq_empty.1 h3] at h
      simp at h
    obtain ⟨s, hs, h3⟩ := exists_mem_eq_sup S hne (· + 1)
    have h4 : s = m := by omega
    exact h4 ▸ hs
  simp only [h2]

/-- The subsets of `{0, …, n}` with `k + 1` elements that contain `n`. -/
theorem harmonicSum_succ (a : ℕ → ℝ) (k n : ℕ) : harmonicSum a (k + 1) (n + 1) =
    harmonicSum a (k + 1) n + a n / (n + 1) * harmonicSum a k n := by
  have h1 : n ∉ range n := by simp
  have h2 : ∀ S ∈ powersetCard k (range n), n ∉ S := fun S hS h =>
    h1 ((mem_powersetCard.1 hS).1 h)
  rw [harmonicSum, range_add_one, powersetCard_succ_insert h1, sum_union, sum_image]
  · rw [harmonicSum, harmonicSum, mul_sum]
    congr 1
    exact sum_congr rfl fun S hS => by rw [prod_insert (h2 S hS)]
  · intro S hS T hT h
    have := congrArg (fun U => erase U n) h
    simpa [erase_insert (h2 S hS), erase_insert (h2 T hT)] using this
  · refine disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.1 hS'
    exact h1 ((mem_powersetCard.1 hS).1 (mem_insert_self n T))

/-- **The comparison in each degree.** For a nonincreasing nonnegative sequence `a` the sum of the
products over the `k`-element sets with the weights `gapWeight S / k!` is at most the sum with the
weights `∏ s ∈ S, 1 / (s + 1)`. -/
theorem orderedSum_div_factorial_le (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (k n : ℕ) :
    orderedSum a k n / k.factorial ≤ harmonicSum a k n := by
  induction k generalizing n with
  | zero => simp [orderedSum, harmonicSum]
  | succ k ih =>
    induction n with
    | zero =>
      have h : powersetCard (k + 1) (∅ : Finset ℕ) = ∅ := powersetCard_eq_empty.2 (by simp)
      simp [orderedSum, harmonicSum, h]
    | succ n ihn =>
      rw [harmonicSum_succ, orderedSum_eq, sum_range_succ, ← orderedSum_eq, add_div]
      refine add_le_add ihn ?_
      have h1 := mul_layerSum_le ha ha0 k n
      rw [← orderedSum_eq] at h1
      have h2 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      have h3 := mul_le_mul_of_nonneg_left (ih n)
        (div_nonneg (ha0 n) (by positivity : (0 : ℝ) ≤ n + 1))
      refine le_trans ?_ h3
      rw [Nat.factorial_succ]; push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = (n + 1) * layerSum a (k + 1) (n + 1) * k.factorial := by ring
        _ ≤ (k + 1) * a n * orderedSum a k n * k.factorial := by gcongr
        _ = _ := by ring

/-- The comparison in each degree for the sets with the largest element `m`. -/
theorem layerSum_div_factorial_le (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (k m : ℕ) :
    layerSum a (k + 1) (m + 1) / (k + 1).factorial ≤ a m / (m + 1) * harmonicSum a k m := by
  have h1 := mul_layerSum_le ha ha0 k m
  rw [← orderedSum_eq] at h1
  have h2 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h3 := mul_le_mul_of_nonneg_left (orderedSum_div_factorial_le ha ha0 k m)
    (div_nonneg (ha0 m) (by positivity : (0 : ℝ) ≤ m + 1))
  refine le_trans ?_ h3
  rw [Nat.factorial_succ]; push_cast
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = (m + 1) * layerSum a (k + 1) (m + 1) * k.factorial := by ring
    _ ≤ (k + 1) * a m * orderedSum a k m * k.factorial := by gcongr
    _ = _ := by ring

private theorem sum_powerset_eq (f : Finset ℕ → ℝ) (n : ℕ) :
    ∑ S ∈ (range n).powerset, f S = ∑ k ∈ range (n + 1), ∑ S ∈ powersetCard k (range n), f S := by
  rw [sum_powerset, card_range]

/-- **The sum over all sets** for a nonincreasing nonnegative sequence `a`. -/
theorem sum_powerset_gapWeight_le (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∑ S ∈ (range n).powerset, gapWeight S / S.card.factorial * ∏ s ∈ S, a s ≤
      ∏ i ∈ range n, (1 + a i / (i + 1)) := by
  rw [prod_one_add, sum_powerset_eq, sum_powerset_eq]
  refine sum_le_sum fun k _ => le_trans (le_of_eq ?_) (orderedSum_div_factorial_le ha ha0 k n)
  rw [orderedSum, sum_div]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_powersetCard.1 hS).2]
  ring

/-- **The sets that contain the last element.** For `b ≥ 1` the numbers `gapWeight S / |S|!` of the
sets `S ⊆ {0, …, b - 1}` with `b - 1 ∈ S` have the sum `1`. -/
theorem sum_powerset_gapWeight_eq_one (b : ℕ) :
    ∑ S ∈ (range (b + 1)).powerset with b ∈ S, gapWeight S / S.card.factorial = 1 := by
  let P (m : ℕ) : ℝ := ∑ S ∈ (range m).powerset, gapWeight S / S.card.factorial
  have hP (m N : ℕ) (hN : m ≤ N) :
      P m = ∑ k ∈ range (N + 1), orderedSum (fun _ => 1) k m / k.factorial := by
    have h1 : P m = ∑ k ∈ range (m + 1), orderedSum (fun _ => 1) k m / k.factorial := by
      simp only [P]
      rw [sum_powerset_eq]
      refine sum_congr rfl fun k _ => ?_
      rw [orderedSum, sum_div]
      refine sum_congr rfl fun S hS => ?_
      rw [(mem_powersetCard.1 hS).2]
      simp
    rw [h1]
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    have h2 : powersetCard k (range m) = ∅ := powersetCard_eq_empty.2 (by simpa using hk)
    simp [orderedSum, h2]
  have hlayer (k m : ℕ) : layerSum (fun _ => 1) (k + 1) (m + 1) / (k + 1).factorial =
      (orderedSum (fun _ => 1) k m / k.factorial) / (m + 1) := by
    have h1 := mul_layerSum_one k m
    rw [← orderedSum_eq] at h1
    have h2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [Nat.factorial_succ]; push_cast
    field_simp
    linarith
  have hsum (m : ℕ) : ∑ k ∈ range (m + 2), layerSum (fun _ => 1) k (m + 1) / k.factorial =
      P m / (m + 1) := by
    rw [sum_range_succ', layerSum_zero_left]
    simp only [hlayer]
    rw [hP m m le_rfl, sum_div]
    simp
  have hstep (m : ℕ) : P (m + 1) = P m + P m / (m + 1) := by
    rw [← hsum m, hP (m + 1) (m + 1) le_rfl, hP m (m + 1) (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [orderedSum_eq, sum_range_succ, ← orderedSum_eq, add_div]
  have hval (m : ℕ) : P m = m + 1 := by
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [hstep, ih, div_self this]; push_cast; ring
  have h1 : ∑ S ∈ (range (b + 1)).powerset with b ∈ S, gapWeight S / S.card.factorial =
      ∑ k ∈ range (b + 2), layerSum (fun _ => 1) k (b + 1) / k.factorial := by
    rw [sum_filter, sum_powerset_eq]
    refine sum_congr rfl fun k _ => ?_
    rw [layerSum_eq_sum, sum_div, sum_filter]
    refine sum_congr rfl fun S hS => ?_
    rw [(mem_powersetCard.1 hS).2]
    simp
  rw [h1, hsum, hval, div_self (by positivity)]

end TopComb.GeometryOfNumbers
