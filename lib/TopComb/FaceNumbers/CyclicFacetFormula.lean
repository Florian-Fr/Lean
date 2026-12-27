module

public import TopComb.FaceNumbers.CyclicFaceNumbers

/-!
# The number of facets of a cyclic polytope in closed form

Let `n > d` and `k = ⌊d/2⌋`. The number of facets of the cyclic polytope of dimension `d` with `n`
vertices is `binom (n-k) k + binom (n-k-1) (k-1)` for even `d ≥ 2` and `2 binom (n-k-1) k` for
odd `d`.

* `TopComb.FaceNumbers.cyclicFaceNumber_self_even`,
  `TopComb.FaceNumbers.cyclicFaceNumber_self_odd`: **the closed formulas**.
* `TopComb.FaceNumbers.cyclicFaceNumber_self_le_two_mul_choose`: the number is at most
  `2 binom n k`.
* `TopComb.FaceNumbers.div_pow_le_cyclicFaceNumber_self`,
  `TopComb.FaceNumbers.cyclicFaceNumber_self_le_two_mul_pow`: **for `n ≥ 2 d` the number is between
  `(n / (2 k)) ^ k` and `2 n ^ k`**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 5.4.5.
-/

@[expose] public section

open Finset

namespace TopComb.FaceNumbers

variable {n d k : ℕ}

private theorem sum_range_choose_add' (m k : ℕ) :
    ∑ i ∈ range (k + 1), (m + i - 1).choose i = (m + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, ← add_assoc, Nat.add_sub_cancel, Nat.choose_succ_succ']

/-- **The number of facets of a cyclic polytope of odd dimension** `d = 2 k + 1` with `n > d`
vertices is `2 binom (n-k-1) k`. -/
theorem cyclicFaceNumber_self_odd (hn : 2 * k + 1 < n) :
    cyclicFaceNumber n (2 * k + 1) (2 * k + 1) = 2 * (n - k - 1).choose k := by
  have h := cyclicFaceNumber_self_eq_halfSum n (2 * k + 1)
  rw [halfSum_of_odd (odd_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega, ← mul_sum,
    ← Nat.cast_sum, sum_range_choose_add', show n - (2 * k + 1) + k = n - k - 1 by omega] at h
  exact_mod_cast h

/-- **The number of facets of a cyclic polytope of even dimension** `d = 2 k ≥ 2` with `n > d`
vertices is `binom (n-k) k + binom (n-k-1) (k-1)`. -/
theorem cyclicFaceNumber_self_even (hk : 1 ≤ k) (hn : 2 * k < n) :
    cyclicFaceNumber n (2 * k) (2 * k) = (n - k).choose k + (n - k - 1).choose (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := cyclicFaceNumber_self_eq_halfSum n (2 * (j + 1))
  have h1 := sum_range_choose_add' (n - 2 * (j + 1)) j
  have h2 := sum_range_choose_add' (n - 2 * (j + 1)) (j + 1)
  rw [sum_range_succ, h1] at h2
  rw [halfSum_of_even (even_two_mul _), show 2 * (j + 1) / 2 = j + 1 by omega, ← mul_sum,
    ← Nat.cast_sum, h1, show n - 2 * (j + 1) + j = n - (j + 1) - 1 by omega] at h
  rw [show n - 2 * (j + 1) + (j + 1) = n - (j + 1) by omega,
    show n - 2 * (j + 1) + j = n - (j + 1) - 1 by omega] at h2
  have h3 : (cyclicFaceNumber n (2 * (j + 1)) (2 * (j + 1)) : ℚ) =
      (n - (j + 1)).choose (j + 1) + (n - (j + 1) - 1).choose j := by
    rw [h, ← h2, show n - 2 * (j + 1) + (j + 1) - 1 = n - (j + 1) - 1 by omega]
    push_cast
    ring
  rw [Nat.add_sub_cancel]
  exact_mod_cast h3

/-- The number of facets of a cyclic polytope of dimension `d` with `n > d` vertices is at most
`2 binom n ⌊d/2⌋`. -/
theorem cyclicFaceNumber_self_le_two_mul_choose (hn : d < n) :
    cyclicFaceNumber n d d ≤ 2 * n.choose (d / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cyclicFaceNumber, cyclicHNumber]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [cyclicFaceNumber_self_even hk hn, show 2 * (j + 1) / 2 = j + 1 by omega,
      Nat.add_sub_cancel, two_mul]
    refine add_le_add (Nat.choose_le_choose _ (Nat.sub_le _ _)) ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    exact (Nat.choose_le_choose _ (by omega)).trans (Nat.le_add_right _ _)
  · rw [cyclicFaceNumber_self_odd hn, show (2 * k + 1) / 2 = k by omega]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

/-- `(n / k) ^ k ≤ binom n k` for `k ≤ n`. -/
theorem div_pow_le_choose (hk : k ≤ n) : ((n : ℝ) / k) ^ k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hkm : k ≤ m := by omega
    have h1 : ((m + 1 : ℕ) : ℝ) * m.choose k = (m + 1).choose (k + 1) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have h2 : (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) ^ k ≤ m.choose k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (ih hkm)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm
      push_cast
      nlinarith
    have h3 : ((m + 1).choose (k + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ) * m.choose k := by
      field_simp
      linarith
    rw [h3, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Lower bound**: for `d ≥ 2` and `n ≥ 2 d` a cyclic polytope of dimension `d` with `n` vertices
has at least `(n / (2 k)) ^ k` facets, `k = ⌊d/2⌋`. -/
theorem div_pow_le_cyclicFaceNumber_self (hd : 2 ≤ d) (hn : 2 * d ≤ n) :
    ((n : ℝ) / (2 * (d / 2 : ℕ))) ^ (d / 2) ≤ cyclicFaceNumber n d d := by
  have key : ∀ m k : ℕ, 1 ≤ k → k ≤ m → n ≤ 2 * m →
      ((n : ℝ) / (2 * k)) ^ k ≤ m.choose k := by
    intro m k hk hkm hnm
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (div_pow_le_choose hkm)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : (n : ℝ) ≤ 2 * m := by exact_mod_cast hnm
    rw [div_le_div_iff₀ (by positivity) hk']
    nlinarith
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [cyclicFaceNumber_self_even (by omega) (by omega), show 2 * k / 2 = k by omega]
    refine (key (n - k) k (by omega) (by omega) (by omega)).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  · rw [cyclicFaceNumber_self_odd (by omega), show (2 * k + 1) / 2 = k by omega]
    refine (key (n - k - 1) k (by omega) (by omega) (by omega)).trans ?_
    exact_mod_cast Nat.le_mul_of_pos_left _ two_pos

/-- **Upper bound**: a cyclic polytope of dimension `d` with `n > d` vertices has at most
`2 n ^ ⌊d/2⌋` facets. -/
theorem cyclicFaceNumber_self_le_two_mul_pow (hn : d < n) :
    cyclicFaceNumber n d d ≤ 2 * n ^ (d / 2) :=
  (cyclicFaceNumber_self_le_two_mul_choose hn).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

end TopComb.FaceNumbers
