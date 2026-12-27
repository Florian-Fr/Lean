module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Choose.Bounds
public import TopComb.FaceNumbers.DehnSommervilleForms
public import TopComb.FaceNumbers.UpperBound

/-!
# The numbers of faces of cyclic polytopes and the case of equality in the upper bound theorem

`TopComb.FaceNumbers.cyclicFaceNumber n d k` is the number of faces with `k` vertices of a cyclic
polytope of dimension `d` with `n` vertices.

* `TopComb.FaceNumbers.cyclicFaceNumber_eq_halfSum`: **the formula in terms of the first half of
  the h-vector**; `TopComb.FaceNumbers.cyclicFaceNumber_self_eq_halfSum`: the number of facets is
  the sum of `2 * binom (n - d - 1 + i) i` over `i ≤ d / 2`, with one half of the term for
  `i = d / 2`.
* `TopComb.FaceNumbers.hNumber_eq_of_augFaceCount_eq_cyclicFaceNumber`: if equality holds in the
  upper bound theorem for one `k` with `⌊d/2⌋ ≤ k ≤ d`, then `h_i` is as large as possible for all
  `i ≤ d / 2`.
* `TopComb.FaceNumbers.forall_hNumber_eq_choose_iff`: the numbers `h_k` are as large as possible for
  all `k ≤ l` if and only if all sets of at most `l` vertices are counted.
* `TopComb.FaceNumbers.cyclicFaceNumber_self_le`, `TopComb.FaceNumbers.augFaceCount_self_le`:
  **Seidel's bound** for the number of facets.
* `TopComb.FaceNumbers.isTheta_cyclicFaceNumber_self`: for fixed `d` the number of facets grows like
  `n ^ ⌊d/2⌋`.

## References

* P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179-184.
* R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Comput. Geom. 5 (1995), 115-116.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.4.
-/

public section

open Finset PreAbstractSimplicialComplex Filter

namespace TopComb.FaceNumbers

variable {n d k : ℕ}

theorem cyclicHNumber_sub {i : ℕ} (hi : i ≤ d) :
    cyclicHNumber n d (d - i) = cyclicHNumber n d i := by
  rw [cyclicHNumber, cyclicHNumber, Nat.sub_sub_self hi, min_comm]

theorem cyclicHNumber_of_two_mul_le {i : ℕ} (hi : 2 * i ≤ d) :
    cyclicHNumber n d i = (n - d + i - 1).choose i := by
  rw [cyclicHNumber, min_eq_left (by omega)]

/-- **The numbers of faces of the cyclic polytopes**: the number of faces with `k ≤ d` vertices is
the sum over `i ≤ d / 2`, with one half of the term for `i = d / 2`, of
`(binom (d - i) (d - k) + binom i (d - k)) * binom (n - d - 1 + i) i`. -/
theorem cyclicFaceNumber_eq_halfSum (n : ℕ) (hk : k ≤ d) :
    (cyclicFaceNumber n d k : ℚ) = halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) * (n - d + i - 1).choose i := by
  have h : (cyclicFaceNumber n d k : ℚ) =
      ∑ i ∈ range (d + 1), ((d - i).choose (d - k) : ℚ) * cyclicHNumber n d i := by
    rw [cyclicFaceNumber]
    push_cast
    rw [← sum_subset (range_mono (Nat.succ_le_succ hk))]
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [Nat.choose_symm_of_eq_add (by omega : d - i = k - i + (d - k))]
    · intro i hi hi'
      rw [mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega : d - i < d - k)]
      simp
  rw [h, sum_range_eq_halfSum]
  refine halfSum_congr fun i hi => ?_
  rw [Nat.sub_sub_self (by omega), cyclicHNumber_sub (by omega), cyclicHNumber_of_two_mul_le hi]
  ring

/-- **The number of facets of the cyclic polytopes.** -/
theorem cyclicFaceNumber_self_eq_halfSum (n d : ℕ) :
    (cyclicFaceNumber n d d : ℚ) = halfSum d fun i => 2 * ((n - d + i - 1).choose i : ℚ) := by
  rw [cyclicFaceNumber_eq_halfSum n le_rfl]
  refine halfSum_congr fun i _ => ?_
  norm_num

/-- A sum with one half of the last term for even `d` is strictly monotone in each term. -/
theorem eq_of_halfSum_eq {T U : ℕ → ℚ} (hle : ∀ i, 2 * i ≤ d → T i ≤ U i)
    (h : halfSum d T = halfSum d U) {i : ℕ} (hi : 2 * i ≤ d) : T i = U i := by
  have h1 : ∀ j ∈ range (d / 2 + 1), (if 2 * j = d then T j / 2 else T j) ≤
      if 2 * j = d then U j / 2 else U j := by
    intro j hj
    have := hle j (by have := mem_range.1 hj; omega)
    split_ifs <;> linarith
  have h2 := (sum_eq_sum_iff_of_le h1).1 h i (mem_range.2 (by omega))
  split_ifs at h2 <;> linarith

theorem halfSum_le_sum {T : ℕ → ℚ} (h : ∀ i, 0 ≤ T i) :
    halfSum d T ≤ ∑ i ∈ range (d / 2 + 1), T i := by
  refine sum_le_sum fun i _ => ?_
  have := h i
  split_ifs <;> linarith

section Complexes

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- **The case of equality in the upper bound theorem**, for the h-vector: let the h-vector be
symmetric with `h_i ≤ binom (n - d - 1 + i) i` for `i ≤ d / 2`. If `K` has for one `k` with
`⌊d/2⌋ ≤ k ≤ d` as many faces with `k` vertices as the cyclic polytope, then
`h_i = binom (n - d - 1 + i) i` for all `i ≤ d / 2`. -/
theorem hNumber_eq_of_augFaceCount_eq_cyclicFaceNumber
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (hle : ∀ i, 2 * i ≤ d → K.hNumber d i ≤ (n - d + i - 1).choose i) (hdk : d / 2 ≤ k)
    (hk : k ≤ d) (h : K.augFaceCount k = cyclicFaceNumber n d k) {i : ℕ} (hi : 2 * i ≤ d) :
    K.hNumber d i = (n - d + i - 1).choose i := by
  have h1 := congrArg (Nat.cast (R := ℚ)) h
  rw [augFaceCount_eq_halfSum hsymm hk, cyclicFaceNumber_eq_halfSum n hk] at h1
  have hpos : ∀ i, 2 * i ≤ d → (0 : ℚ) < (d - i).choose (d - k) + i.choose (d - k) := by
    intro i hi
    have h2 : 0 < (d - i).choose (d - k) := Nat.choose_pos (by omega)
    positivity
  have h2 := eq_of_halfSum_eq (fun i hi => mul_le_mul_of_nonneg_left
    (by exact_mod_cast hle i hi) (hpos i hi).le) h1 hi
  exact_mod_cast mul_left_cancel₀ (hpos i hi).ne' h2

/-- For `d < n` and `l ≤ d` the equation `h_k = binom (n - d - 1 + k) k` holds for all `k ≤ l` if
and only if `K` has `binom n k` faces with `k` vertices for all `k ≤ l`. -/
theorem forall_hNumber_eq_choose_iff (hd : d < n) {l : ℕ} (hl : l ≤ d) :
    (∀ k ≤ l, K.hNumber d k = (n - d + k - 1).choose k) ↔
      ∀ k ≤ l, K.augFaceCount k = n.choose k := by
  refine ⟨fun h k hk => ?_, fun h k hk =>
    hNumber_eq_of_augFaceCount_eq hd (hk.trans hl) fun j hj => h j (hj.trans hk)⟩
  have h1 : (K.augFaceCount k : ℤ) = n.choose k := by
    rw [augFaceCount_eq_sum_hNumber (hk.trans hl), ← sum_choose_mul_choose (hk.trans hl) hd]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [h i ((Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hk)]
  exact_mod_cast h1

/-- **Seidel's bound**: if the h-vector is symmetric and nonnegative, then the number of facets is
at most twice the number of the faces with at most `d / 2` vertices, the empty face included. -/
theorem augFaceCount_self_le (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (h0 : ∀ i, 0 ≤ K.hNumber d i) :
    K.augFaceCount d ≤ 2 * ∑ i ∈ range (d / 2 + 1), K.augFaceCount i := by
  have h1 : (K.augFaceCount d : ℚ) = halfSum d fun i => 2 * (K.hNumber d i : ℚ) := by
    rw [augFaceCount_eq_halfSum hsymm le_rfl]
    refine halfSum_congr fun i _ => ?_
    norm_num
  have h2 : ∀ i ≤ d, K.hNumber d i ≤ K.augFaceCount i := by
    intro i hi
    rw [augFaceCount_eq_sum_hNumber hi]
    have h3 := single_le_sum (f := fun k => ((d - k).choose (i - k) : ℤ) * K.hNumber d k)
      (fun k _ => mul_nonneg (Int.natCast_nonneg _) (h0 k)) (mem_range.2 (Nat.lt_succ_self i))
    simpa using h3
  have h3 : (K.augFaceCount d : ℚ) ≤ 2 * ∑ i ∈ range (d / 2 + 1), (K.augFaceCount i : ℚ) := by
    rw [h1, mul_sum]
    refine (halfSum_le_sum fun i => by have := h0 i; positivity).trans (sum_le_sum fun i hi => ?_)
    have h4 : (K.hNumber d i : ℚ) ≤ K.augFaceCount i := by
      exact_mod_cast h2 i (by have := mem_range.1 hi; omega)
    linarith
  exact_mod_cast h3

end Complexes

/-- **Seidel's bound** for the cyclic polytopes: they have at most `2 * ∑_{i ≤ d / 2} binom n i`
facets. -/
theorem cyclicFaceNumber_self_le (hd : 1 ≤ d) (n : ℕ) :
    cyclicFaceNumber n d d ≤ 2 * ∑ i ∈ range (d / 2 + 1), n.choose i := by
  have h : (cyclicFaceNumber n d d : ℚ) ≤ 2 * ∑ i ∈ range (d / 2 + 1), (n.choose i : ℚ) := by
    rw [cyclicFaceNumber_self_eq_halfSum, mul_sum]
    refine (halfSum_le_sum fun i => by positivity).trans (sum_le_sum fun i hi => ?_)
    have h1 : (n - d + i - 1).choose i ≤ n.choose i := by
      have := mem_range.1 hi
      rcases le_or_gt d n with h | h
      · exact Nat.choose_le_choose i (by omega)
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
    have h2 : ((n - d + i - 1).choose i : ℚ) ≤ n.choose i := by exact_mod_cast h1
    linarith
  exact_mod_cast h

/-- The number of facets of the cyclic polytopes is at most `2 (⌊d/2⌋ + 1) n ^ ⌊d/2⌋`. -/
theorem cyclicFaceNumber_self_le_pow (hd : 1 ≤ d) (hn : 1 ≤ n) :
    cyclicFaceNumber n d d ≤ 2 * (d / 2 + 1) * n ^ (d / 2) := by
  refine (cyclicFaceNumber_self_le hd n).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left 2 ?_
  have h := sum_le_card_nsmul (range (d / 2 + 1)) (fun i => n.choose i) (n ^ (d / 2)) fun i hi =>
    (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  rwa [card_range, smul_eq_mul] at h

/-- A lower bound for the number of facets of the cyclic polytopes. -/
theorem pow_le_factorial_mul_cyclicFaceNumber_self (hd : d < n) :
    (n - d) ^ (d / 2) ≤ (d / 2).factorial * cyclicFaceNumber n d d := by
  have h1 : (n - d + d / 2 - 1).choose (d / 2) ≤ cyclicFaceNumber n d d := by
    rw [← cyclicHNumber_of_two_mul_le (by omega : 2 * (d / 2) ≤ d), cyclicFaceNumber]
    have h2 := single_le_sum (f := fun k => (d - k).choose (d - k) * cyclicHNumber n d k)
      (fun k _ => Nat.zero_le _) (mem_range.2 (by omega : d / 2 < d + 1))
    simpa using h2
  refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have h2 := Nat.pow_sub_le_descFactorial (n - d + d / 2 - 1) (d / 2)
  rwa [show n - d + d / 2 - 1 + 1 - d / 2 = n - d by omega] at h2

/-- **The growth of the number of facets of the cyclic polytopes**: for fixed `d ≥ 1` it grows like
`n ^ ⌊d/2⌋`. -/
theorem isTheta_cyclicFaceNumber_self (hd : 1 ≤ d) :
    (fun n : ℕ => (cyclicFaceNumber n d d : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (d / 2) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound (2 * ((d / 2 : ℕ) + 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast cyclicFaceNumber_self_le_pow hd hn
  · refine Asymptotics.IsBigO.of_bound (2 ^ (d / 2) * (d / 2).factorial) ?_
    filter_upwards [eventually_ge_atTop (2 * d)] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 := pow_le_factorial_mul_cyclicFaceNumber_self (by omega : d < n)
    have h2 : n ^ (d / 2) ≤ 2 ^ (d / 2) * (n - d) ^ (d / 2) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have h3 := h2.trans (Nat.mul_le_mul_left _ h1)
    rw [← mul_assoc] at h3
    exact_mod_cast h3

end TopComb.FaceNumbers
