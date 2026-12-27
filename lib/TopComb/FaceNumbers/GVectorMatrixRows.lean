module

public import TopComb.FaceNumbers.GVectorMatrix

/-!
# The rows of the matrix between g-vectors and f-vectors

Let `m_(j,k) = binom (d + 1 - j) (d + 1 - k) - binom j (d + 1 - k)` be the entries of the matrix
`M_d` that takes g-vectors to f-vectors (`TopComb.FaceNumbers.gfEntry d j k`). The column `k`
belongs to the face number `f_(k-1)`. For `2 * j ≤ d` the following holds.

* `TopComb.FaceNumbers.gfEntry_le_succ`: the row `j` increases up to the column `d / 2 + 1`.
* `TopComb.FaceNumbers.gfEntry_succ_le`: it decreases from the column `3 * (d - 1) / 4 + 1` on.
* `TopComb.FaceNumbers.gfEntry_succ_le_of_le`: if it decreases in one step, `j - 1 ≤ k`, then it
  decreases in the next step. So **the rows are unimodal with a maximum in a column between
  `d / 2 + 1` and `3 * (d - 1) / 4 + 1`**.
* `TopComb.FaceNumbers.gfEntry_pred_lt_of_lt`: if the row `j` increases strictly from the column
  `k + 1` to the next one, then the row `j - 1` increases strictly from the column `k` to the next
  one. So the maxima of consecutive rows differ by at most one column.
* `TopComb.FaceNumbers.gfEntry_half_lt`: the last row increases strictly up to the column
  `3 * (d - 1) / 4 + 1`.

The steps of the rows are differences of the numbers `chooseFall n s = binom n s - binom n (s + 1)`.
The rule `chooseFall n (s + 1) * (s + 2) * (2 s + 1 - n) = chooseFall n s * (n - s) * (2 s + 3 - n)`
shows that they change the sign at most once.

## References

* A. Björner, *Partial unimodality for f-vectors of simplicial polytopes and spheres*, in:
  Jerusalem Combinatorics '93, Contemp. Math. 178 (1994), 45–54.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 271–272 and Exercise 8.30.
-/

@[expose] public section

open Finset

namespace TopComb.FaceNumbers

variable {d j k n m s : ℕ}

/-! ### Differences of consecutive binomial coefficients -/

/-- The difference `binom n s - binom n (s + 1)`. -/
def chooseFall (n s : ℕ) : ℤ := n.choose s - n.choose (s + 1)

theorem choose_succ_mul (n s : ℕ) :
    (n.choose (s + 1) : ℤ) * (s + 1) = n.choose s * (n - s) := by
  rcases le_or_gt s n with h | h
  · have h1 := Nat.choose_succ_right_eq n s
    have h2 := congrArg (Nat.cast (R := ℤ)) h1
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem chooseFall_mul (n s : ℕ) :
    chooseFall n s * (s + 1) = n.choose s * (2 * s + 1 - n) := by
  rw [chooseFall, sub_mul, choose_succ_mul]
  ring

theorem chooseFall_nonneg (h : n ≤ 2 * s + 1) : 0 ≤ chooseFall n s := by
  have h1 := chooseFall_mul n s
  have h2 : (0 : ℤ) ≤ n.choose s * (2 * s + 1 - n) :=
    mul_nonneg (Int.natCast_nonneg _) (by omega)
  by_contra h3
  have := mul_neg_of_neg_of_pos (not_le.1 h3) (by omega : (0 : ℤ) < s + 1)
  omega

theorem chooseFall_pos (h : n < 2 * s + 1) (hs : s ≤ n) : 0 < chooseFall n s := by
  refine (chooseFall_nonneg h.le).lt_of_ne fun h3 => ?_
  have h1 := chooseFall_mul n s
  have h2 : (0 : ℤ) < n.choose s * (2 * s + 1 - n) :=
    mul_pos (by exact_mod_cast Nat.choose_pos hs) (by omega)
  rw [← h3, zero_mul] at h1
  omega

theorem chooseFall_nonpos (h : 2 * s + 1 ≤ n) : chooseFall n s ≤ 0 := by
  have h1 := chooseFall_mul n s
  have h2 : (n.choose s * (2 * s + 1 - n) : ℤ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
  by_contra h3
  have := mul_pos (not_le.1 h3) (by omega : (0 : ℤ) < s + 1)
  omega

theorem chooseFall_neg (h : 2 * s + 1 < n) : chooseFall n s < 0 := by
  refine (chooseFall_nonpos h.le).lt_of_ne fun h3 => ?_
  have h1 := chooseFall_mul n s
  have h2 : (n.choose s * (2 * s + 1 - n) : ℤ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.choose_pos (by omega)) (by omega)
  rw [h3, zero_mul] at h1
  omega

/-- The rule of Pascal for the differences. -/
theorem chooseFall_succ_succ (n s : ℕ) :
    chooseFall (n + 1) (s + 1) = chooseFall n s + chooseFall n (s + 1) := by
  rw [chooseFall, chooseFall, chooseFall, Nat.choose_succ_succ', Nat.choose_succ_succ']
  push_cast
  ring

theorem chooseFall_succ_mul (n s : ℕ) :
    chooseFall n (s + 1) * (s + 2) * (2 * s + 1 - n) =
      chooseFall n s * (n - s) * (2 * s + 3 - n) := by
  have h1 := chooseFall_mul n s
  have h2 := chooseFall_mul n (s + 1)
  have h3 := choose_succ_mul n s
  push_cast at h2
  have h4 : (s + 1 : ℤ) ≠ 0 := by omega
  refine mul_right_cancel₀ h4 ?_
  linear_combination ((2 * s + 1 - n) * (s + 1) : ℤ) * h2 - ((n - s) * (2 * s + 3 - n) : ℤ) * h1 +
    ((2 * s + 1 - n) * (2 * s + 3 - n) : ℤ) * h3

/-- `n ↦ chooseFall n s` decreases weakly as long as `n + 1 ≥ 2 s`. -/
theorem chooseFall_anti (hmn : m ≤ n) (hs : 1 ≤ s) (h : 2 * s ≤ m + 1) :
    chooseFall n s ≤ chooseFall m s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [chooseFall_succ_succ]
    have := chooseFall_nonpos (by omega : 2 * t + 1 ≤ n)
    omega

/-- `n ↦ chooseFall n s` increases weakly up to `n = 2 s`. -/
theorem chooseFall_mono (hmn : m ≤ n) (hs : 1 ≤ s) (h : n ≤ 2 * s) :
    chooseFall m s ≤ chooseFall n s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [chooseFall_succ_succ]
    have := chooseFall_nonneg (by omega : n ≤ 2 * t + 1)
    have := ih (by omega)
    omega

theorem chooseFall_le_of_le (hmn : m ≤ n) (hs : 1 ≤ s) (h : 2 * s ≤ m + 1 ∨ 2 * s + 1 ≤ n) :
    chooseFall n s ≤ chooseFall m s := by
  by_cases h1 : 2 * s ≤ m + 1
  · exact chooseFall_anti hmn hs h1
  · exact (chooseFall_nonpos (h.resolve_left h1)).trans (chooseFall_nonneg (by omega))

private theorem mul_step {X Y X' Y' a b u v t : ℤ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b)
    (hv : 0 < v) (hvu : v ≤ u) (hX : 0 ≤ X) (h1 : Y' * t * a = Y * u * (a + 2))
    (h2 : X' * t * b = X * v * (b + 2)) (hXY : X ≤ Y) :
    X' ≤ Y' ∧ (X < Y → X' < Y') := by
  have hb : 0 < b := ha.trans_le hab
  have hu : 0 < u := hv.trans_le hvu
  have e1 : (Y' - X') * (t * a * b) = Y * u * ((a + 2) * b) - X * v * ((b + 2) * a) := by
    linear_combination b * h1 - a * h2
  have e2 : 0 < t * a * b := by positivity
  have e3 : (b + 2) * a ≤ (a + 2) * b := by nlinarith
  have e4 : X * v * ((b + 2) * a) ≤ X * v * ((a + 2) * b) :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  have e5 : X * v ≤ X * u := mul_le_mul_of_nonneg_left hvu hX
  have e6 : 0 < (a + 2) * b := by positivity
  have e7 : X * v * ((a + 2) * b) ≤ X * u * ((a + 2) * b) := mul_le_mul_of_nonneg_right e5 e6.le
  constructor
  · have e8 : X * u * ((a + 2) * b) ≤ Y * u * ((a + 2) * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY hu.le) e6.le
    by_contra h
    have := mul_neg_of_neg_of_pos (by omega : Y' - X' < 0) e2
    omega
  · intro hlt
    have e8 : X * u * ((a + 2) * b) < Y * u * ((a + 2) * b) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hu) e6
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (by omega : Y' - X' ≤ 0) e2.le
    omega

/-- The sign of `chooseFall n s - chooseFall m s` persists: beyond the middle of `n` it stays
nonnegative with growing `s`. -/
theorem chooseFall_succ_le_succ (hmn : m ≤ n) (hs : n < 2 * s + 1)
    (h : chooseFall m s ≤ chooseFall n s) : chooseFall m (s + 1) ≤ chooseFall n (s + 1) := by
  rcases le_or_gt m s with hms | hms
  · have h1 : chooseFall m (s + 1) = 0 := by
      rw [chooseFall, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        sub_self]
    rw [h1]
    exact chooseFall_nonneg (by omega)
  · have h1 := chooseFall_succ_mul n s
    have h2 := chooseFall_succ_mul m s
    exact (mul_step (t := s + 2) (a := 2 * s + 1 - n) (b := 2 * s + 1 - m) (u := n - s)
      (v := m - s) (by omega) (by omega) (by omega) (by omega) (by omega)
      (chooseFall_nonneg (by omega)) (by linear_combination h1) (by linear_combination h2) h).1

/-- Beyond the middle of `n` the sign of `chooseFall n s - chooseFall m s` stays positive with
growing `s`, as long as `s ≤ n`. -/
theorem chooseFall_succ_lt_succ (hmn : m ≤ n) (hs : n < 2 * s + 1) (hsn : s < n)
    (h : chooseFall m s < chooseFall n s) : chooseFall m (s + 1) < chooseFall n (s + 1) := by
  rcases le_or_gt m s with hms | hms
  · have h1 : chooseFall m (s + 1) = 0 := by
      rw [chooseFall, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        sub_self]
    rw [h1]
    exact chooseFall_pos (by omega) (by omega)
  · have h1 := chooseFall_succ_mul n s
    have h2 := chooseFall_succ_mul m s
    exact (mul_step (t := s + 2) (a := 2 * s + 1 - n) (b := 2 * s + 1 - m) (u := n - s)
      (v := m - s) (by omega) (by omega) (by omega) (by omega) (by omega)
      (chooseFall_nonneg (by omega)) (by linear_combination h1) (by linear_combination h2)
      h.le).2 h

/-! ### The steps of the rows -/

/-- The step from the column `k` to the column `k + 1` in the row `j`. -/
theorem gfEntry_succ_sub (hk : k < d) :
    gfEntry d j (k + 1) - gfEntry d j k =
      chooseFall (d + 1 - j) (d - k) - chooseFall j (d - k) := by
  rw [gfEntry, gfEntry, chooseFall, chooseFall, show d + 1 - (k + 1) = d - k by omega,
    show d + 1 - k = d - k + 1 by omega]
  ring

/-- **The rows increase up to the column `d / 2 + 1`.** -/
theorem gfEntry_le_succ (hd : 1 ≤ d) (hj : 2 * j ≤ d) (hk : 2 * k ≤ d) :
    gfEntry d j k ≤ gfEntry d j (k + 1) := by
  have h := gfEntry_succ_sub (j := j) (by omega : k < d)
  suffices chooseFall j (d - k) ≤ chooseFall (d + 1 - j) (d - k) by omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 : chooseFall 0 (d - k) = 0 := by
      rw [chooseFall, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        sub_self]
    rw [h1]
    exact chooseFall_nonneg (by omega)
  · exact chooseFall_mono (by omega) (by omega) (by omega)

/-- The row `0` increases strictly up to the column `(d + 1) / 2`. -/
theorem gfEntry_zero_lt_succ (hk : 2 * k < d) : gfEntry d 0 k < gfEntry d 0 (k + 1) := by
  have h := gfEntry_succ_sub (j := 0) (by omega : k < d)
  have h1 : chooseFall 0 (d - k) = 0 := by
    rw [chooseFall, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      sub_self]
  have h2 := chooseFall_pos (n := d + 1) (s := d - k) (by omega) (by omega)
  rw [Nat.sub_zero] at h
  omega

/-- **The rows decrease from the column `3 * (d - 1) / 4 + 1` on.** -/
theorem gfEntry_succ_le (hj : 2 * j ≤ d) (hk : 3 * (d - 1) / 4 < k) (hkd : k < d) :
    gfEntry d j (k + 1) ≤ gfEntry d j k := by
  have h := gfEntry_succ_sub (j := j) hkd
  have := chooseFall_le_of_le (m := j) (n := d + 1 - j) (s := d - k) (by omega) (by omega)
    (by omega)
  omega

/-- The row `0` decreases strictly from the column `d / 2 + 1` on. -/
theorem gfEntry_zero_succ_lt (hk : d < 2 * k) (hkd : k < d) :
    gfEntry d 0 (k + 1) < gfEntry d 0 k := by
  have h := gfEntry_succ_sub (j := 0) hkd
  have h1 : chooseFall 0 (d - k) = 0 := by
    rw [chooseFall, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      sub_self]
  have h2 := chooseFall_neg (n := d + 1) (s := d - k) (by omega)
  rw [Nat.sub_zero] at h
  omega

/-- If the row `j` increases strictly from the column `k` to the column `k + 1`, then `d - k` lies
beyond the middle of `d + 1 - j`. -/
theorem lt_of_gfEntry_lt_succ (hj : 2 * j ≤ d) (hkd : k < d)
    (h : gfEntry d j k < gfEntry d j (k + 1)) : d + 1 - j < 2 * (d - k) + 1 := by
  by_contra h1
  have h2 := gfEntry_succ_sub (j := j) hkd
  have := chooseFall_le_of_le (m := j) (n := d + 1 - j) (s := d - k) (by omega) (by omega)
    (by omega)
  omega

/-- **The steps of a row change the sign only once**: if the row `j` increases strictly from the
column `k + 1` to the next one, `j ≤ k + 1`, then it increases strictly from the column `k` to the
next one. -/
theorem gfEntry_lt_succ_of_lt (hj : 2 * j ≤ d) (hjk : j ≤ k + 1) (hkd : k + 1 < d)
    (h : gfEntry d j (k + 1) < gfEntry d j (k + 2)) : gfEntry d j k < gfEntry d j (k + 1) := by
  have h1 := lt_of_gfEntry_lt_succ hj hkd h
  have h2 : gfEntry d j (k + 2) - gfEntry d j (k + 1) = _ := gfEntry_succ_sub hkd
  have h3 := gfEntry_succ_sub (j := j) (by omega : k < d)
  have h4 := chooseFall_succ_lt_succ (m := j) (n := d + 1 - j) (s := d - (k + 1)) (by omega) h1
    (by omega) (by omega)
  rw [show d - (k + 1) + 1 = d - k by omega] at h4
  omega

/-- If the row `j` increases strictly from the column `n` to the next one, then it increases
strictly in all preceding steps from the columns `k` with `j ≤ k + 1`. -/
theorem gfEntry_lt_succ_of_le (hj : 2 * j ≤ d) (hjk : j ≤ k + 1) (hkn : k ≤ n) (hnd : n < d)
    (h : gfEntry d j n < gfEntry d j (n + 1)) : gfEntry d j k < gfEntry d j (k + 1) := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n hkn ih =>
    exact ih (by omega) (gfEntry_lt_succ_of_lt hj (by omega) hnd h)

/-- If the row `j` decreases weakly from the column `k` to the next one, `j ≤ k + 1`, then it
decreases weakly in the next step. -/
theorem gfEntry_succ_le_of_le (hj : 2 * j ≤ d) (hjk : j ≤ k + 1) (hkd : k + 1 < d)
    (h : gfEntry d j (k + 1) ≤ gfEntry d j k) : gfEntry d j (k + 2) ≤ gfEntry d j (k + 1) := by
  by_contra h1
  exact absurd (gfEntry_lt_succ_of_lt hj hjk hkd (not_le.1 h1)) (not_lt.2 h)

/-- **The maxima of consecutive rows**: if the row `j + 1` increases strictly from the column
`k + 1` to the next one, then the row `j` increases strictly from the column `k` to the next
one. -/
theorem gfEntry_pred_lt_of_lt (hj : 2 * (j + 1) ≤ d) (hkd : k + 1 < d)
    (h : gfEntry d (j + 1) (k + 1) < gfEntry d (j + 1) (k + 2)) :
    gfEntry d j k < gfEntry d j (k + 1) := by
  have h1 := lt_of_gfEntry_lt_succ hj hkd h
  have h2 : gfEntry d (j + 1) (k + 2) - gfEntry d (j + 1) (k + 1) = _ := gfEntry_succ_sub hkd
  have h3 := gfEntry_succ_sub (j := j) (by omega : k < d)
  have h4 : chooseFall (j + 1) (d - (k + 1)) < chooseFall (d + 1 - (j + 1)) (d - (k + 1)) := by
    omega
  have h5 := chooseFall_succ_le_succ (by omega : j + 1 ≤ d + 1 - (j + 1)) h1 h4.le
  have h6 := chooseFall_succ_succ (d + 1 - (j + 1)) (d - (k + 1))
  have h7 := chooseFall_succ_succ j (d - (k + 1))
  have h8 := chooseFall_nonneg (by omega : j ≤ 2 * (d - (k + 1)) + 1)
  have h9 := chooseFall_nonneg (by omega : j + 1 ≤ 2 * (d - (k + 1)) + 1)
  rw [show d - (k + 1) + 1 = d - k by omega] at h5 h6 h7
  rw [show d + 1 - (j + 1) + 1 = d + 1 - j by omega] at h6
  omega

/-- **The last row increases strictly** from the column `d / 2` up to the column
`3 * (d - 1) / 4 + 1`. -/
theorem gfEntry_half_lt (hk : d / 2 ≤ k) (hk' : k ≤ 3 * (d - 1) / 4) (hkd : k < d) :
    gfEntry d (d / 2) k < gfEntry d (d / 2) (k + 1) := by
  have h := gfEntry_succ_sub (j := d / 2) hkd
  obtain ⟨s, hs⟩ : ∃ s, d - k = s + 1 := ⟨d - k - 1, by omega⟩
  suffices chooseFall (d / 2) (d - k) < chooseFall (d + 1 - d / 2) (d - k) by omega
  rw [hs]
  have h1 := chooseFall_succ_succ (d / 2) s
  have h2 := chooseFall_pos (by omega : d / 2 < 2 * s + 1) (by omega)
  rcases Nat.even_or_odd' d with ⟨h', rfl | rfl⟩
  · rw [show 2 * h' + 1 - 2 * h' / 2 = 2 * h' / 2 + 1 by omega]
    omega
  · have h3 := chooseFall_succ_succ ((2 * h' + 1) / 2 + 1) s
    have h4 := chooseFall_nonneg (by omega : (2 * h' + 1) / 2 + 1 ≤ 2 * s + 1)
    rw [show 2 * h' + 1 + 1 - (2 * h' + 1) / 2 = (2 * h' + 1) / 2 + 1 + 1 by omega]
    omega

end TopComb.FaceNumbers
