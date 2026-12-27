module

public import TopComb.FaceNumbers.Unimodality
public import TopComb.Polytopes.McMullenCorrespondence

/-!
# The f-vectors of cyclic polytopes with many vertices

By `f = g * M_d` the face numbers of the cyclic polytope `C_d(n)` are linear combinations of the
rows of the matrix `M_d` with the coefficients `binom (n - d - 2 + j) j`, `j ≤ d / 2`. For large
`n` the last row dominates.

* `TopComb.FaceNumbers.exists_forall_pos_sum_choose`: a linear combination of the numbers
  `binom (x + j - 1) j`, `j ≤ m`, is positive for large `x` if the coefficient for `j = m` is.
* `TopComb.FaceNumbers.exists_forall_cyclicFaceNumber_peak`: **for fixed `d ≥ 3` and large `n` the
  f-vector of `C_d(n)` increases strictly up to `f_p` and decreases strictly from there, for
  `p = ⌊3 (d - 1) / 4⌋`.**
* `TopComb.FaceNumbers.exists_forall_cyclicFaceNumber_add_lt`: for `d ≥ 8` and large `n` the sums
  `f_i + f_(d-1-i)` are larger for `i = 2` than for `i = ⌊(d - 1) / 2⌋`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.6.
-/

public section

open Finset

namespace TopComb.FaceNumbers

variable {d k m n : ℕ}

/-- For large `x` the numbers `binom (x + j - 1) j` with the largest `j` dominate: a linear
combination with a positive last coefficient is positive. -/
theorem exists_forall_pos_sum_choose (a : ℕ → ℤ) (ha : 0 < a m) :
    ∃ X, ∀ x : ℕ, X ≤ x → 0 < ∑ j ∈ range (m + 1), ((x + j - 1).choose j : ℤ) * a j := by
  rcases m with _ | m
  · exact ⟨0, fun x _ => by simpa using ha⟩
  set B := ∑ j ∈ range (m + 1), (a j).natAbs with hB
  refine ⟨B * (m + 1) + 1, fun x hx => ?_⟩
  set M := (x + m - 1).choose m with hM
  have hM0 : 0 < M := Nat.choose_pos (by omega)
  -- the numbers increase with `j`
  have hmono : ∀ j ≤ m, (x + j - 1).choose j ≤ M := by
    intro j hj
    rw [hM, ← Nat.choose_symm_of_eq_add (by omega : x + j - 1 = (x - 1) + j),
      ← Nat.choose_symm_of_eq_add (by omega : x + m - 1 = (x - 1) + m)]
    exact Nat.choose_le_choose _ (by omega)
  have hlast : B * M < (x + (m + 1) - 1).choose (m + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (x + m - 1) m
    rw [show x + m - 1 + 1 = x + (m + 1) - 1 by omega] at h1
    refine lt_of_mul_lt_mul_right (a := m + 1) ?_ (Nat.zero_le _)
    rw [← h1, mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hM0
  have h2 : -((B * M : ℕ) : ℤ) ≤ ∑ j ∈ range (m + 1), ((x + j - 1).choose j : ℤ) * a j := by
    rw [hB, sum_mul]
    push_cast
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have h3 : ((x + j - 1).choose j : ℤ) ≤ M := by
      exact_mod_cast hmono j (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have h4 : (0 : ℤ) ≤ (x + j - 1).choose j := Int.natCast_nonneg _
    nlinarith [neg_abs_le (a j), abs_nonneg (a j)]
  rw [sum_range_succ]
  have h3 : ((x + (m + 1) - 1).choose (m + 1) : ℤ) ≤ (x + (m + 1) - 1).choose (m + 1) * a (m + 1) :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) ha
  have h4 : ((B * M : ℕ) : ℤ) < (x + (m + 1) - 1).choose (m + 1) := by exact_mod_cast hlast
  omega

/-- For large `n` the inequality `f_(k-1) < f_k` holds for `C_d(n)` if it holds in the last row of
the matrix `M_d`. -/
theorem exists_forall_cyclicFaceNumber_lt (hk : k < d)
    (h : gfEntry d (d / 2) k < gfEntry d (d / 2) (k + 1)) :
    ∃ N, d < N ∧ ∀ n, N ≤ n → cyclicFaceNumber n d k < cyclicFaceNumber n d (k + 1) := by
  obtain ⟨X, hX⟩ := exists_forall_pos_sum_choose (m := d / 2)
    (fun j => gfEntry d j (k + 1) - gfEntry d j k) (sub_pos.2 h)
  refine ⟨X + d + 1, by omega, fun n hn => ?_⟩
  have h1 := hX (n - d - 1) (by omega)
  have h2 := cyclicFaceNumber_eq_faceNumbersOfG (by omega : d < n) hk.le
  have h3 := cyclicFaceNumber_eq_faceNumbersOfG (by omega : d < n) (by omega : k + 1 ≤ d)
  simp_rw [mul_sub, sum_sub_distrib] at h1
  rw [faceNumbersOfG] at h2 h3
  rw [← h2, ← h3] at h1
  omega

/-- **The peak of the f-vector of a cyclic polytope with many vertices.** Let `d ≥ 3` and
`p = ⌊3 (d - 1) / 4⌋`. For all sufficiently large `n` the face numbers of `C_d(n)` satisfy
`f_(-1) < f_0 < … < f_p > … > f_(d-1)`. -/
theorem exists_forall_cyclicFaceNumber_peak (hd : 3 ≤ d) :
    ∃ N, d < N ∧ ∀ n, N ≤ n →
      (∀ k ≤ 3 * (d - 1) / 4, cyclicFaceNumber n d k < cyclicFaceNumber n d (k + 1)) ∧
      ∀ k, 3 * (d - 1) / 4 < k → k < d →
        cyclicFaceNumber n d (k + 1) < cyclicFaceNumber n d k := by
  have h1 : ∀ k, ∃ N, d < N ∧ ∀ n, N ≤ n → d / 2 ≤ k → k ≤ 3 * (d - 1) / 4 →
      cyclicFaceNumber n d k < cyclicFaceNumber n d (k + 1) := by
    intro k
    by_cases h : d / 2 ≤ k ∧ k ≤ 3 * (d - 1) / 4
    · obtain ⟨N, hN, h2⟩ := exists_forall_cyclicFaceNumber_lt (by omega : k < d)
        (gfEntry_half_lt h.1 h.2 (by omega))
      exact ⟨N, hN, fun n hn _ _ => h2 n hn⟩
    · exact ⟨d + 1, by omega, fun n _ h2 h3 => absurd ⟨h2, h3⟩ h⟩
  choose N hdN hN using h1
  refine ⟨∑ k ∈ range d, N k, (hdN 0).trans_le (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_range.2 (by omega))), fun n hn => ?_⟩
  have hNn : ∀ k < d, N k ≤ n := fun k hk =>
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hk)).trans hn
  have hdn : d < n := (hdN 0).trans_le (hNn 0 (by omega))
  have h0 : (0 : ℤ) < ((n - d - 1 + 0 - 1).choose 0 : ℕ) := by simp
  have key : ∀ k ≤ d, (cyclicFaceNumber n d k : ℤ) =
      faceNumbersOfG d (fun j => (n - d - 1 + j - 1).choose j) k :=
    fun k hk => cyclicFaceNumber_eq_faceNumbersOfG hdn hk
  refine ⟨fun k hk => ?_, fun k hk hkd => ?_⟩
  · by_cases hk2 : 2 * k < d
    · have h2 := faceNumbersOfG_lt_succ (g := fun j => ((n - d - 1 + j - 1).choose j : ℤ)) h0
        (fun _ => Int.natCast_nonneg _) hk2
      rw [← key k (by omega), ← key (k + 1) (by omega)] at h2
      exact_mod_cast h2
    · exact hN k n (hNn k (by omega)) (by omega) hk
  · have h2 := faceNumbersOfG_succ_lt (g := fun j => ((n - d - 1 + j - 1).choose j : ℤ)) h0
      (fun _ => Int.natCast_nonneg _) hd hk hkd
    rw [← key k (by omega), ← key (k + 1) (by omega)] at h2
    exact_mod_cast h2

/-- The last row of the matrix `M_d` for `d ≥ 8`: the sum of the entries for faces of dimension `2`
and `d - 3` is larger than that for the dimensions in the middle. -/
theorem gfEntry_half_add_lt (hd : 8 ≤ d) :
    gfEntry d (d / 2) ((d + 1) / 2) + gfEntry d (d / 2) (d + 1 - (d + 1) / 2) <
      gfEntry d (d / 2) 3 + gfEntry d (d / 2) (d - 2) := by
  have h3 : ∀ m : ℕ, ((m + 1).choose 3 : ℤ) = m.choose 3 + m.choose 2 := fun m => by
    rw [Nat.choose_succ_succ' m 2]
    push_cast
    ring
  have h2 : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = m * (m - 1) := fun m => by
    rcases m with _ | m
    · simp
    · have h4 := Nat.choose_two_right (m + 1)
      have h5 : (m + 1) * (m + 1 - 1) % 2 = 0 := by
        rw [Nat.add_sub_cancel, mul_comm]
        exact Nat.even_iff.1 (Nat.even_mul_succ_self m)
      have h6 : 2 * (m + 1).choose 2 = (m + 1) * m := by
        rw [h4, Nat.add_sub_cancel] at *
        omega
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact_mod_cast h6
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
    simp only [gfEntry]
    rw [show 2 * (r + 4) / 2 = r + 4 by omega, show (2 * (r + 4) + 1) / 2 = r + 4 by omega,
      show 2 * (r + 4) + 1 - (r + 4) = r + 4 + 1 by omega,
      show 2 * (r + 4) + 1 - (r + 4 + 1) = r + 4 by omega,
      show 2 * (r + 4) + 1 - (2 * (r + 4) - 2) = 3 by omega, h3,
      Nat.choose_self, Nat.choose_self, Nat.choose_succ_self, Nat.choose_succ_self_right,
      Nat.choose_eq_zero_of_lt (by omega : r + 4 + 1 < 2 * (r + 4) + 1 - 3),
      Nat.choose_eq_zero_of_lt (by omega : r + 4 < 2 * (r + 4) + 1 - 3)]
    have := h2 (r + 4)
    push_cast at this ⊢
    nlinarith
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
    simp only [gfEntry]
    rw [show (2 * (r + 4) + 1) / 2 = r + 4 by omega,
      show (2 * (r + 4) + 1 + 1) / 2 = r + 4 + 1 by omega,
      show 2 * (r + 4) + 1 + 1 - (r + 4) = r + 4 + 1 + 1 by omega,
      show 2 * (r + 4) + 1 + 1 - (r + 4 + 1) = r + 4 + 1 by omega,
      show 2 * (r + 4) + 1 + 1 - (r + 4 + 1) = r + 4 + 1 by omega,
      show 2 * (r + 4) + 1 + 1 - (2 * (r + 4) + 1 - 2) = 3 by omega, h3, h3,
      Nat.choose_succ_self, Nat.choose_succ_self_right,
      Nat.choose_eq_zero_of_lt (by omega : r + 4 + 1 + 1 < 2 * (r + 4) + 1 + 1 - 3),
      Nat.choose_eq_zero_of_lt (by omega : r + 4 < 2 * (r + 4) + 1 + 1 - 3)]
    have h5 := h2 (r + 4)
    have h6 := h2 (r + 4 + 1)
    push_cast at h5 h6 ⊢
    nlinarith

/-- **The symmetric sums of the face numbers of cyclic polytopes.** For `d ≥ 8` and all sufficiently
large `n` the sum `f_i + f_(d-1-i)` for `C_d(n)` is larger for `i = 2` than for
`i = ⌊(d - 1) / 2⌋`. -/
theorem exists_forall_cyclicFaceNumber_add_lt (hd : 8 ≤ d) :
    ∃ N, d < N ∧ ∀ n, N ≤ n →
      cyclicFaceNumber n d ((d + 1) / 2) + cyclicFaceNumber n d (d + 1 - (d + 1) / 2) <
        cyclicFaceNumber n d 3 + cyclicFaceNumber n d (d - 2) := by
  obtain ⟨X, hX⟩ := exists_forall_pos_sum_choose (m := d / 2)
    (fun j => (gfEntry d j 3 + gfEntry d j (d - 2)) -
      (gfEntry d j ((d + 1) / 2) + gfEntry d j (d + 1 - (d + 1) / 2)))
    (sub_pos.2 (gfEntry_half_add_lt hd))
  refine ⟨X + d + 1, by omega, fun n hn => ?_⟩
  have h1 := hX (n - d - 1) (by omega)
  have key : ∀ k ≤ d, ∑ j ∈ range (d / 2 + 1), ((n - d - 1 + j - 1).choose j : ℤ) * gfEntry d j k =
      cyclicFaceNumber n d k :=
    fun k hk => (cyclicFaceNumber_eq_faceNumbersOfG (by omega) hk).symm
  simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h1
  rw [key _ (by omega), key _ (by omega), key _ (by omega), key _ (by omega)] at h1
  omega

end TopComb.FaceNumbers
