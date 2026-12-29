module

public import TopComb.FaceNumbers.CyclicFaceNumbers
public import TopComb.FaceNumbers.Unimodality

/-!
# Log-concave sequences, h-vectors and f-vectors

A finite sequence `a_0, …, a_n` is **log-concave** if `a_k * a_(k+2) ≤ a_(k+1) ^ 2` for all `k` with
`k + 2 ≤ n` (`TopComb.FaceNumbers.IsLogConcaveUpTo n a`).

* `TopComb.FaceNumbers.IsLogConcaveUpTo.isUnimodalUpTo`: a positive log-concave sequence is
  unimodal.
* `TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform`: **if `h_0, …, h_d` is nonnegative and
  log-concave without internal zeros and `h_0 > 0`, then the sequence
  `f_(k-1) = ∑ i, binom (d - i) (k - i) * h_i`, `0 ≤ k ≤ d`, is log-concave**;
  `TopComb.FaceNumbers.binomialTransform_mul_le_sq` is one more inequality of this kind at the end
  of the sequence.
* `TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount`,
  `TopComb.FaceNumbers.isUnimodalUpTo_augFaceCount`: a simplicial complex whose h-vector is
  log-concave in this sense has a log-concave and unimodal f-vector.
* `TopComb.FaceNumbers.isLogConcaveUpTo_cyclicFaceNumber`: the numbers of faces of cyclic
  polytopes are log-concave.

The numbers `f` are the last row of a triangle of the numbers
`∑ i, binom (k - i) (j - i) * h_i`, `0 ≤ j ≤ k + 1`, `k ≤ d`, with the recursion of Pascal's
triangle and the right border `h_1, h_2, …`. Log-concavity passes from each row to the next one. For
an entry next to the border this uses that `h` is log-concave; symmetry and unimodality of `h` are
not needed.

## References

* L. Major, *Unimodality of f-vectors of cyclic polytopes*, arXiv:1106.4597.
-/

@[expose] public section

open Finset

namespace TopComb.FaceNumbers

variable {d n k j : ℕ}

/-! ### Log-concave sequences -/

/-- The sequence `a 0, …, a n` is **log-concave**: `a k * a (k + 2) ≤ a (k + 1) ^ 2` for all `k`
with `k + 2 ≤ n`. -/
def IsLogConcaveUpTo {R : Type*} [Monoid R] [LE R] (n : ℕ) (a : ℕ → R) : Prop :=
  ∀ k, k + 2 ≤ n → a k * a (k + 2) ≤ a (k + 1) ^ 2

theorem IsLogConcaveUpTo.congr {R : Type*} [Monoid R] [LE R] {a b : ℕ → R}
    (h : IsLogConcaveUpTo n a) (hab : ∀ i ≤ n, a i = b i) : IsLogConcaveUpTo n b := by
  intro k hk
  rw [← hab k (by omega), ← hab (k + 1) (by omega), ← hab (k + 2) hk]
  exact h k hk

theorem IsLogConcaveUpTo.mono {R : Type*} [Monoid R] [LE R] {a : ℕ → R} {m : ℕ}
    (h : IsLogConcaveUpTo n a) (hmn : m ≤ n) : IsLogConcaveUpTo m a :=
  fun k hk => h k (hk.trans hmn)

theorem isLogConcaveUpTo_natCast {a : ℕ → ℕ} :
    IsLogConcaveUpTo n (fun i => (a i : ℤ)) ↔ IsLogConcaveUpTo n a := by
  simp only [IsLogConcaveUpTo]
  norm_cast

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a h : ℕ → R}

/-- **A positive log-concave sequence is unimodal.** -/
theorem IsLogConcaveUpTo.isUnimodalUpTo (ha : IsLogConcaveUpTo n a) (hpos : ∀ k ≤ n, 0 < a k) :
    IsUnimodalUpTo n a := by
  have hmid : ∀ k, 0 ≤ k → k + 1 < n → a (k + 1) ≤ a k → a (k + 2) ≤ a (k + 1) := by
    intro k _ hk hle
    refine le_of_mul_le_mul_left ?_ (hpos k (by omega))
    calc a k * a (k + 2) ≤ a (k + 1) ^ 2 := ha k (by omega)
      _ = a (k + 1) * a (k + 1) := sq _
      _ ≤ a k * a (k + 1) := mul_le_mul_of_nonneg_right hle (hpos _ (by omega)).le
  obtain ⟨p, -, hp, h1, h2⟩ := exists_peak (a := a) (n := n) (Nat.zero_le n)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) hmid fun k hk hkn => absurd hkn (not_lt.2 hk)
  exact ⟨p, hp, h1, h2⟩

/-- For a positive log-concave sequence the quotients `a (i + 1) / a i` decrease. -/
theorem IsLogConcaveUpTo.mul_succ_le (ha : IsLogConcaveUpTo d a) (hpos : ∀ k ≤ d, 0 < a k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < d) : a i * a (j + 1) ≤ a (i + 1) * a j := by
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := ha j (by omega)
    refine le_of_mul_le_mul_right ?_ (hpos j (by omega))
    calc a i * a (j + 2) * a j = a i * (a j * a (j + 2)) := by ring
      _ ≤ a i * a (j + 1) ^ 2 := mul_le_mul_of_nonneg_left h2 (hpos i (by omega)).le
      _ = a i * a (j + 1) * a (j + 1) := by ring
      _ ≤ a (i + 1) * a j * a (j + 1) := mul_le_mul_of_nonneg_right h1 (hpos _ (by omega)).le
      _ = a (i + 1) * a (j + 1) * a j := by ring

/-- If the quotients `h (i + 1) / h i` decrease, then `h_i h_c ≤ h_a h_b` for `i + c = a + b` and
`i ≤ a, b`. -/
theorem mul_le_mul_of_add_eq {R : Type*} [CommRing R] [LinearOrder R] {h : ℕ → R}
    (hh : ∀ i j, i ≤ j → j < d → h i * h (j + 1) ≤ h (i + 1) * h j)
    {i c a b : ℕ} (hc : c ≤ d) (hia : i ≤ a) (hib : i ≤ b) (hab : a + b = i + c) :
    h i * h c ≤ h a * h b := by
  wlog hle : a ≤ b generalizing a b
  · rw [mul_comm (h a)]
    exact this hib hia (by omega) (by omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hia
  obtain rfl : c = b + s := by omega
  clear hab hia hib
  induction s generalizing b with
  | zero => exact le_rfl
  | succ s ih =>
    have h1 := ih (b := b + 1) (by omega) (by omega)
    rw [show b + 1 + s = b + (s + 1) by omega] at h1
    exact h1.trans (hh (i + s) b (by omega) (by omega))

section Triangle

/-! ### The triangle -/

variable {R : Type*} [CommRing R]

theorem binomialTransform_one_zero (k : ℕ) (h : ℕ → R) : binomialTransform k 1 h 0 = h 0 := by
  simp [binomialTransform]

/-- The right border of the triangle. -/
theorem binomialTransform_one_succ_self (k : ℕ) (h : ℕ → R) :
    binomialTransform k 1 h (k + 1) = h (k + 1) := by
  rw [binomialTransform, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hi; omega)]
    simp

/-- The last entry before the border is a partial sum. -/
theorem binomialTransform_one_self (k : ℕ) (h : ℕ → R) :
    binomialTransform k 1 h k = ∑ i ∈ range (k + 1), h i :=
  sum_congr rfl fun i _ => by simp

/-- **The recursion of Pascal's triangle.** -/
theorem binomialTransform_one_succ_succ (h : ℕ → R) (hj : j ≤ k) :
    binomialTransform (k + 1) 1 h (j + 1) =
      binomialTransform k 1 h j + binomialTransform k 1 h (j + 1) := by
  simp only [binomialTransform, one_pow, one_mul]
  rw [sum_range_succ, sum_range_succ _ (j + 1), ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show k + 1 - i = k - i + 1 by omega, show j + 1 - i = j - i + 1 by omega,
      Nat.choose_succ_succ]
    push_cast
    ring
  · simp

/-- The entry before the last one of the row `k + 1` is a sum of partial sums. -/
theorem binomialTransform_one_succ_left (h : ℕ → R) (k : ℕ) :
    binomialTransform (k + 1) 1 h k = ∑ j ∈ range (k + 1), ∑ i ∈ range (j + 1), h i := by
  induction k with
  | zero => simp [binomialTransform]
  | succ k ih =>
    rw [binomialTransform_one_succ_succ h (Nat.le_succ k), ih, binomialTransform_one_self,
      ← sum_range_succ (fun j => ∑ i ∈ range (j + 1), h i)]

end Triangle

/-! ### Log-concavity of the rows -/

theorem binomialTransform_one_nonneg (h0 : ∀ i ≤ j, 0 ≤ h i) : 0 ≤ binomialTransform k 1 h j :=
  sum_nonneg fun i hi => by
    have := h0 i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    positivity

theorem binomialTransform_one_pos (h0 : ∀ i ≤ j, 0 ≤ h i) (hpos : 0 < h 0) (hj : j ≤ k) :
    0 < binomialTransform k 1 h j := by
  refine sum_pos' (fun i hi => ?_) ⟨0, mem_range.2 (Nat.succ_pos j), ?_⟩
  · have := h0 i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    positivity
  · have : (0 : R) < (k - 0).choose (j - 0) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity

/-- `(h_0 + ⋯ + h_j) h_(m+1) ≤ (h_0 + ⋯ + h_m) h_(j+1)` for `j ≤ m`. -/
theorem sum_mul_succ_le (h0 : ∀ i ≤ d, 0 ≤ h i)
    (hh : ∀ i j, i ≤ j → j < d → h i * h (j + 1) ≤ h (i + 1) * h j) {j m : ℕ} (hjm : j ≤ m)
    (hm : m < d) :
    (∑ i ∈ range (j + 1), h i) * h (m + 1) ≤ (∑ i ∈ range (m + 1), h i) * h (j + 1) := by
  have h1 : ∑ i ∈ range (j + 1), h (m - j + i) ≤ ∑ i ∈ range (m + 1), h i := by
    rw [show m + 1 = m - j + (j + 1) by omega, sum_range_add _ (m - j) (j + 1)]
    refine le_add_of_nonneg_left (sum_nonneg fun i hi => h0 i ?_)
    have := mem_range.1 hi
    omega
  calc (∑ i ∈ range (j + 1), h i) * h (m + 1)
      = ∑ i ∈ range (j + 1), h i * h (m + 1) := sum_mul ..
    _ ≤ ∑ i ∈ range (j + 1), h (m - j + i) * h (j + 1) := sum_le_sum fun i hi => by
        have := mem_range.1 hi
        exact mul_le_mul_of_add_eq hh hm (by omega) (by omega) (by omega)
    _ = (∑ i ∈ range (j + 1), h (m - j + i)) * h (j + 1) := (sum_mul ..).symm
    _ ≤ (∑ i ∈ range (m + 1), h i) * h (j + 1) :=
        mul_le_mul_of_nonneg_right h1 (h0 _ (by omega))

/-- **The inequality at the border of the triangle.** -/
theorem binomialTransform_one_mul_border_le (h0 : ∀ i ≤ d, 0 ≤ h i)
    (hh : ∀ i j, i ≤ j → j < d → h i * h (j + 1) ≤ h (i + 1) * h j) (hk : k + 2 ≤ d) :
    binomialTransform (k + 1) 1 h k * h (k + 2) ≤ binomialTransform (k + 1) 1 h (k + 1) ^ 2 := by
  rw [binomialTransform_one_succ_left, binomialTransform_one_self, sum_mul, sq]
  calc ∑ j ∈ range (k + 1), (∑ i ∈ range (j + 1), h i) * h (k + 2)
      ≤ ∑ j ∈ range (k + 1), (∑ i ∈ range (k + 2), h i) * h (j + 1) := sum_le_sum fun j hj =>
        sum_mul_succ_le h0 hh (by have := mem_range.1 hj; omega) (by omega)
    _ = (∑ i ∈ range (k + 2), h i) * ∑ j ∈ range (k + 1), h (j + 1) := (mul_sum ..).symm
    _ ≤ (∑ i ∈ range (k + 2), h i) * ∑ i ∈ range (k + 2), h i := by
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i hi => h0 i (by
          have := mem_range.1 hi
          omega))
        rw [sum_range_succ' _ (k + 1)]
        exact le_add_of_nonneg_right (h0 0 (Nat.zero_le d))

/-- **Log-concavity passes from a row to the next one**, for the entries that are not next to the
border. -/
theorem binomialTransform_one_succ_mul_le (h0 : ∀ i ≤ k + 1, 0 ≤ h i) (hpos : 0 < h 0)
    (hk : IsLogConcaveUpTo (k + 1) (binomialTransform k 1 h)) (hj : j + 2 ≤ k + 1) :
    binomialTransform (k + 1) 1 h j * binomialTransform (k + 1) 1 h (j + 2) ≤
      binomialTransform (k + 1) 1 h (j + 1) ^ 2 := by
  have hnn : ∀ i ≤ k + 1, 0 ≤ binomialTransform k 1 h i := fun i hi =>
    binomialTransform_one_nonneg fun l hl => h0 l (hl.trans hi)
  have hp : ∀ i ≤ k, 0 < binomialTransform k 1 h i := fun i hi =>
    binomialTransform_one_pos (fun l hl => h0 l (by omega)) hpos hi
  rw [binomialTransform_one_succ_succ h (by omega : j ≤ k),
    binomialTransform_one_succ_succ h (by omega : j + 1 ≤ k)]
  rcases j with _ | j
  · rw [binomialTransform_one_zero, ← binomialTransform_one_zero k h]
    have h1 := hk 0 (by omega)
    have h2 := mul_nonneg (hp 0 (by omega)).le (hnn 1 (by omega))
    have h3 := sq_nonneg (binomialTransform k 1 h 0)
    simp only [zero_add] at h1 ⊢
    linarith [add_sq (binomialTransform k 1 h 0) (binomialTransform k 1 h 1)]
  · rw [binomialTransform_one_succ_succ h (by omega : j ≤ k)]
    have h1 := hk j (by omega)
    have h2 := hk (j + 1) (by omega)
    have ha := hnn j (by omega)
    have hb := hp (j + 1) (by omega)
    have hc := hnn (j + 2) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at h1 h2 hb ⊢
    set a := binomialTransform k 1 h j
    set b := binomialTransform k 1 h (j + 1)
    set c := binomialTransform k 1 h (j + 2)
    set e := binomialTransform k 1 h (j + 3)
    have h3 : a * e ≤ b * c := by
      refine le_of_mul_le_mul_left ?_ hb
      calc b * (a * e) = a * (b * e) := by ring
        _ ≤ a * c ^ 2 := mul_le_mul_of_nonneg_left h2 ha
        _ = a * c * c := by ring
        _ ≤ b ^ 2 * c := mul_le_mul_of_nonneg_right h1 hc
        _ = b * (b * c) := by ring
    linarith [show (a + b) * (c + e) = a * c + a * e + b * c + b * e by ring,
      show (b + c) ^ 2 = b ^ 2 + 2 * (b * c) + c ^ 2 by ring]

/-- The rows of the triangle are log-concave, the border included. -/
theorem isLogConcaveUpTo_succ_binomialTransform (h0 : ∀ i ≤ d, 0 ≤ h i) (hpos : 0 < h 0)
    (hh : ∀ i j, i ≤ j → j < d → h i * h (j + 1) ≤ h (i + 1) * h j) (hk : k < d) :
    IsLogConcaveUpTo (k + 1) (binomialTransform k 1 h) := by
  induction k with
  | zero => exact fun j hj => absurd hj (by omega)
  | succ k ih =>
    intro j hj
    rcases (show j ≤ k by omega).eq_or_lt with rfl | hjk
    · rw [binomialTransform_one_succ_self]
      exact binomialTransform_one_mul_border_le h0 hh (by omega)
    · exact binomialTransform_one_succ_mul_le (fun i hi => h0 i (by omega)) hpos
        (ih (by omega)) (by omega)

/-- **Log-concave h-vectors have log-concave f-vectors**: let `h_0 > 0`, `h_i ≥ 0` for `i ≤ d` and
`h_i h_(j+1) ≤ h_(i+1) h_j` for `i ≤ j < d`. Then the sequence
`f_(k-1) = ∑ i, binom (d - i) (k - i) * h_i`, `0 ≤ k ≤ d`, is log-concave. -/
theorem isLogConcaveUpTo_binomialTransform (h0 : ∀ i ≤ d, 0 ≤ h i) (hpos : 0 < h 0)
    (hh : ∀ i j, i ≤ j → j < d → h i * h (j + 1) ≤ h (i + 1) * h j) :
    IsLogConcaveUpTo d (binomialTransform d 1 h) := by
  rcases d with _ | d
  · exact fun j hj => absurd hj (by omega)
  · exact fun j hj => binomialTransform_one_succ_mul_le h0 hpos
      (isLogConcaveUpTo_succ_binomialTransform h0 hpos hh (Nat.lt_succ_self d)) hj

/-- The inequality `f_(d-2) h_d ≤ f_(d-1) ^ 2` for a log-concave h-vector. -/
theorem binomialTransform_mul_le_sq (h0 : ∀ i ≤ d + 1, 0 ≤ h i) (hpos : 0 < h 0)
    (hh : ∀ i j, i ≤ j → j < d + 1 → h i * h (j + 1) ≤ h (i + 1) * h j) :
    binomialTransform (d + 1) 1 h d * h (d + 1) ≤ binomialTransform (d + 1) 1 h (d + 1) ^ 2 := by
  have hc := h0 (d + 1) le_rfl
  rw [binomialTransform_one_succ_succ h le_rfl, binomialTransform_one_succ_self]
  rcases d with _ | d
  · rw [binomialTransform_one_zero, binomialTransform_one_zero]
    have h2 := mul_nonneg hpos.le hc
    linarith [add_sq (h 0) (h (0 + 1)), sq_nonneg (h 0), sq_nonneg (h (0 + 1))]
  · have h1 := isLogConcaveUpTo_succ_binomialTransform h0 hpos hh (Nat.lt_succ_self (d + 1)) d
      (by omega)
    rw [binomialTransform_one_succ_self] at h1
    have h2 : 0 ≤ binomialTransform (d + 1) 1 h (d + 1) :=
      binomialTransform_one_nonneg fun i hi => h0 i (by omega)
    rw [binomialTransform_one_succ_succ h (Nat.le_succ d)]
    linarith [add_sq (binomialTransform (d + 1) 1 h (d + 1)) (h (d + 1 + 1)),
      mul_nonneg h2 hc, sq_nonneg (h (d + 1 + 1)),
      add_mul (binomialTransform (d + 1) 1 h d) (binomialTransform (d + 1) 1 h (d + 1))
        (h (d + 1 + 1))]

/-! ### Simplicial complexes -/

section Complexes

open PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- **Simplicial complexes with log-concave h-vectors have log-concave f-vectors**: let the
h-vector satisfy `h_i ≥ 0` for `i ≤ d` and `h_i h_(j+1) ≤ h_(i+1) h_j` for `i ≤ j < d`. Then the
sequence `f_(-1), f_0, …, f_(d-1)` is log-concave. -/
theorem isLogConcaveUpTo_augFaceCount (h0 : ∀ i ≤ d, 0 ≤ K.hNumber d i)
    (hh : ∀ i j, i ≤ j → j < d →
      K.hNumber d i * K.hNumber d (j + 1) ≤ K.hNumber d (i + 1) * K.hNumber d j) :
    IsLogConcaveUpTo d K.augFaceCount :=
  isLogConcaveUpTo_natCast.1 ((isLogConcaveUpTo_binomialTransform h0
    (by rw [hNumber_zero]; exact zero_lt_one) hh).congr fun _ hi =>
      (augFaceCount_eq_binomialTransform hi).symm)

/-- **Simplicial complexes with log-concave h-vectors have unimodal f-vectors.** -/
theorem isUnimodalUpTo_augFaceCount (h0 : ∀ i ≤ d, 0 ≤ K.hNumber d i)
    (hh : ∀ i j, i ≤ j → j < d →
      K.hNumber d i * K.hNumber d (j + 1) ≤ K.hNumber d (i + 1) * K.hNumber d j) :
    IsUnimodalUpTo d K.augFaceCount := by
  refine isUnimodalUpTo_natCast.1 (IsLogConcaveUpTo.isUnimodalUpTo (isLogConcaveUpTo_natCast.2
    (isLogConcaveUpTo_augFaceCount h0 hh)) fun k hk => ?_)
  rw [augFaceCount_eq_binomialTransform hk]
  exact binomialTransform_one_pos (fun i hi => h0 i (hi.trans hk))
    (by rw [hNumber_zero]; exact zero_lt_one) hk

end Complexes

/-! ### Cyclic polytopes -/

/-- The quotients `binom (p + i + 1) (i + 1) / binom (p + i) i` decrease. -/
theorem choose_mul_choose_succ_le (p : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (p + i).choose i * (p + (j + 1)).choose (j + 1) ≤
      (p + (i + 1)).choose (i + 1) * (p + j).choose j := by
  have key : ∀ i, (p + (i + 1)).choose (i + 1) * (i + 1) = (p + i + 1) * (p + i).choose i :=
    fun i => (Nat.add_one_mul_choose_eq (p + i) i).symm
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (i + 1) * (j + 1))
  calc (p + i).choose i * (p + (j + 1)).choose (j + 1) * ((i + 1) * (j + 1))
      = (p + i).choose i * (i + 1) * ((p + (j + 1)).choose (j + 1) * (j + 1)) := by ring
    _ = (p + i).choose i * (p + j).choose j * ((i + 1) * (p + j + 1)) := by rw [key j]; ring
    _ ≤ (p + i).choose i * (p + j).choose j * ((p + i + 1) * (j + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.mul_le_mul_left p hij
        linarith
    _ = (p + (i + 1)).choose (i + 1) * (i + 1) * ((p + j).choose j * (j + 1)) := by
        rw [key i]; ring
    _ = (p + (i + 1)).choose (i + 1) * (p + j).choose j * ((i + 1) * (j + 1)) := by ring

theorem choose_add_mono (p : ℕ) : Monotone fun i => (p + i).choose i :=
  monotone_nat_of_le_succ fun i => by
    rw [← add_assoc, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

theorem cyclicHNumber_eq_choose (hd : d < n) (i : ℕ) :
    cyclicHNumber n d i = (n - d - 1 + min i (d - i)).choose (min i (d - i)) := by
  rw [cyclicHNumber, show n - d + min i (d - i) - 1 = n - d - 1 + min i (d - i) by omega]

theorem cyclicHNumber_pos (hd : d < n) (i : ℕ) : 0 < cyclicHNumber n d i := by
  rw [cyclicHNumber_eq_choose hd]
  exact Nat.choose_pos (Nat.le_add_left _ _)

/-- **The h-vectors of cyclic polytopes are log-concave.** -/
theorem cyclicHNumber_mul_succ_le (hd : d < n) {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    cyclicHNumber n d i * cyclicHNumber n d (j + 1) ≤
      cyclicHNumber n d (i + 1) * cyclicHNumber n d j := by
  simp only [cyclicHNumber_eq_choose hd]
  rcases le_or_gt (2 * (j + 1)) d with h1 | h1
  · rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
      min_eq_left (by omega)]
    exact choose_mul_choose_succ_le _ hij
  · rcases le_or_gt (2 * i + 1) d with h2 | h2
    · exact Nat.mul_le_mul (choose_add_mono _ (by omega)) (choose_add_mono _ (by omega))
    · rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega),
        min_eq_right (by omega), show d - i = d - (i + 1) + 1 by omega,
        show d - j = d - (j + 1) + 1 by omega, mul_comm, mul_comm (Nat.choose _ (d - (i + 1)))]
      exact choose_mul_choose_succ_le _ (by omega)

theorem cyclicFaceNumber_eq_binomialTransform (n d k : ℕ) :
    (cyclicFaceNumber n d k : ℤ) =
      binomialTransform d 1 (fun i => (cyclicHNumber n d i : ℤ)) k := by
  rw [cyclicFaceNumber, binomialTransform]
  push_cast
  exact sum_congr rfl fun i _ => by simp

theorem cyclicFaceNumber_pos (hd : d < n) (hk : k ≤ d) : 0 < cyclicFaceNumber n d k := by
  zify
  rw [cyclicFaceNumber_eq_binomialTransform]
  exact binomialTransform_one_pos (fun _ _ => Int.natCast_nonneg _)
    (by exact_mod_cast cyclicHNumber_pos hd 0) hk

/-- **The numbers of faces of cyclic polytopes are log-concave**, for even and for odd `d`. -/
theorem isLogConcaveUpTo_cyclicFaceNumber (hd : d < n) :
    IsLogConcaveUpTo d (cyclicFaceNumber n d) :=
  isLogConcaveUpTo_natCast.1 ((isLogConcaveUpTo_binomialTransform
    (h := fun i => (cyclicHNumber n d i : ℤ)) (fun _ _ => Int.natCast_nonneg _)
    (by exact_mod_cast cyclicHNumber_pos hd 0) fun i j hij hj => by
      exact_mod_cast cyclicHNumber_mul_succ_le hd hij hj).congr fun i _ =>
        (cyclicFaceNumber_eq_binomialTransform n d i).symm)

/-- The inequality `f_(d-2) f_d ≤ f_(d-1) ^ 2` for cyclic polytopes, with `f_d = 1`. -/
theorem cyclicFaceNumber_le_sq (hd : d + 1 < n) :
    cyclicFaceNumber n (d + 1) d ≤ cyclicFaceNumber n (d + 1) (d + 1) ^ 2 := by
  have h1 := binomialTransform_mul_le_sq (h := fun i => (cyclicHNumber n (d + 1) i : ℤ))
    (fun _ _ => Int.natCast_nonneg _) (by exact_mod_cast cyclicHNumber_pos hd 0)
    fun i j hij hj => by exact_mod_cast cyclicHNumber_mul_succ_le hd hij hj
  rw [← cyclicFaceNumber_eq_binomialTransform, ← cyclicFaceNumber_eq_binomialTransform] at h1
  have h2 : cyclicHNumber n (d + 1) (d + 1) = 1 := by simp [cyclicHNumber]
  rw [h2, Nat.cast_one, mul_one] at h1
  exact_mod_cast h1

end TopComb.FaceNumbers
