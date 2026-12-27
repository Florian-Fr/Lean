module

public import Mathlib.Data.Matrix.Mul
public import TopComb.FaceNumbers.DehnSommervilleForms
public import TopComb.GTheorem.Necessity

/-!
# The matrix between g-vectors and f-vectors

Let `h_0, …, h_d` be symmetric, `h_(d-i) = h_i`, and `g_0 = h_0`, `g_i = h_i - h_(i-1)`. The
f-vector belonging to the h-vector is a linear function of `g_0, …, g_⌊d/2⌋`: with the matrix `M_d`
of the entries `m_(j,k) = binom (d + 1 - j) (d + 1 - k) - binom j (d + 1 - k)`, `0 ≤ j ≤ d / 2`,
`0 ≤ k ≤ d`, one has `f_(k-1) = ∑ j, g_j * m_(j,k)`.

* `TopComb.FaceNumbers.gfEntry d j k`: the numbers `m_(j,k)`, and
  `TopComb.FaceNumbers.gVectorMatrix d`: the matrix `M_d`.
* `TopComb.FaceNumbers.gfEntry_eq_sum`: `m_(j,k) = ∑ i = j, …, d - j, binom i (d - k)`.
* `TopComb.FaceNumbers.gfEntry_eq_zero`, `gfEntry_self`, `one_lt_gfEntry`,
  `gfEntry_half`: **the entries are zero below the diagonal, one on the diagonal, and greater than
  one above the diagonal**, except for `m_(d/2,d) = 1` for even `d`.
* `TopComb.FaceNumbers.augFaceCount_eq_faceNumbersOfG`: **the f-vector in terms of the g-vector**.
* `TopComb.FaceNumbers.eq_of_faceNumbersOfG_eq`: the f-vector determines the g-vector.

## References

* A. Björner, *Partial unimodality for f-vectors of simplicial polytopes and spheres*, in:
  Jerusalem Combinatorics '93, Contemp. Math. 178 (1994), 45–54.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.6, pp. 269–270.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.GTheorem

namespace TopComb.FaceNumbers

variable {d j k : ℕ}

/-! ### The entries -/

/-- The entry `binom (d + 1 - j) (d + 1 - k) - binom j (d + 1 - k)` of the matrix `M_d`, the
coefficient of `g_j` in the formula for `f_(k-1)`. It is meant for `2 * j ≤ d` and `k ≤ d`. -/
def gfEntry (d j k : ℕ) : ℤ := (d + 1 - j).choose (d + 1 - k) - j.choose (d + 1 - k)

/-- **The matrix `M_d`** with the rows `0, …, d / 2` and the columns `0, …, d`. It takes the
g-vector of a simplicial polytope of dimension `d` to its f-vector `(f_(-1), f_0, …, f_(d-1))`. -/
def gVectorMatrix (d : ℕ) : Matrix (Fin (d / 2 + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun j k => gfEntry d j k

@[simp] theorem gVectorMatrix_apply (d : ℕ) (j : Fin (d / 2 + 1)) (k : Fin (d + 1)) :
    gVectorMatrix d j k = gfEntry d j k := rfl

theorem sum_range_choose_eq (n e : ℕ) : ∑ i ∈ range n, i.choose e = n.choose (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- The entries as sums of binomial coefficients: `m_(j,k) = ∑ i = j, …, d - j, binom i (d - k)`. -/
theorem gfEntry_eq_sum (hj : 2 * j ≤ d) (hk : k ≤ d) :
    gfEntry d j k = ∑ i ∈ Ico j (d + 1 - j), (i.choose (d - k) : ℤ) := by
  rw [sum_Ico_eq_sub _ (by omega : j ≤ d + 1 - j), gfEntry, Nat.succ_sub hk]
  norm_cast
  rw [sum_range_choose_eq, sum_range_choose_eq]

/-- **The entries of `M_d` are nonnegative.** -/
theorem gfEntry_nonneg (hj : 2 * j ≤ d) (hk : k ≤ d) : 0 ≤ gfEntry d j k := by
  rw [gfEntry_eq_sum hj hk]
  exact sum_nonneg fun i _ => Int.natCast_nonneg _

/-- **The entries of `M_d` below the diagonal are zero.** -/
theorem gfEntry_eq_zero (hj : 2 * j ≤ d) (hk : k < j) : gfEntry d j k = 0 := by
  rw [gfEntry, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), sub_self]

/-- **The entries of `M_d` on the diagonal are one.** -/
theorem gfEntry_self (hj : 2 * j ≤ d) : gfEntry d j j = 1 := by
  rw [gfEntry, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- The entries of the last column: `m_(j,d) = d + 1 - 2 * j`. -/
theorem gfEntry_last (hj : 2 * j ≤ d) : gfEntry d j d = d + 1 - 2 * j := by
  rw [gfEntry, Nat.add_sub_cancel_left, Nat.choose_one_right, Nat.choose_one_right,
    Nat.cast_sub (by omega)]
  push_cast
  ring

/-- For even `d` the last entry of the last row is one. -/
theorem gfEntry_half (hd : 2 * j = d) : gfEntry d j d = 1 := by
  rw [gfEntry_last hd.le, ← hd]
  push_cast
  ring

/-- **The entries of `M_d` above the diagonal are greater than one**, except for the entry in the
last row and the last column for even `d`. -/
theorem one_lt_gfEntry (hj : 2 * j ≤ d) (hjk : j < k) (hk : k ≤ d) (h : ¬(2 * j = d ∧ k = d)) :
    1 < gfEntry d j k := by
  rcases hk.eq_or_lt with rfl | hk'
  · rw [gfEntry_last hj]
    omega
  · rw [gfEntry_eq_sum hj hk]
    have h1 : ((d - j).choose (d - k) : ℤ) ≤ ∑ i ∈ Ico j (d + 1 - j), (i.choose (d - k) : ℤ) :=
      single_le_sum (f := fun i : ℕ => (i.choose (d - k) : ℤ)) (fun i _ => Int.natCast_nonneg _)
        (mem_Ico.2 ⟨by omega, by omega⟩)
    have h2 : 1 < (d - j).choose (d - k) := by
      obtain ⟨e, he⟩ : ∃ e, d - k = e + 1 := ⟨d - k - 1, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, d - j = m + 1 := ⟨d - j - 1, by omega⟩
      rw [he, hm, Nat.choose_succ_succ']
      have h3 : 0 < m.choose e := Nat.choose_pos (by omega)
      have h4 : 0 < m.choose (e + 1) := Nat.choose_pos (by omega)
      omega
    omega

/-- The entries on and above the diagonal are positive. -/
theorem gfEntry_pos (hj : 2 * j ≤ d) (hjk : j ≤ k) (hk : k ≤ d) : 0 < gfEntry d j k := by
  rcases hjk.eq_or_lt with rfl | hjk'
  · rw [gfEntry_self hj]
    exact one_pos
  · by_cases h : 2 * j = d ∧ k = d
    · rw [h.2, gfEntry_half h.1]
      exact one_pos
    · exact one_pos.trans (one_lt_gfEntry hj hjk' hk h)

/-! ### From the g-vector to the f-vector -/

/-- The entry `f_(k-1) = ∑ j ≤ d / 2, g_j * m_(j,k)` of the f-vector that belongs to the g-vector
`g`, for complexes of dimension `d - 1`. -/
def faceNumbersOfG (d : ℕ) (g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range (d / 2 + 1), g j * gfEntry d j k

theorem vecMul_gVectorMatrix (d : ℕ) (g : ℕ → ℤ) (k : Fin (d + 1)) :
    Matrix.vecMul (fun j : Fin (d / 2 + 1) => g j) (gVectorMatrix d) k =
      faceNumbersOfG d g k := by
  rw [Matrix.vecMul, dotProduct, faceNumbersOfG,
    ← Fin.sum_univ_eq_sum_range fun j => g j * gfEntry d j k]
  rfl

theorem faceNumbersOfG_congr {g g' : ℕ → ℤ} (h : ∀ j, 2 * j ≤ d → g j = g' j) (k : ℕ) :
    faceNumbersOfG d g k = faceNumbersOfG d g' k :=
  sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega)]

/-- Only the numbers `g_j` with `j ≤ k` contribute to `f_(k-1)`. -/
theorem faceNumbersOfG_eq_sum_min (g : ℕ → ℤ) (k : ℕ) :
    faceNumbersOfG d g k = ∑ j ∈ range (min k (d / 2) + 1), g j * gfEntry d j k := by
  symm
  refine sum_subset (range_mono (by omega)) fun j hj hj' => ?_
  rw [mem_range] at hj hj'
  rw [gfEntry_eq_zero (by omega) (by omega), mul_zero]

theorem faceNumbersOfG_zero (d : ℕ) (g : ℕ → ℤ) : faceNumbersOfG d g 0 = g 0 := by
  rw [faceNumbersOfG_eq_sum_min, Nat.zero_min, zero_add, sum_range_one, gfEntry_self (by omega),
    mul_one]

/-- `f_0 = (d + 1) g_0 + g_1`. -/
theorem faceNumbersOfG_one (hd : 2 ≤ d) (g : ℕ → ℤ) :
    faceNumbersOfG d g 1 = (d + 1) * g 0 + g 1 := by
  rw [faceNumbersOfG_eq_sum_min, min_eq_left (by omega), sum_range_succ, sum_range_one,
    gfEntry_self (by omega), gfEntry]
  rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_succ_self_right,
    Nat.choose_eq_zero_of_lt (by omega)]
  push_cast
  ring

/-- **The f-vector determines the g-vector**: if `g` and `g'` lead to the same numbers `f_(k-1)`
for `k ≤ d / 2`, then `g_j = g'_j` for `j ≤ d / 2`. -/
theorem eq_of_faceNumbersOfG_eq {g g' : ℕ → ℤ}
    (h : ∀ k, 2 * k ≤ d → faceNumbersOfG d g k = faceNumbersOfG d g' k) (hj : 2 * j ≤ d) :
    g j = g' j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h1 := h j hj
    rw [faceNumbersOfG_eq_sum_min, faceNumbersOfG_eq_sum_min, min_eq_left (by omega),
      sum_range_succ, sum_range_succ, gfEntry_self hj, mul_one, mul_one,
      sum_congr rfl fun i hi => by
        rw [ih i (mem_range.1 hi) (by have := mem_range.1 hi; omega)]] at h1
    exact add_left_cancel h1

/-- **From the h-vector to the f-vector by way of the g-vector.** If
`h_i = g_0 + ⋯ + g_(min i (d - i))`, then `∑ i ≤ d, binom (d - i) (d - k) * h_i` is the number
`∑ j ≤ d / 2, g_j * m_(j,k)`. -/
theorem sum_choose_mul_eq_faceNumbersOfG {g h : ℕ → ℤ}
    (hh : ∀ i ≤ d, h i = ∑ j ∈ range (min i (d - i) + 1), g j) (hk : k ≤ d) :
    ∑ i ∈ range (d + 1), ((d - i).choose (d - k) : ℤ) * h i = faceNumbersOfG d g k := by
  rw [sum_congr rfl fun i hi => by rw [hh i (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_sum],
    sum_comm' (t' := range (d / 2 + 1)) (s' := fun j => Ico j (d + 1 - j)) (by
      intro i j
      simp only [mem_range, mem_Ico]
      omega), faceNumbersOfG]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have h1 := sum_Ico_reflect (fun i => g j * (i.choose (d - k) : ℤ)) j (m := d + 1 - j) (n := d)
    (by omega)
  rw [Nat.sub_sub_self (by omega : j ≤ d + 1)] at h1
  rw [gfEntry_eq_sum (by omega) hk, mul_sum, ← h1]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- For a symmetric h-vector the numbers `g_i = h_i - h_(i-1)` are determined by those for
`i ≤ d / 2`: `h_i = g_0 + ⋯ + g_(min i (d - i))`. -/
theorem hNumber_eq_sum_gNumber {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i) {i : ℕ} (hi : i ≤ d) :
    K.hNumber d i = ∑ j ∈ range (min i (d - i) + 1), gNumber K d j := by
  have h : ∀ m, K.hNumber d m = ∑ j ∈ range (m + 1), gNumber K d j := by
    intro m
    induction m with
    | zero => rw [zero_add, sum_range_one, gNumber]
    | succ m ih => rw [sum_range_succ, ← ih, gNumber]; ring
  rcases le_total i (d - i) with h1 | h1
  · rw [min_eq_left h1, h]
  · rw [min_eq_right h1, ← hsymm i hi, h]

/-- **The Dehn–Sommerville equations for the g-vector** (G. M. Ziegler, *Lectures on Polytopes*, p.
269): `g_(d+1-k) = -g_k` for `1 ≤ k ≤ d + 1`, where `h_(d+1) = 0`. -/
theorem gNumber_sub {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i) (hk : 1 ≤ k) (hkd : k ≤ d + 1) :
    gNumber K d (d + 1 - k) = -gNumber K d k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_add_right]
  rcases Nat.lt_or_ge i d with hi | hi
  · obtain ⟨e, he⟩ : ∃ e, d - i = e + 1 := ⟨d - i - 1, by omega⟩
    have h1 := hsymm i hi.le
    have h2 := hsymm (i + 1) hi
    rw [show d - (i + 1) = e by omega] at h2
    rw [he] at h1 ⊢
    rw [gNumber, gNumber, h1, h2]
    ring
  · obtain rfl : i = d := by omega
    have h1 := hsymm i le_rfl
    rw [Nat.sub_self] at h1 ⊢
    rw [gNumber, gNumber, hNumber_eq_zero_of_lt (Nat.lt_succ_self i), h1]
    ring

/-- **The f-vector in terms of the g-vector** (G. M. Ziegler, *Lectures on Polytopes*, p. 269): for
a complex with symmetric h-vector one has `f_(k-1) = ∑ j ≤ d / 2, g_j * m_(j,k)` for `k ≤ d`. -/
theorem augFaceCount_eq_faceNumbersOfG {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i) (hk : k ≤ d) :
    (K.augFaceCount k : ℤ) = faceNumbersOfG d (gNumber K d) k := by
  rw [← sum_choose_mul_eq_faceNumbersOfG (fun i hi => hNumber_eq_sum_gNumber hsymm hi) hk,
    augFaceCount_eq_sum_hNumber hk, ← sum_subset (range_mono (Nat.succ_le_succ hk))]
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Nat.choose_symm_of_eq_add (by omega : d - i = k - i + (d - k))]
  · intro i hi hi'
    rw [mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega : d - i < d - k)]
    simp

end TopComb.FaceNumbers
