module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import TopComb.FaceNumbers.BinomialTransform
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Forms of the Dehn–Sommerville equations

Let `K` be a simplicial complex whose h-vector is symmetric: `h (d - k) = h k` for `k ≤ d`. This
holds for the boundary complexes of simplicial polytopes of dimension `d`. The numbers
`K.augFaceCount i` are the entries `f_(i-1)` of the f-vector, with the value `1` for `i = 0`.

* `TopComb.FaceNumbers.hNumber_symmetric_iff`: the h-vector is symmetric if and only if
  `f_(k-1) = ∑ i, (-1) ^ (d - i) * binom i k * f_(i-1)` for all `k ≤ d`.
* `TopComb.FaceNumbers.two_mul_augFaceCount_pred`: `2 f_(d-2) = d f_(d-1)`.
* `TopComb.FaceNumbers.augFaceCount_eq_halfSum`: **the f-vector in terms of the first half of the
  h-vector**.
* `TopComb.FaceNumbers.augFaceCount_eq_of_forall_two_mul_le`: the first half of the f-vector
  determines the f-vector.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 252–255.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.FaceNumbers

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {d k : ℕ}

theorem augFaceCount_eq_binomialTransform (hk : k ≤ d) :
    (K.augFaceCount k : ℤ) = binomialTransform d 1 (fun i => K.hNumber d i) k := by
  rw [augFaceCount_eq_sum_hNumber hk, binomialTransform]
  exact sum_congr rfl fun i _ => by rw [one_pow, one_mul]

theorem hNumber_eq_binomialTransform (hk : k ≤ d) :
    K.hNumber d k = binomialTransform d (-1) (fun i => (K.augFaceCount i : ℤ)) k :=
  hNumber_eq_sum hk

/-- **The Dehn–Sommerville equations for the f-vector** (G. M. Ziegler, *Lectures on Polytopes*, p.
253): the h-vector is symmetric if and only if
`f_(k-1) = ∑ i, (-1) ^ (d - i) * binom i k * f_(i-1)` for all `k ≤ d`. -/
theorem hNumber_symmetric_iff (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    (∀ k ≤ d, K.hNumber d k = K.hNumber d (d - k)) ↔
      ∀ k ≤ d, (K.augFaceCount k : ℤ) =
        ∑ i ∈ Icc k d, (-1 : ℤ) ^ (d - i) * i.choose k * K.augFaceCount i := by
  have h := symmetric_iff_sum_choose (d := d) fun i => (K.augFaceCount i : ℤ)
  have h1 : (∀ k ≤ d, K.hNumber d k = K.hNumber d (d - k)) ↔
      ∀ k ≤ d, binomialTransform d (-1) (fun i => (K.augFaceCount i : ℤ)) k =
        binomialTransform d (-1) (fun i => (K.augFaceCount i : ℤ)) (d - k) :=
    forall₂_congr fun k hk => by
      rw [hNumber_eq_binomialTransform hk, hNumber_eq_binomialTransform (Nat.sub_le d k)]
  rw [h1, h]
  refine forall₂_congr fun k hk => Eq.congr_right ?_
  symm
  refine sum_subset (fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hi).2))
    fun i hi hi' => ?_
  rw [Nat.choose_eq_zero_of_lt (not_le.1 fun h =>
    hi' (mem_Icc.2 ⟨h, Nat.lt_succ_iff.1 (mem_range.1 hi)⟩))]
  simp

/-- **Ridges and facets**: `2 f_(d-2) = d f_(d-1)` for a complex of dimension `d - 1` with symmetric
h-vector (G. M. Ziegler, *Lectures on Polytopes*, p. 252). -/
theorem two_mul_augFaceCount_pred (hd : 1 ≤ d)
    (hsymm : ∀ k ≤ d, K.hNumber d (d - k) = K.hNumber d k) :
    2 * K.augFaceCount (d - 1) = d * K.augFaceCount d := by
  have h := (hNumber_symmetric_iff K d).1 (fun k hk => (hsymm k hk).symm) (d - 1) (Nat.sub_le d 1)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, sum_Icc_succ_top (Nat.le_succ e), Icc_self, sum_singleton] at h
  rw [Nat.add_sub_cancel]
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_one, pow_zero, Nat.choose_self,
    Nat.choose_succ_self_right] at h
  zify
  push_cast at h ⊢
  linarith

/-- The sum `T 0 + T 1 + ⋯ + T ⌊d / 2⌋`, where for even `d` only one half of the last term is taken.
In the book this is a sum with an asterisk (G. M. Ziegler, *Lectures on Polytopes*, p. 255). -/
def halfSum (d : ℕ) (T : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (d / 2 + 1), if 2 * i = d then T i / 2 else T i

theorem halfSum_of_odd (hd : Odd d) (T : ℕ → ℚ) : halfSum d T = ∑ i ∈ range (d / 2 + 1), T i := by
  refine sum_congr rfl fun i _ => ite_eq_right fun h => ?_
  obtain ⟨m, rfl⟩ := hd
  omega

theorem halfSum_of_even (hd : Even d) (T : ℕ → ℚ) :
    halfSum d T = ∑ i ∈ range (d / 2), T i + T (d / 2) / 2 := by
  obtain ⟨m, rfl⟩ := hd
  rw [halfSum, sum_range_succ, ite_eq_left (by omega)]
  congr 1
  refine sum_congr rfl fun i hi => ite_eq_right fun h => ?_
  have := mem_range.1 hi
  omega

theorem halfSum_congr {T U : ℕ → ℚ} (h : ∀ i, 2 * i ≤ d → T i = U i) :
    halfSum d T = halfSum d U :=
  sum_congr rfl fun i hi => by rw [h i (by have := mem_range.1 hi; omega)]

theorem halfSum_mul_left (c : ℚ) (T : ℕ → ℚ) :
    halfSum d (fun i => c * T i) = c * halfSum d T := by
  rw [halfSum, halfSum, mul_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- A sum over `0, …, d` as a sum over the pairs `i, d - i`. -/
theorem sum_range_eq_halfSum (d : ℕ) (T : ℕ → ℚ) :
    ∑ i ∈ range (d + 1), T i = halfSum d fun i => T i + T (d - i) := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [halfSum_of_even hd]
    obtain ⟨m, rfl⟩ := hd
    rw [show (m + m) / 2 = m by omega, show m + m + 1 = m + 1 + m by omega, sum_range_add,
      sum_range_succ, sum_add_distrib, ← sum_range_reflect (fun i => T (m + m - i)) m,
      Nat.add_sub_cancel]
    have h : ∀ i ∈ range m, T (m + 1 + i) = T (m + m - (m - 1 - i)) := fun i hi => by
      have := mem_range.1 hi
      congr 1; omega
    rw [sum_congr rfl h]
    ring
  · rw [halfSum_of_odd hd]
    obtain ⟨m, rfl⟩ := hd
    rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 = m + 1 + (m + 1) by omega,
      sum_range_add, sum_add_distrib, ← sum_range_reflect (fun i => T (2 * m + 1 - i)) (m + 1)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1; omega

/-- **The f-vector in terms of the first half of the h-vector** (G. M. Ziegler, *Lectures on
Polytopes*, (8.25)). If the h-vector is symmetric, then for `k ≤ d` the number `f_(k-1)` is the sum
over `i ≤ d / 2`, with one half of the term for `i = d / 2`, of
`(binom (d - i) (k - i) + binom i (k - d + i)) * h_i`. The binomial coefficients are written as
`binom (d - i) (d - k)` and `binom i (d - k)`; these vanish for `i > k` and for `i < d - k`. -/
theorem augFaceCount_eq_halfSum (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (hk : k ≤ d) : (K.augFaceCount k : ℚ) = halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) * K.hNumber d i := by
  have h : (K.augFaceCount k : ℚ) =
      ∑ i ∈ range (d + 1), ((d - i).choose (d - k) : ℚ) * K.hNumber d i := by
    have h1 := congrArg (Int.cast (R := ℚ)) (augFaceCount_eq_sum_hNumber (K := K) hk)
    push_cast at h1
    rw [h1]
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
  rw [Nat.sub_sub_self (by omega), hsymm i (by omega)]
  ring

/-- **The first half of the f-vector determines the f-vector** (G. M. Ziegler, *Lectures on
Polytopes*, p. 255): if two complexes with symmetric h-vectors have the same numbers `f_(i-1)` for
`i ≤ d / 2`, then they have the same numbers `f_(i-1)` for all `i ≤ d`. -/
theorem augFaceCount_eq_of_forall_two_mul_le
    (hK : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (hL : ∀ i ≤ d, L.hNumber d (d - i) = L.hNumber d i)
    (h : ∀ i, 2 * i ≤ d → K.augFaceCount i = L.augFaceCount i) (hk : k ≤ d) :
    K.augFaceCount k = L.augFaceCount k := by
  have h1 : ∀ i, 2 * i ≤ d → K.hNumber d i = L.hNumber d i := by
    intro i hi
    rw [hNumber_eq_binomialTransform (by omega), hNumber_eq_binomialTransform (by omega)]
    exact binomialTransform_congr fun j hj => by rw [h j (by omega)]
  have h2 : (K.augFaceCount k : ℚ) = L.augFaceCount k := by
    rw [augFaceCount_eq_halfSum hK hk, augFaceCount_eq_halfSum hL hk]
    exact halfSum_congr fun i hi => by rw [h1 i hi]
  exact_mod_cast h2

end TopComb.FaceNumbers
