module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# The passage between f-vectors and h-vectors

For a commutative ring `R`, a natural number `d` and `x : R` the **binomial transform** of a
sequence `f` is
`binomialTransform d x f k = ∑ i ≤ k, x ^ (k - i) * binom (d - i) (k - i) * f i`.
If `f` is read as the polynomial `∑ i, f i * t ^ (d - i)`, this is the substitution `t ↦ t + x`. For
a simplicial complex of dimension `d - 1` the transform with `x = 1` leads from the h-vector to the
f-vector (with `f_(-1) = 1` as entry `0`), and the transform with `x = -1` leads back.

* `TopComb.FaceNumbers.binomialTransform_binomialTransform`,
  `TopComb.FaceNumbers.binomialTransform_zero`: the transforms form a one-parameter group;
  so the transforms with `1` and `-1` are inverse to each other.
* `TopComb.FaceNumbers.binomialTransform_reverse`: reversal of the h-vector in terms of the
  f-vector.
* `TopComb.FaceNumbers.symmetric_iff_sum_choose`: **two forms of the Dehn–Sommerville equations**.
  The h-vector is symmetric if and only if `f k = ∑ i, (-1) ^ (d - i) * binom i k * f i` for all
  `k ≤ d`.
* `TopComb.FaceNumbers.linearIndependent_dehnSommervilleRow`: the equations `h k = h (d - k)`,
  `0 ≤ k < d / 2`, are **linearly independent** conditions on the f-vector.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.3, pp. 249–253.
-/

@[expose] public section

open Finset

namespace TopComb.FaceNumbers

variable {R : Type*} [CommRing R]

/-- The binomial transform `k ↦ ∑ i ≤ k, x ^ (k - i) * binom (d - i) (k - i) * f i` of a sequence.
With `x = 1` it leads from the h-vector to the f-vector of a complex of dimension `d - 1`, with
`x = -1` from the f-vector to the h-vector. -/
def binomialTransform (d : ℕ) (x : R) (f : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ range (k + 1), x ^ (k - i) * ((d - i).choose (k - i) : R) * f i

theorem binomialTransform_congr {d k : ℕ} {x : R} {f g : ℕ → R} (h : ∀ i ≤ k, f i = g i) :
    binomialTransform d x f k = binomialTransform d x g k :=
  sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.1 (mem_range.1 hi))]

theorem binomialTransform_zero (d : ℕ) (f : ℕ → R) (k : ℕ) :
    binomialTransform d 0 f k = f k := by
  rw [binomialTransform, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro i hi
    rw [zero_pow (by have := mem_range.1 hi; omega), zero_mul, zero_mul]

/-- The binomial transforms form a one-parameter group. -/
theorem binomialTransform_binomialTransform (d k : ℕ) (x y : R) (f : ℕ → R) :
    binomialTransform d x (binomialTransform d y f) k = binomialTransform d (x + y) f k := by
  simp only [binomialTransform, mul_sum]
  rw [sum_comm' (t' := range (k + 1)) (s' := fun i => Ico i (k + 1)) (by
    intro j i
    simp only [mem_range, mem_Ico]
    omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [sum_Ico_eq_sum_range, Nat.succ_sub hi', add_comm x y, add_pow, sum_mul, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ k - i := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h := Nat.choose_mul (n := d - i) (k := k - i) (s := m) hm'
  have h' : ((d - i).choose (k - i) : R) * (k - i).choose m =
      (d - i).choose m * (d - (i + m)).choose (k - (i + m)) := by
    rw [← Nat.sub_sub, ← Nat.sub_sub, ← Nat.cast_mul, h, Nat.cast_mul]
  rw [Nat.add_sub_cancel_left, Nat.sub_add_eq k i m]
  rw [Nat.sub_add_eq k i m] at h'
  linear_combination (-(x ^ (k - i - m) * y ^ m * f i)) * h'

/-- From the f-vector to the h-vector and back. -/
theorem binomialTransform_one_neg_one (d k : ℕ) (f : ℕ → R) :
    binomialTransform d 1 (binomialTransform d (-1) f) k = f k := by
  rw [binomialTransform_binomialTransform, add_neg_cancel, binomialTransform_zero]

/-- From the h-vector to the f-vector and back. -/
theorem binomialTransform_neg_one_one (d k : ℕ) (f : ℕ → R) :
    binomialTransform d (-1) (binomialTransform d 1 f) k = f k := by
  rw [binomialTransform_binomialTransform, neg_add_cancel, binomialTransform_zero]

/-- `∑ j ≤ k, (-1) ^ j * binom m j * binom (d - j) (k - j) = binom (d - m) k` for `m ≤ d`. -/
theorem sum_neg_one_pow_choose_mul_choose {d m : ℕ} (hm : m ≤ d) (k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * m.choose j * (d - j).choose (k - j) =
      (d - m).choose k := by
  -- Compare the coefficients in `(-X + (1 + X)) ^ m * (1 + X) ^ (d - m) = (1 + X) ^ (d - m)`.
  have h : ∑ j ∈ range (m + 1), Polynomial.C ((-1 : ℤ) ^ j * m.choose j) *
      (Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - j)) = (1 + Polynomial.X) ^ (d - m) := by
    have h1 := add_pow (-Polynomial.X : Polynomial ℤ) (1 + Polynomial.X) m
    rw [neg_add_cancel_comm_assoc, one_pow] at h1
    rw [← one_mul ((1 + Polynomial.X : Polynomial ℤ) ^ (d - m))]
    conv_rhs => enter [1]; rw [h1]
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show d - j = m - j + (d - m) by omega, pow_add, neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff k) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_one_add_X_pow] at h2
  rw [← h2]
  trans ∑ j ∈ range (m + k + 1), (-1 : ℤ) ^ j * m.choose j *
    (if j ≤ k then ((d - j).choose (k - j) : ℤ) else 0)
  · rw [← sum_subset (range_mono (by omega : k + 1 ≤ m + k + 1))]
    · refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (mem_range.2 (Nat.lt_succ_of_le h))), mul_zero]
  · symm
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (not_lt.1 fun h => hj (mem_range.2 h) : m + 1 ≤ j),
      Nat.cast_zero, mul_zero, zero_mul]

/-- **Reversal of the h-vector.** Let `h` be the h-vector of `f`. The f-vector of the reversed
sequence `i ↦ h (d - i)` has the entries `∑ i ≤ d, (-1) ^ (d - i) * binom i k * f i`. -/
theorem binomialTransform_reverse {d k : ℕ} (hk : k ≤ d) (f : ℕ → R) :
    binomialTransform d 1 (fun i => binomialTransform d (-1) f (d - i)) k =
      ∑ i ∈ range (d + 1), (-1) ^ (d - i) * (i.choose k : R) * f i := by
  simp only [binomialTransform, mul_sum, one_pow, one_mul]
  rw [sum_comm' (t' := range (d + 1)) (s' := fun i => range (min k (d - i) + 1)) (by
    intro j i
    simp only [mem_range]
    omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h := sum_neg_one_pow_choose_mul_choose (Nat.sub_le d i) k
  rw [Nat.sub_sub_self hi'] at h
  have h' := congrArg (Int.cast (R := R)) h
  push_cast at h'
  rw [← h', mul_sum, sum_mul]
  rw [← sum_subset (range_mono (by omega : min k (d - i) + 1 ≤ k + 1))]
  · refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ min k (d - i) := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 : d - j - i = d - i - j := by omega
    rw [h1, Nat.choose_symm (by omega : j ≤ d - i)]
    have h2 : (-1 : R) ^ (d - i) * (-1) ^ j = (-1) ^ (d - i - j) := by
      rw [← pow_add, show d - i + j = d - i - j + 2 * j by omega, pow_add, pow_mul]
      simp
    rw [← h2]
    ring
  · intro j hj hj'
    have h1 : d - i < j := by
      simp only [mem_range] at hj hj'
      omega
    rw [Nat.choose_eq_zero_of_lt h1]
    simp

/-- **Two forms of the Dehn–Sommerville equations** (G. M. Ziegler, *Lectures on Polytopes*, p.
253). The h-vector of `f` is symmetric if and only if
`f k = ∑ i, (-1) ^ (d - i) * binom i k * f i` for all `k ≤ d`. The terms with `i < k` vanish. -/
theorem symmetric_iff_sum_choose {d : ℕ} (f : ℕ → R) :
    (∀ k ≤ d, binomialTransform d (-1) f k = binomialTransform d (-1) f (d - k)) ↔
      ∀ k ≤ d, f k = ∑ i ∈ range (d + 1), (-1) ^ (d - i) * (i.choose k : R) * f i := by
  constructor
  · intro h k hk
    rw [← binomialTransform_reverse hk]
    refine (binomialTransform_one_neg_one d k f).symm.trans ?_
    exact binomialTransform_congr fun i hi => h i (hi.trans hk)
  · intro h k hk
    have h1 : ∀ j ≤ k, f j = binomialTransform d 1
        (fun i => binomialTransform d (-1) f (d - i)) j := fun j hj => by
      rw [binomialTransform_reverse (hj.trans hk)]
      exact h j (hj.trans hk)
    rw [binomialTransform_congr h1, binomialTransform_neg_one_one]

/-- The coefficient of `f i` in the equation `h k = h (d - k)`, written for the f-vector:
`∑ i ≤ k, (-1) ^ (k - i) * binom (d - i) (d - k) * f i =
  ∑ i ≤ d - k, (-1) ^ (d - k - i) * binom (d - i) k * f i`.
The binomial coefficients vanish for `i > k` and for `i > d - k`. -/
def dehnSommervilleRow (R : Type*) [CommRing R] (d k : ℕ) (i : Fin (d + 1)) : R :=
  (-1) ^ (k - i) * ((d - i).choose (d - k) : R) - (-1) ^ (d - k - i) * ((d - i).choose k : R)

theorem binomialTransform_neg_one_eq_sum_fin {d k : ℕ} (hk : k ≤ d) (f : ℕ → R) :
    binomialTransform d (-1) f k =
      ∑ i : Fin (d + 1), (-1) ^ (k - i) * ((d - i).choose (d - k) : R) * f i := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (-1) ^ (k - i) * ((d - i).choose (d - k) : R) * f i) (d + 1), binomialTransform,
    ← sum_subset (range_mono (Nat.succ_le_succ hk))]
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Nat.choose_symm_of_eq_add (by omega : d - i = k - i + (d - k))]
  · intro i hi hi'
    rw [mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega : d - i < d - k)]
    simp

/-- The rows are the differences `h k - h (d - k)` as linear forms in the f-vector. -/
theorem sum_dehnSommervilleRow_mul {d k : ℕ} (hk : k ≤ d) (f : ℕ → R) :
    ∑ i : Fin (d + 1), dehnSommervilleRow R d k i * f i =
      binomialTransform d (-1) f k - binomialTransform d (-1) f (d - k) := by
  rw [binomialTransform_neg_one_eq_sum_fin hk,
    binomialTransform_neg_one_eq_sum_fin (Nat.sub_le d k),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dehnSommervilleRow, sub_mul, Nat.sub_sub_self hk]

/-- **The Dehn–Sommerville equations are linearly independent** (G. M. Ziegler, *Lectures on
Polytopes*, p. 253): the equations `h k = h (d - k)` for `0 ≤ k < d / 2`, whose number is
`⌊(d + 1) / 2⌋`, are linearly independent conditions on the f-vector. -/
theorem linearIndependent_dehnSommervilleRow (R : Type*) [CommRing R] (d : ℕ) :
    LinearIndependent R fun k : Fin ((d + 1) / 2) => dehnSommervilleRow R d k := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  have hm := m.2
  -- the f-vector whose h-vector is the unit vector at `m`
  let e : ℕ → R := fun i => if i = m then 1 else 0
  have h := congrArg (fun v : Fin (d + 1) → R => ∑ i, v i * binomialTransform d 1 e i) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero,
    sum_mul] at h
  rw [sum_comm] at h
  simp only [mul_assoc] at h
  simp only [← mul_sum] at h
  rw [sum_eq_single m] at h
  · rw [sum_dehnSommervilleRow_mul (by omega), binomialTransform_neg_one_one,
      binomialTransform_neg_one_one] at h
    simpa [e, show d - (m : ℕ) ≠ m by omega] using h
  · intro k _ hkm
    have hk := k.2
    have hkm' : (k : ℕ) ≠ m := fun h => hkm (Fin.ext h)
    rw [sum_dehnSommervilleRow_mul (by omega), binomialTransform_neg_one_one,
      binomialTransform_neg_one_one]
    simp [e, hkm', show d - (k : ℕ) ≠ m by omega]
  · simp

end TopComb.FaceNumbers
