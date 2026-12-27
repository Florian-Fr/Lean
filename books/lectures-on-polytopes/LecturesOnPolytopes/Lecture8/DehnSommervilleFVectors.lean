module

public import TopComb.Polytopes.DehnSommervilleComplete
public import TopComb.Polytopes.UpperBoundEquality

/-!
# Lecture 8: the Dehn–Sommerville equations for f-vectors

G. M. Ziegler, *Lectures on Polytopes*, Section 8.3, pp. 252–253, and formula (8.25), p. 255.

For a simplicial polytope `P` the number `f_(k-1)` of the faces with `k` vertices is
`(boundaryComplex P).augFaceCount k`, and `h_k` is `(boundaryComplex P).hNumber d k`.
-/

public section

open Finset Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.FaceNumbers
open TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k : ℕ}

/-- **The first Dehn–Sommerville equation** (p. 252): `2 f_(d-2) = d f_(d-1)` for the simplicial
polytopes of dimension `d ≥ 2`. -/
theorem page_252_ridges_and_facets (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) :
    2 * {G | IsKFace P (d - 2) G}.ncard = d * {G | IsKFace P (d - 1) G}.ncard := by
  have h := two_mul_augFaceCount_pred (K := boundaryComplex P) (by omega : 1 ≤ d)
    (hNumber_sub_boundaryComplex hP hs hdim (by omega))
  rw [ncard_isKFace_eq_augFaceCount hP hs (by omega),
    ncard_isKFace_eq_augFaceCount hP hs (by omega)]
  rwa [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega]

/-- The equations `h_k = h_(d-k)` written out (p. 253), the first form: both sides are expanded in
terms of the numbers of faces. -/
theorem page_253_expanded_form (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (hk : k ≤ d) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k - i) * (d - i).choose (d - k) *
        (boundaryComplex P).augFaceCount i =
      ∑ i ∈ range (d - k + 1), (-1 : ℤ) ^ (d - k - i) * (d - i).choose k *
        (boundaryComplex P).augFaceCount i := by
  have key : ∀ m ≤ d, (boundaryComplex P).hNumber d m = ∑ i ∈ range (m + 1),
      (-1 : ℤ) ^ (m - i) * (d - i).choose (d - m) * (boundaryComplex P).augFaceCount i := by
    intro m hm
    rw [hNumber_eq_binomialTransform hm, binomialTransform]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Nat.choose_symm_of_eq_add (by omega : d - i = m - i + (d - m))]
  rw [← key k hk, ← hNumber_sub_boundaryComplex hP hs hdim hd k hk, key (d - k) (Nat.sub_le _ _),
    Nat.sub_sub_self hk]

/-- The second form of the equations (p. 253):
`f_(k-1) = ∑_{i = k}^d (-1)^(d-i) binom i k f_(i-1)` for `0 ≤ k ≤ d`. -/
theorem page_253_elegant_form (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (hk : k ≤ d) :
    ((boundaryComplex P).augFaceCount k : ℤ) =
      ∑ i ∈ Icc k d, (-1 : ℤ) ^ (d - i) * i.choose k * (boundaryComplex P).augFaceCount i :=
  (hNumber_symmetric_iff (boundaryComplex P) d).1
    (fun i hi => (hNumber_sub_boundaryComplex hP hs hdim hd i hi).symm) k hk

/-- For every simplicial complex, the equations `h_k = h_(d-k)` for all `k ≤ d` are equivalent to
the equations of the second form for all `k ≤ d` (p. 253). -/
theorem page_253_forms_equivalent {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    (∀ k ≤ d, K.hNumber d k = K.hNumber d (d - k)) ↔
      ∀ k ≤ d, (K.augFaceCount k : ℤ) =
        ∑ i ∈ Icc k d, (-1 : ℤ) ^ (d - i) * i.choose k * K.augFaceCount i :=
  hNumber_symmetric_iff K d

/-- The equation for `k = 0` is the formula of Euler and Poincaré (p. 253):
`∑_{i = 1}^d (-1)^(i-1) f_(i-1) = 1 - (-1)^d`. -/
theorem page_253_euler_poincare (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) :
    ∑ i ∈ range d, (-1 : ℤ) ^ i * {G | IsKFace P i G}.ncard = 1 - (-1) ^ d := by
  have h := page_253_elegant_form hP hs hdim hd (Nat.zero_le d)
  rw [augFaceCount_zero, Nat.cast_one] at h
  have h1 : Icc 0 d = range (d + 1) := by ext; simp
  rw [h1, sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, augFaceCount_zero, Nat.sub_zero] at h
  have h2 : ∀ i ∈ range d, (-1 : ℤ) ^ i * {G | IsKFace P i G}.ncard =
      -(-1) ^ d * ((-1 : ℤ) ^ (d - (i + 1)) * (boundaryComplex P).augFaceCount (i + 1)) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [ncard_isKFace_eq_augFaceCount hP hs (by omega), ← mul_assoc]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, d = i + 1 + m := ⟨d - (i + 1), by omega⟩
    rw [Nat.add_sub_cancel_left, neg_mul, ← pow_add, show i + 1 + m + m = i + 1 + 2 * m by ring,
      pow_add, pow_mul, pow_succ]
    simp
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 : ((-1 : ℤ) ^ d) * (-1) ^ d = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-1 : ℤ) ^ d * h + h3

/-- **Independence** (p. 253). The Dehn–Sommerville equations for `0 ≤ k < d / 2`, whose number is
`⌊(d+1)/2⌋`, are linearly independent as conditions on `(f_(-1), …, f_(d-1))`. The row
`dehnSommervilleRow ℚ d k` contains the coefficients of `h_k - h_(d-k)`. -/
theorem page_253_linearIndependent (d : ℕ) :
    LinearIndependent ℚ fun k : Fin ((d + 1) / 2) => dehnSommervilleRow ℚ d k :=
  linearIndependent_dehnSommervilleRow ℚ d

/-- The meaning of `dehnSommervilleRow`: its product with the f-vector is `h_k - h_(d-k)`. -/
theorem page_253_row {ι : Type*} (K : PreAbstractSimplicialComplex ι) (hk : k ≤ d) :
    ∑ i : Fin (d + 1), dehnSommervilleRow ℤ d k i * (K.augFaceCount i : ℤ) =
      K.hNumber d k - K.hNumber d (d - k) := by
  rw [sum_dehnSommervilleRow_mul hk fun i => (K.augFaceCount i : ℤ),
    hNumber_eq_binomialTransform hk, hNumber_eq_binomialTransform (Nat.sub_le d k)]

/-- **Completeness** (p. 253, quoted there from Grünbaum's book). A linear relation between the
numbers `f_(-1), …, f_(d-1)` holds for all simplicial polytopes of dimension `d ≥ 1` if and only if
it is a linear combination of the Dehn–Sommerville equations. -/
theorem page_253_complete (hd : 1 ≤ d) (α : Fin (d + 1) → ℝ) :
    (∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P → IsSimplicial P →
        affineDim P = d → ∑ i, α i * ((boundaryComplex P).augFaceCount i : ℝ) = 0) ↔
      α ∈ Submodule.span ℝ
        (Set.range fun k : Fin ((d + 1) / 2) => dehnSommervilleRow ℝ d k) :=
  forall_sum_mul_augFaceCount_eq_zero_iff hd α

/-- **The first half of the f-vector determines the f-vector** (p. 255): if two simplicial polytopes
of dimension `d` have the same numbers `f_(i-1)` for `i ≤ d / 2`, then they have the same
f-vector. -/
theorem page_255_half_determines {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Q : Set F} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hQ : IsPolytope Q) (hsQ : IsSimplicial Q) (hdimQ : affineDim Q = d)
    (hd : 1 ≤ d)
    (h : ∀ i ≤ d / 2, (boundaryComplex P).augFaceCount i = (boundaryComplex Q).augFaceCount i)
    (hk : k ≤ d) : (boundaryComplex P).augFaceCount k = (boundaryComplex Q).augFaceCount k :=
  augFaceCount_eq_of_forall_two_mul_le (hNumber_sub_boundaryComplex hP hs hdim hd)
    (hNumber_sub_boundaryComplex hQ hsQ hdimQ hd) (fun i hi => h i (by omega)) hk

/-- **Formula (8.25)** (p. 255): `f_(k-1)` is the sum over `0 ≤ i ≤ d / 2` of
`(binom (d-i) (k-i) + binom i (k-d+i)) h_i`, where one half of the term for `i = d / 2` is taken if
`d` is even. `halfSum d` denotes this sum. The binomial coefficients are written with the lower
entry `d - k`, so that they vanish for `i > k` and for `i < d - k`; the formula holds for all
`k ≤ d`. -/
theorem formula_8_25 (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 1 ≤ d) (hk : k ≤ d) :
    ((boundaryComplex P).augFaceCount k : ℚ) = halfSum d fun i =>
      ((d - i).choose (d - k) + i.choose (d - k) : ℚ) * (boundaryComplex P).hNumber d i :=
  augFaceCount_eq_halfSum (hNumber_sub_boundaryComplex hP hs hdim hd) hk

/-- The sum with one half of the last term (p. 255), for odd `d`. -/
theorem page_255_halfSum_odd (hd : Odd d) (T : ℕ → ℚ) :
    halfSum d T = ∑ i ∈ range (d / 2 + 1), T i :=
  halfSum_of_odd hd T

/-- The sum with one half of the last term (p. 255), for even `d`. -/
theorem page_255_halfSum_even (hd : Even d) (T : ℕ → ℚ) :
    halfSum d T = ∑ i ∈ range (d / 2), T i + T (d / 2) / 2 :=
  halfSum_of_even hd T

end LecturesOnPolytopes
