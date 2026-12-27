module

public import TopComb.FaceNumbers.BinomialTransform
public import TopComb.FaceNumbers.DehnSommervilleForms
public import TopComb.SimplicialPolytopes.PolytopeGTheorem

/-!
# The Dehn–Sommerville equations are a complete list of the linear relations

The Dehn–Sommerville equations `h_k = h_(d-k)`, `0 ≤ k < d / 2`, are linear equations for the
f-vector `(f_(-1), f_0, …, f_(d-1))` of the simplicial polytopes of dimension `d`.

* `TopComb.Polytopes.forall_sum_mul_augFaceCount_eq_zero_iff`: **every linear relation between the
  numbers `f_(-1), …, f_(d-1)` that holds for all simplicial polytopes of dimension `d ≥ 1` is a
  linear combination of the Dehn–Sommerville equations**. The coefficients may be in any commutative
  ring. An inhomogeneous relation is a homogeneous one, since `f_(-1) = 1`.

The proof uses the simplicial polytopes with the h-vectors `h_k = min (j, k, d - k) + 1` for
`j ≤ d / 2`, which exist by the g-theorem.

## References

* B. Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003, Section 9.2.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 253.
-/

public section

open Finset PreAbstractSimplicialComplex TopComb.FaceNumbers TopComb.GTheorem
open TopComb.SimplicialPolytopes TopComb.Polytope

namespace TopComb.Polytopes

/-- For all `j` there is a simplicial polytope of dimension `d ≥ 1` with
`h_k = min (j, k, d - k) + 1`. -/
theorem exists_hNumber_eq_min {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Convex.affineDim P = d ∧
      ∀ k ≤ d, (boundaryComplex P).hNumber d k = (min j (min k (d - k)) + 1 : ℕ) := by
  refine (gTheorem_polytope hd fun k => ((min j (min k (d - k)) + 1 : ℕ) : ℤ)).2
    (mcMullenConditions_iff.2 ⟨fun i hi => ?_, by simp, _, isMSequence_one.truncate j,
      fun i hi => ?_⟩)
  · rw [Nat.sub_sub_self hi, min_comm (d - i)]
  · rw [min_eq_left (by omega : i + 1 ≤ d - (i + 1)), min_eq_left (by omega : i ≤ d - i)]
    split_ifs <;> omega

variable {R : Type*} [CommRing R]

/-- The coefficients of a linear form on f-vectors with respect to the h-vector. -/
private def dualCoeff (d : ℕ) (a : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Icc k d, a i * ((d - k).choose (i - k) : R)

private theorem sum_mul_binomialTransform (d : ℕ) (a h : ℕ → R) :
    ∑ i ∈ range (d + 1), a i * binomialTransform d 1 h i =
      ∑ k ∈ range (d + 1), dualCoeff d a k * h k := by
  simp only [binomialTransform, dualCoeff, mul_sum, sum_mul, one_pow, one_mul]
  rw [sum_comm' (t' := range (d + 1)) (s' := fun k => Icc k d) (by
    intro i k
    simp only [mem_range, mem_Icc]
    omega)]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- A sum over `0, …, d` is the sum of the pairs `i, d - i` with `2 i < d` and the middle term. -/
private theorem sum_range_eq_pairs (d : ℕ) (T : ℕ → R) :
    ∑ i ∈ range (d + 1), T i =
      ∑ i ∈ range ((d + 1) / 2), (T i + T (d - i)) + if Even d then T (d / 2) else 0 := by
  rw [sum_add_distrib]
  have h : ∑ i ∈ range ((d + 1) / 2), T (d - i) = ∑ i ∈ Ico (d / 2 + 1) (d + 1), T i := by
    refine sum_nbij' (fun i => d - i) (fun i => d - i) ?_ ?_ ?_ ?_ fun _ _ => rfl
    all_goals intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
  rw [h, ← sum_range_add_sum_Ico T (by omega : d / 2 + 1 ≤ d + 1)]
  split_ifs with hd
  · rw [show (d + 1) / 2 = d / 2 by have := Nat.even_iff.1 hd; omega, sum_range_succ]
    ring
  · rw [show (d + 1) / 2 = d / 2 + 1 by have := Nat.not_even_iff.1 hd; omega, add_zero]

/-- **The Dehn–Sommerville equations are a complete list of all linear relations between the face
numbers of simplicial polytopes** (B. Grünbaum; G. M. Ziegler, *Lectures on Polytopes*, p. 253). A
linear form `α` vanishes on the f-vectors `(f_(-1), …, f_(d-1))` of all simplicial polytopes of
dimension `d ≥ 1` if and only if it is a linear combination of the Dehn–Sommerville equations
`h_k = h_(d-k)` with `0 ≤ k < d / 2`, written in terms of the f-vector. -/
theorem forall_sum_mul_augFaceCount_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (α : Fin (d + 1) → R) :
    (∀ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P → IsSimplicial P →
        Convex.affineDim P = d → ∑ i, α i * ((boundaryComplex P).augFaceCount i : R) = 0) ↔
      α ∈ Submodule.span R
        (Set.range fun k : Fin ((d + 1) / 2) => dehnSommervilleRow R d k) := by
  set a : ℕ → R := fun i => if h : i < d + 1 then α ⟨i, h⟩ else 0 with ha
  have hα : ∀ f : ℕ → R, ∑ i : Fin (d + 1), α i * f i = ∑ i ∈ range (d + 1), a i * f i := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * f i) (d + 1)]
    refine sum_congr rfl fun i _ => ?_
    simp only [ha]
    rw [dite_eq_left i.2]
  constructor
  · intro h
    set β := dualCoeff d a with hβ
    -- the linear form vanishes on the h-vectors `min (j, k, d - k) + 1`
    have h1 : ∀ j, ∑ k ∈ range (d + 1), β k * ((min j (min k (d - k)) + 1 : ℕ) : R) = 0 := by
      intro j
      obtain ⟨P, hP, hs, hdim, hh⟩ := exists_hNumber_eq_min hd j
      have h2 := h P hP hs hdim
      rw [hα fun i => ((boundaryComplex P).augFaceCount i : R)] at h2
      rw [← h2, ← sum_mul_binomialTransform]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have h3 := congrArg (Int.cast (R := R)) (augFaceCount_eq_binomialTransform
        (K := boundaryComplex P) hi')
      rw [Int.cast_natCast] at h3
      rw [h3, binomialTransform, binomialTransform]
      push_cast
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [hh k (hk'.trans hi'), Int.cast_natCast]
      push_cast
      rfl
    have h2 : ∀ j, ∑ k ∈ Icc j (d - j), β k = 0 := by
      intro j
      rcases Nat.lt_or_ge d (2 * j) with hj | hj
      · rw [Icc_eq_empty (by omega), sum_empty]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h3 := h1 0
        rw [Nat.sub_zero, ← h3, range_eq_Ico]
        exact sum_congr (by ext; simp) fun k _ => by simp
      · have h3 : ∑ k ∈ range (d + 1), β k * (((min j (min k (d - k)) + 1 : ℕ) : R) -
            ((min (j - 1) (min k (d - k)) + 1 : ℕ) : R)) = 0 := by
          simp only [mul_sub, sum_sub_distrib]
          rw [h1, h1, sub_zero]
        rw [← h3]
        have hsub : Icc j (d - j) ⊆ range (d + 1) := fun k hk => by
          rw [mem_Icc] at hk
          exact mem_range.2 (by omega)
        refine Eq.trans ?_ (sum_subset hsub ?_)
        · refine sum_congr rfl fun k hk => ?_
          rw [mem_Icc] at hk
          rw [min_eq_left (by omega : j ≤ min k (d - k)),
            min_eq_left (by omega : j - 1 ≤ min k (d - k)), Nat.sub_add_cancel hj0]
          push_cast
          ring
        · intro k hk hk'
          rw [mem_range] at hk
          rw [mem_Icc] at hk'
          rw [min_eq_right (by omega : min k (d - k) ≤ j),
            min_eq_right (by omega : min k (d - k) ≤ j - 1), sub_self, mul_zero]
    have h3 : ∀ j, 2 * j < d → β j + β (d - j) = 0 := by
      intro j hj
      have h4 := h2 j
      rw [← add_sum_Ioc_eq_sum_Icc (by omega : j ≤ d - j),
        show Ioc j (d - j) = Icc (j + 1) (d - j) by ext; simp] at h4
      obtain ⟨m, hm⟩ : ∃ m, d - j = m + 1 := ⟨d - j - 1, by omega⟩
      have h5 := h2 (j + 1)
      rw [show d - (j + 1) = m by omega] at h5
      rw [hm, sum_Icc_succ_top (by omega), h5, zero_add] at h4
      rw [hm, h4]
    have h4 : Even d → β (d / 2) = 0 := by
      intro hd2
      have h5 := h2 (d / 2)
      rwa [show d - d / 2 = d / 2 by have := Nat.even_iff.1 hd2; omega, Icc_self,
        sum_singleton] at h5
    -- hence it is a combination of the differences `h_k - h_(d-k)`
    have h5 : α = ∑ k : Fin ((d + 1) / 2), β k • dehnSommervilleRow R d k := by
      have h6 : ∀ f : ℕ → R, ∑ i : Fin (d + 1), α i * f i =
          ∑ i : Fin (d + 1), (∑ k : Fin ((d + 1) / 2), β k • dehnSommervilleRow R d k) i * f i := by
        intro f
        have h7 : ∑ i ∈ range (d + 1), a i * f i = ∑ k ∈ range (d + 1),
            β k * binomialTransform d (-1) f k := by
          rw [← sum_mul_binomialTransform]
          exact sum_congr rfl fun i _ => by rw [binomialTransform_one_neg_one]
        have h8 : (if Even d then β (d / 2) * binomialTransform d (-1) f (d / 2) else 0) = 0 := by
          split_ifs with hd2
          · rw [h4 hd2, zero_mul]
          · rfl
        rw [hα, h7, sum_range_eq_pairs, h8, add_zero, ← Fin.sum_univ_eq_sum_range
          (fun i => β i * binomialTransform d (-1) f i +
            β (d - i) * binomialTransform d (-1) f (d - i)) ((d + 1) / 2)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        have hk := k.2
        simp only [mul_assoc]
        rw [← mul_sum, sum_dehnSommervilleRow_mul (by omega)]
        linear_combination binomialTransform d (-1) f (d - k) * h3 k (by omega)
      funext i
      have h9 := h6 fun j => if j = i then 1 else 0
      simpa [← Fin.ext_iff] using h9
    rw [h5]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro h P hP hs hdim
    refine Submodule.span_induction (p := fun (α : Fin (d + 1) → R) _ =>
      ∑ i : Fin (d + 1), α i * ((boundaryComplex P).augFaceCount i : R) = 0) ?_ (by simp) ?_ ?_ h
    · rintro _ ⟨k, rfl⟩
      have hk := k.2
      change ∑ i : Fin (d + 1), dehnSommervilleRow R d k i * _ = 0
      rw [sum_dehnSommervilleRow_mul (by omega) fun i => ((boundaryComplex P).augFaceCount i : R)]
      have hcast : ∀ m ≤ d, binomialTransform d (-1)
          (fun i => ((boundaryComplex P).augFaceCount i : R)) m =
            ((boundaryComplex P).hNumber d m : ℤ) := by
        intro m hm
        rw [hNumber_eq_binomialTransform hm, binomialTransform, binomialTransform]
        push_cast
        rfl
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [hcast _ (by omega), hcast _ (by omega),
        hNumber_sub_eq_boundaryComplex hP hs hdim (by omega), sub_self]
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hx, mul_zero]

end TopComb.Polytopes
