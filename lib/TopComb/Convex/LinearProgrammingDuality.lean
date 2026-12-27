module

public import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Duality of linear programming

Let `A` be an `m × n` matrix over a linearly ordered field `K`, and let `b` and `c` be vectors. The
linear program `min {c x | x ≥ 0, A x ≥ b}` has the dual program `max {y b | y ≥ 0, y A ≤ c}`. If
both programs have feasible points, then both optima are attained and they are equal. Since `K` can
be the field of the rational numbers, a program with rational data has rational optimal solutions.

* `TopComb.LinearProgram.primal`, `TopComb.LinearProgram.dual`: the sets of feasible points.
* `TopComb.LinearProgram.dotProduct_le_dotProduct`: weak duality.
* `TopComb.LinearProgram.exists_dotProduct_eq`: feasible points of both programs with the same
  value.
* `TopComb.LinearProgram.exists_isLeast_isGreatest`: **the duality theorem**.

## The proof

By weak duality it is enough to find `x, y ≥ 0` with `A x ≥ b`, `y A ≤ c` and `c x ≤ y b`. By the
Farkas lemma this system has a solution if for all `u, v ≥ 0` and every number `t ≥ 0` with
`u A ≤ t c` and `A v ≥ t b` the inequality `u b ≤ c v` holds. For `t > 0` this is weak duality for
`v / t` and `u / t`. For `t = 0` it follows from `u b ≤ u A x ≤ 0 ≤ y A v ≤ c v`, where `x` and `y`
are feasible points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Proposition 10.1.2.
-/

@[expose] public section

open Matrix

namespace TopComb.LinearProgram

variable {K m n : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m] [Fintype n]
  {A : Matrix m n K} {b : m → K} {c : n → K}

/-- The feasible points of the linear program `min {c x | x ≥ 0, A x ≥ b}`. -/
def primal (A : Matrix m n K) (b : m → K) : Set (n → K) := {x | 0 ≤ x ∧ b ≤ A *ᵥ x}

/-- The feasible points of the dual program `max {y b | y ≥ 0, y A ≤ c}`. -/
def dual (A : Matrix m n K) (c : n → K) : Set (m → K) := {y | 0 ≤ y ∧ y ᵥ* A ≤ c}

/-- **Weak duality**: `y b ≤ c x` for all feasible points `x` of the program and `y` of the dual
program. -/
theorem dotProduct_le_dotProduct {x : n → K} {y : m → K} (hx : x ∈ primal A b)
    (hy : y ∈ dual A c) : y ⬝ᵥ b ≤ c ⬝ᵥ x :=
  calc y ⬝ᵥ b ≤ y ⬝ᵥ A *ᵥ x := dotProduct_le_dotProduct_of_nonneg_left hx.2 hy.1
    _ = y ᵥ* A ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ ≤ c ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hy.2 hx.1

/-- If both programs have feasible points, then there are feasible points with the same value. -/
theorem exists_dotProduct_eq (hP : (primal A b).Nonempty) (hD : (dual A c).Nonempty) :
    ∃ x ∈ primal A b, ∃ y ∈ dual A c, c ⬝ᵥ x = y ⬝ᵥ b := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y₀, hy₀⟩ := hD
  -- the system `A x ≥ b`, `y A ≤ c`, `c x ≤ y b` for the vector `z = (x, y)`
  let M : Matrix (m ⊕ (n ⊕ Unit)) (n ⊕ m) K :=
    Matrix.fromRows (Matrix.fromCols (-A) 0)
      (Matrix.fromRows (Matrix.fromCols 0 Aᵀ) (Matrix.of fun _ => Sum.elim c (-b)))
  let r : m ⊕ (n ⊕ Unit) → K := Sum.elim (-b) (Sum.elim c 0)
  have key : ∃ z : n ⊕ m → K, 0 ≤ z ∧ M *ᵥ z ≤ r := by
    rw [M.exists_nonneg_mulVec_le_iff_vecMul r]
    intro w hw hwM
    obtain ⟨u, w', rfl⟩ : ∃ u w', w = Sum.elim u w' :=
      ⟨w ∘ Sum.inl, w ∘ Sum.inr, (Sum.elim_comp_inl_inr w).symm⟩
    obtain ⟨v, t, rfl⟩ : ∃ v, ∃ t : Unit → K, w' = Sum.elim v t :=
      ⟨w' ∘ Sum.inl, w' ∘ Sum.inr, (Sum.elim_comp_inl_inr w').symm⟩
    have hu : 0 ≤ u := fun i => hw (Sum.inl i)
    have hv : 0 ≤ v := fun j => hw (Sum.inr (Sum.inl j))
    have ht : 0 ≤ t () := hw (Sum.inr (Sum.inr ()))
    have h1 : u ᵥ* A ≤ t () • c := fun j => by
      have h := hwM (Sum.inl j)
      simp only [M, vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl, Matrix.neg_apply,
        Matrix.zero_apply, of_apply, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at h
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact le_neg_add_iff_le.1 h
    have h2 : t () • b ≤ A *ᵥ v := fun i => by
      have h := hwM (Sum.inr i)
      simp only [M, vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inr, transpose_apply,
        Matrix.zero_apply, of_apply, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Pi.neg_apply] at h
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (A i _)]
      linarith
    have h3 : u ⬝ᵥ b ≤ c ⬝ᵥ v := by
      rcases ht.eq_or_lt with h0 | h0
      · rw [← h0, zero_smul] at h1 h2
        have h4 : u ⬝ᵥ b ≤ u ᵥ* A ⬝ᵥ x₀ :=
          (dotProduct_le_dotProduct_of_nonneg_left hx₀.2 hu).trans_eq (dotProduct_mulVec _ _ _)
        have h5 : u ᵥ* A ⬝ᵥ x₀ ≤ 0 ⬝ᵥ x₀ := dotProduct_le_dotProduct_of_nonneg_right h1 hx₀.1
        have h6 : y₀ ⬝ᵥ 0 ≤ y₀ ᵥ* A ⬝ᵥ v :=
          (dotProduct_le_dotProduct_of_nonneg_left h2 hy₀.1).trans_eq (dotProduct_mulVec _ _ _)
        have h7 : y₀ ᵥ* A ⬝ᵥ v ≤ c ⬝ᵥ v := dotProduct_le_dotProduct_of_nonneg_right hy₀.2 hv
        rw [zero_dotProduct] at h5
        rw [dotProduct_zero] at h6
        linarith
      · have h4 : t () * (u ⬝ᵥ b) ≤ t () * (c ⬝ᵥ v) :=
          calc t () * (u ⬝ᵥ b) = u ⬝ᵥ t () • b := by rw [dotProduct_smul, smul_eq_mul]
            _ ≤ u ⬝ᵥ A *ᵥ v := dotProduct_le_dotProduct_of_nonneg_left h2 hu
            _ = u ᵥ* A ⬝ᵥ v := dotProduct_mulVec _ _ _
            _ ≤ (t () • c) ⬝ᵥ v := dotProduct_le_dotProduct_of_nonneg_right h1 hv
            _ = t () * (c ⬝ᵥ v) := by rw [smul_dotProduct, smul_eq_mul]
        exact le_of_mul_le_mul_left h4 h0
    have h4 : Sum.elim u (Sum.elim v t) ⬝ᵥ r = c ⬝ᵥ v - u ⬝ᵥ b := by
      simp only [r, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_zero, add_zero]
      rw [dotProduct_comm v c]
      ring
    rw [h4]
    exact sub_nonneg.2 h3
  obtain ⟨z, hz, hzM⟩ := key
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Sum.elim x y :=
    ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
  have hx : x ∈ primal A b := by
    refine ⟨fun j => hz (Sum.inl j), fun i => ?_⟩
    have h := hzM (Sum.inl i)
    simp only [M, r, fromRows_mulVec, fromCols_mulVec_sumElim, zero_mulVec, add_zero, neg_mulVec,
      Sum.elim_inl, Pi.neg_apply] at h
    exact neg_le_neg_iff.1 h
  have hy : y ∈ dual A c := by
    refine ⟨fun i => hz (Sum.inr i), fun j => ?_⟩
    have h := hzM (Sum.inr (Sum.inl j))
    simp only [M, r, fromRows_mulVec, fromCols_mulVec_sumElim, zero_mulVec, zero_add,
      Sum.elim_inl, Sum.elim_inr, mulVec_transpose] at h
    exact h
  refine ⟨x, hx, y, hy, le_antisymm ?_ (dotProduct_le_dotProduct hx hy)⟩
  have h : Sum.elim c (-b) ⬝ᵥ Sum.elim x y ≤ 0 := hzM (Sum.inr (Sum.inr ()))
  rw [sumElim_dotProduct_sumElim, neg_dotProduct, dotProduct_comm b y] at h
  linarith

/-- **Duality of linear programming** (J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 10.1.2), over every linearly ordered field. If the sets of feasible points `P` of the
program `min {c x | x ≥ 0, A x ≥ b}` and `D` of the program `max {y b | y ≥ 0, y A ≤ c}` are
nonempty, then the minimum and the maximum are attained and they are equal. -/
theorem exists_isLeast_isGreatest (hP : (primal A b).Nonempty) (hD : (dual A c).Nonempty) :
    ∃ v, IsLeast ((c ⬝ᵥ ·) '' primal A b) v ∧ IsGreatest ((· ⬝ᵥ b) '' dual A c) v := by
  obtain ⟨x, hx, y, hy, h⟩ := exists_dotProduct_eq hP hD
  refine ⟨c ⬝ᵥ x, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨y, hy, h.symm⟩, ?_⟩
  · rintro _ ⟨x', hx', rfl⟩
    exact h.trans_le (dotProduct_le_dotProduct hx' hy)
  · rintro _ ⟨y', hy', rfl⟩
    exact dotProduct_le_dotProduct hx hy'

end TopComb.LinearProgram
