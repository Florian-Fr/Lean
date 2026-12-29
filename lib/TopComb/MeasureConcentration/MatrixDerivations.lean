module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Laplace operator on polynomials in the entries of a matrix

Let `p` be a polynomial in the entries of an `n × n` matrix `M`. For a matrix `X` the derivative of
`p (M exp (s X))` in `s` at the point `s = 0` is again a polynomial in the entries of `M`. This
defines a derivation of the ring of polynomials. For the skew-symmetric matrices
`E_ab = e_a e_bᵀ - e_b e_aᵀ` these derivations are the first derivatives on the rotation group, and
the sum of their squares is a multiple of the Laplace operator.

The commutators of the derivations are given by the commutators of the matrices. Hence the Laplace
operator commutes with the derivations. The square of the gradient satisfies an identity of Bochner
type, and the sum of the squares of the second derivatives is at least `n - 2` times the square of
the gradient. This lower bound comes only from the antisymmetric part of the second derivatives,
that is, from the commutators.

* `TopComb.matrixDeriv`: the derivation in the direction `X`.
* `TopComb.skewDeriv`: the derivation in the direction `E_ab`, with
  `TopComb.skewDeriv_comm_sub` for the commutators.
* `TopComb.matrixLaplace`, `TopComb.matrixGrad`: the Laplace operator and the product of gradients.
* `TopComb.skewDeriv_matrixLaplace`: the Laplace operator commutes with the derivations.
* `TopComb.matrixLaplace_matrixGrad`: the identity of Bochner type.
* `TopComb.sub_two_mul_le_sum_sq`: the lower bound for the second derivatives.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2001.
-/

@[expose] public section

open Finset MvPolynomial

namespace TopComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Derivations -/

/-- The derivation of the polynomials in the entries of a matrix `M` in the direction `M X`: the
derivative of `p (M exp (s X))` at `s = 0`. -/
noncomputable def matrixDeriv (A : Matrix ι ι ℝ) :
    Derivation ℝ (MvPolynomial (ι × ι) ℝ) (MvPolynomial (ι × ι) ℝ) :=
  mkDerivation ℝ fun p => ∑ k, C (A k p.2) * X (p.1, k)

omit [DecidableEq ι] in
theorem matrixDeriv_X (A : Matrix ι ι ℝ) (i j : ι) :
    matrixDeriv A (X (i, j)) = ∑ k, C (A k j) * X (i, k) :=
  mkDerivation_X _ _ _

/-- The skew-symmetric matrix with the entry `1` in the place `(a, b)` and `-1` in `(b, a)`. -/
def skewUnit (a b : ι) : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1

/-- The derivation in the direction of the skew-symmetric matrix `E_ab`. -/
noncomputable def skewDeriv (a b : ι) :
    Derivation ℝ (MvPolynomial (ι × ι) ℝ) (MvPolynomial (ι × ι) ℝ) :=
  matrixDeriv (skewUnit a b)

theorem skewDeriv_X (a b i j : ι) :
    skewDeriv a b (X (i, j)) =
      (if b = j then (1 : MvPolynomial (ι × ι) ℝ) else 0) * X (i, a) -
        (if a = j then (1 : MvPolynomial (ι × ι) ℝ) else 0) * X (i, b) := by
  rw [skewDeriv, matrixDeriv_X]
  simp only [skewUnit, Matrix.sub_apply, Matrix.single_apply, map_sub, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single a (fun k _ hk => by simp [hk.symm]) (by simp)]
    split_ifs <;> simp_all
  · rw [sum_eq_single b (fun k _ hk => by simp [hk.symm]) (by simp)]
    split_ifs <;> simp_all

theorem skewDeriv_swap (a b : ι) (p : MvPolynomial (ι × ι) ℝ) :
    skewDeriv a b p = -skewDeriv b a p := by
  have h : skewDeriv a b = -skewDeriv b a := by
    refine derivation_ext fun ⟨i, j⟩ => ?_
    rw [neg_apply, skewDeriv_X, skewDeriv_X]
    ring
  rw [h, neg_apply]

/-- The derivation in the direction of a skew-symmetric matrix is a combination of the
derivations `skewDeriv`. -/
theorem matrixDeriv_eq_sum {A : Matrix ι ι ℝ} (hA : A.transpose = -A)
    (p : MvPolynomial (ι × ι) ℝ) :
    matrixDeriv A p = ∑ a, ∑ b, C (A a b / 2) * skewDeriv a b p := by
  have hA' : ∀ a b, A b a = -A a b := fun a b => congrFun (congrFun hA a) b
  have h : matrixDeriv A = ∑ a, ∑ b, (C (A a b / 2) : MvPolynomial (ι × ι) ℝ) • skewDeriv a b := by
    refine derivation_ext fun ⟨i, j⟩ => ?_
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul, skewDeriv_X, matrixDeriv_X, mul_sub,
      sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true]
    rw [sum_comm (γ := ι) (f := fun a b => if a = j then _ else 0)]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hA' j k, ← sub_mul, ← map_sub]
    congr 2
    ring
  rw [h]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]

/-- The commutators of the derivations `skewDeriv`. -/
theorem skewDeriv_comm_sub (a b c d : ι) (p : MvPolynomial (ι × ι) ℝ) :
    skewDeriv a b (skewDeriv c d p) - skewDeriv c d (skewDeriv a b p) =
      (if b = c then skewDeriv a d p else 0) - (if a = c then skewDeriv b d p else 0) -
        (if b = d then skewDeriv a c p else 0) + (if a = d then skewDeriv b c p else 0) := by
  let e : ι → ι → MvPolynomial (ι × ι) ℝ := fun x y => if x = y then 1 else 0
  have he : ∀ x y, e x y = e y x := fun x y => by simp only [e, eq_comm]
  have hd : ∀ a b x y, skewDeriv a b (e x y) = 0 := fun a b x y => by
    simp only [e]
    split_ifs
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _
  have hX : ∀ a b i j, skewDeriv a b (X (i, j)) = e b j * X (i, a) - e a j * X (i, b) :=
    skewDeriv_X
  have h : ⁅skewDeriv a b, skewDeriv c d⁆ = e b c • skewDeriv a d - e a c • skewDeriv b d -
      e b d • skewDeriv a c + e a d • skewDeriv b c := by
    refine derivation_ext fun ⟨i, j⟩ => ?_
    simp only [Derivation.commutator_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul, hX, map_sub, Derivation.leibniz, hd, mul_zero, add_zero]
    rw [he c b, he d b, he c a, he d a]
    ring
  have h1 := congrArg (fun D => D p) h
  simp only [Derivation.commutator_apply, add_apply, sub_apply,
    smul_apply, smul_eq_mul, e, ite_mul, one_mul, zero_mul] at h1
  exact h1

/-! ### The Laplace operator -/

/-- The sum of the second derivatives in the directions `E_ab`, over all pairs `(a, b)`. -/
noncomputable def matrixLaplace : MvPolynomial (ι × ι) ℝ →ₗ[ℝ] MvPolynomial (ι × ι) ℝ :=
  ∑ a, ∑ b, (skewDeriv a b).toLinearMap ∘ₗ (skewDeriv a b).toLinearMap

theorem matrixLaplace_apply (p : MvPolynomial (ι × ι) ℝ) :
    matrixLaplace p = ∑ a, ∑ b, skewDeriv a b (skewDeriv a b p) := by
  simp [matrixLaplace]

/-- The sum of the products of the first derivatives in the directions `E_ab`, over all pairs
`(a, b)`. -/
noncomputable def matrixGrad (p q : MvPolynomial (ι × ι) ℝ) : MvPolynomial (ι × ι) ℝ :=
  ∑ a, ∑ b, skewDeriv a b p * skewDeriv a b q

/-- The Laplace operator commutes with the derivations. -/
theorem skewDeriv_matrixLaplace (c d : ι) (p : MvPolynomial (ι × ι) ℝ) :
    skewDeriv c d (matrixLaplace p) = matrixLaplace (skewDeriv c d p) := by
  rw [← sub_eq_zero, matrixLaplace_apply, matrixLaplace_apply, map_sum]
  have h : ∀ a b, skewDeriv c d (skewDeriv a b (skewDeriv a b p)) -
      skewDeriv a b (skewDeriv a b (skewDeriv c d p)) =
      -((skewDeriv a b (skewDeriv c d (skewDeriv a b p)) -
          skewDeriv c d (skewDeriv a b (skewDeriv a b p))) +
        skewDeriv a b (skewDeriv a b (skewDeriv c d p) - skewDeriv c d (skewDeriv a b p))) :=
    fun a b => by
      rw [map_sub]
      ring
  simp only [map_sum]
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib, h, skewDeriv_comm_sub, sum_neg_distrib, map_add, map_sub]
  rw [neg_eq_zero]
  have hite : ∀ (P : Prop) [Decidable P] (a b : ι) (q : MvPolynomial (ι × ι) ℝ),
      skewDeriv a b (if P then q else 0) = if P then skewDeriv a b q else 0 := fun P _ a b q => by
    split_ifs
    · rfl
    · exact map_zero _
  simp only [hite, sum_add_distrib, sum_sub_distrib]
  have h1 : ∀ (x : ι) (F : ι → ι → MvPolynomial (ι × ι) ℝ),
      ∑ a, ∑ b, (if a = x then F a b else 0) = ∑ b, F x b := fun x F => by
    rw [sum_comm]
    simp
  have h2 : ∀ (x : ι) (F : ι → ι → MvPolynomial (ι × ι) ℝ),
      ∑ a, ∑ b, (if b = x then F a b else 0) = ∑ a, F a x := fun x F => by simp
  rw [h2 c fun a b => skewDeriv a d (skewDeriv a b p),
    h1 c fun a b => skewDeriv b d (skewDeriv a b p),
    h2 d fun a b => skewDeriv a c (skewDeriv a b p),
    h1 d fun a b => skewDeriv b c (skewDeriv a b p),
    h2 c fun a b => skewDeriv a b (skewDeriv a d p),
    h1 c fun a b => skewDeriv a b (skewDeriv b d p),
    h2 d fun a b => skewDeriv a b (skewDeriv a c p),
    h1 d fun a b => skewDeriv a b (skewDeriv b c p)]
  have h3 : ∀ x y : ι, ∑ b, skewDeriv b x (skewDeriv y b p) =
      -∑ b, skewDeriv b x (skewDeriv b y p) := fun x y => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by rw [skewDeriv_swap y b, map_neg]
  have h4 : ∀ x y : ι, ∑ b, skewDeriv y b (skewDeriv b x p) =
      -∑ b, skewDeriv b y (skewDeriv b x p) := fun x y => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => skewDeriv_swap y b _
  rw [h3, h3, h4, h4]
  ring

/-- The product rule for the Laplace operator. -/
theorem matrixLaplace_mul (p q : MvPolynomial (ι × ι) ℝ) :
    matrixLaplace (p * q) =
      matrixLaplace p * q + 2 * matrixGrad p q + p * matrixLaplace q := by
  simp only [matrixLaplace_apply, matrixGrad, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- **An identity of Bochner type.** The Laplace operator of the square of the gradient is twice the
product of the gradients of `p` and of its Laplace operator, and twice the sum of the squares of the
second derivatives. -/
theorem matrixLaplace_matrixGrad (p : MvPolynomial (ι × ι) ℝ) :
    matrixLaplace (matrixGrad p p) = 2 * matrixGrad p (matrixLaplace p) +
      2 * ∑ c, ∑ d, ∑ a, ∑ b, skewDeriv a b (skewDeriv c d p) ^ 2 := by
  nth_rw 1 [matrixGrad]
  simp only [map_sum, matrixLaplace_mul]
  simp only [matrixGrad, skewDeriv_matrixLaplace, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [matrixLaplace_apply, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-! ### The lower bound for the second derivatives -/

/-- **The second derivatives and the gradient.** Let `v` be a skew-symmetric array, the first
derivatives of a function, and let `H` be the array of the second derivatives, whose antisymmetric
part is given by the commutators. Then the sum of the squares of `H` is at least `n - 2` times the
sum of the squares of `v`. -/
theorem sub_two_mul_le_sum_sq {v : ι → ι → ℝ} (hv : ∀ a b, v a b = -v b a)
    {H : ι → ι → ι → ι → ℝ}
    (hH : ∀ a b c d, H a b c d - H c d a b =
      (if b = c then v a d else 0) - (if a = c then v b d else 0) -
        (if b = d then v a c else 0) + (if a = d then v b c else 0)) :
    ((Fintype.card ι : ℝ) - 2) * ∑ a, ∑ b, v a b ^ 2 ≤ ∑ c, ∑ d, ∑ a, ∑ b, H a b c d ^ 2 := by
  have hdiag : ∀ a, v a a = 0 := fun a => by linarith [hv a a]
  -- the sum of the squares of the commutators
  have hS : ∑ c, ∑ d, ∑ a, ∑ b, (H a b c d - H c d a b) ^ 2 =
      4 * ((Fintype.card ι : ℝ) - 2) * ∑ a, ∑ b, v a b ^ 2 := by
    have h1 : ∀ a b c d, (H a b c d - H c d a b) ^ 2 =
        (if b = c then v a d ^ 2 else 0) + (if a = c then v b d ^ 2 else 0) +
          (if b = d then v a c ^ 2 else 0) + (if a = d then v b c ^ 2 else 0) -
          2 * (if a = c then if b = c then v a d ^ 2 else 0 else 0) -
          2 * (if a = d then if b = d then v a c ^ 2 else 0 else 0) -
          2 * (if c = d then if b = d then v a d ^ 2 else 0 else 0) -
          2 * (if c = d then if a = d then v b d ^ 2 else 0 else 0) := fun a b c d => by
      rw [hH]
      clear hv hH
      by_cases h1 : b = c <;> by_cases h2 : a = c <;> by_cases h3 : b = d <;>
        by_cases h4 : a = d <;> by_cases h5 : c = d <;> simp_all <;> ring
    have r1 : ∀ (x : ι) (F : ι → ι → ℝ),
        ∑ a, ∑ b, (if a = x then F a b else 0) = ∑ b, F x b := fun x F => by
      rw [sum_comm]
      simp
    have r2 : ∀ (x : ι) (F : ι → ι → ℝ),
        ∑ a, ∑ b, (if b = x then F a b else 0) = ∑ a, F a x := fun x F => by simp
    have r3 : ∀ (c d : ι) (F : ι → ι → ℝ), ∑ a, ∑ b, (if c = d then F a b else 0) =
        if c = d then ∑ a, ∑ b, F a b else 0 := fun c d F => by split_ifs <;> simp
    have h2 : ∀ c d, ∑ a, ∑ b, (H a b c d - H c d a b) ^ 2 =
        2 * ∑ a, v a d ^ 2 + 2 * ∑ a, v a c ^ 2 - 2 * v c d ^ 2 - 2 * v d c ^ 2 -
          4 * (if c = d then ∑ a, v a d ^ 2 else 0) := fun c d => by
      simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [r2 c fun a _ => v a d ^ 2, r1 c fun _ b => v b d ^ 2, r2 d fun a _ => v a c ^ 2,
        r1 d fun _ b => v b c ^ 2, r1 c fun a b => if b = c then v a d ^ 2 else 0,
        r1 d fun a b => if b = d then v a c ^ 2 else 0,
        r3 c d fun a b => if b = d then v a d ^ 2 else 0,
        r3 c d fun a b => if a = d then v b d ^ 2 else 0, r2 d fun a _ => v a d ^ 2,
        r1 d fun _ b => v b d ^ 2]
      simp only [sum_ite_eq', mem_univ, ite_true]
      ring
    have hs : ∑ c, ∑ d, v d c ^ 2 = ∑ c, ∑ d, v c d ^ 2 := sum_comm
    simp only [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, nsmul_eq_mul, hs]
    ring
  have hswap : ∑ c, ∑ d, ∑ a, ∑ b, H c d a b ^ 2 = ∑ c, ∑ d, ∑ a, ∑ b, H a b c d ^ 2 := by
    have h1 : ∀ F : ι → ι → ι → ι → ℝ, ∑ c, ∑ d, ∑ a, ∑ b, F a b c d =
        ∑ p : ι × ι, ∑ q : ι × ι, F q.1 q.2 p.1 p.2 := fun F => by
      simp only [Fintype.sum_prod_type]
    rw [h1 fun a b c d => H c d a b ^ 2, h1 fun a b c d => H a b c d ^ 2, sum_comm]
  have hle : ∑ c, ∑ d, ∑ a, ∑ b, (H a b c d - H c d a b) ^ 2 ≤
      ∑ c, ∑ d, ∑ a, ∑ b, (2 * H a b c d ^ 2 + 2 * H c d a b ^ 2) :=
    sum_le_sum fun c _ => sum_le_sum fun d _ => sum_le_sum fun a _ => sum_le_sum fun b _ => by
      nlinarith [sq_nonneg (H a b c d + H c d a b)]
  simp only [sum_add_distrib, ← mul_sum] at hle
  rw [hswap, hS] at hle
  linarith

end TopComb
