module

public import TopComb.ProjectiveCohomologyBorel.ProjectiveClasses
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The equivariant cohomology ring as a quotient of a polynomial ring

Let `G` be a topological group, `X` a `G`-space, `k` a commutative ring and `y ∈ H²(X_G; k)` a class
whose restriction to the fibre `X` is a projective class of height `n`. Then there are classes
`aᵢ ∈ H^{2(n + 1 - i)}(BG; k)`, `i ≤ n`, such that `yⁿ⁺¹ = ∑ p^*(aᵢ) yⁱ`, and

`H*(X_G; k) ≅ H*(BG; k)[T]/(Tⁿ⁺¹ - ∑ aᵢ Tⁱ)`

as rings, `T ↦ y` (`TopComb.JoinBorel.exists_ker_evalHom_eq_span`).

The ring `H*(BG; k)` is commutative up to sign; the class `y` and the coefficients `aᵢ` have even
degree and are central. The algebraic part is `TopComb.eval₂RingHom'_eq_zero_iff_of_monic`.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat Module Polynomial
open scoped DirectSum

namespace TopComb

/-! ### Quotients by a central monic polynomial -/

section Algebra

variable {R S : Type*} [Ring R] [Ring S] (g : R →+* S) (y : S) (hy : ∀ a, Commute (g a) y) {n : ℕ}

/-- The value of a polynomial of degree less than `m` at `y`. -/
theorem eval₂_eq_sum_fin {Q : R[X]} {m : ℕ} (hQ : Q.degree < m) :
    Q.eval₂ g y = ∑ i : Fin m, g (Q.coeff i) * y ^ (i : ℕ) := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_fin (fun i a ↦ g a * y ^ i)
    (fun i ↦ by rw [map_zero, zero_mul]) hQ]

/-- Let `P` be a central monic polynomial of degree `m` with `P(y) = 0`, and let the powers
`1, y, …, y^{m - 1}` be linearly independent over `R`. Then `Q(y) = 0` if and only if `Q` is a
multiple of `P`. -/
theorem eval₂RingHom'_eq_zero_iff_of_monic {P : R[X]} {m : ℕ} (hP : P.Monic) (hm : P.degree ≤ m)
    (hc : ∀ Q, Commute P Q) (h₀ : P.eval₂ g y = 0)
    (hli : ∀ c : Fin m → R, ∑ i, g (c i) * y ^ (i : ℕ) = 0 → c = 0) (Q : R[X]) :
    eval₂RingHom' g y hy Q = 0 ↔ Q ∈ Ideal.span {P} := by
  have hφ : eval₂RingHom' g y hy P = 0 := h₀
  rw [Ideal.mem_span_singleton']
  constructor
  · intro hQ
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨Q /ₘ P, ?_⟩
    have h₁ := modByMonic_add_div Q P
    have h₂ : eval₂RingHom' g y hy (Q %ₘ P) = 0 := by
      rw [← h₁, map_add, map_mul, hφ, zero_mul, add_zero] at hQ
      exact hQ
    have h₃ : (Q %ₘ P).degree < m := (degree_modByMonic_lt Q hP).trans_le hm
    have h₄ := hli (fun i ↦ (Q %ₘ P).coeff i) ((eval₂_eq_sum_fin g y h₃).symm.trans h₂)
    have h₅ : Q %ₘ P = 0 := by
      ext i
      rcases lt_or_ge i m with hi | hi
      · exact congrFun h₄ ⟨i, hi⟩
      · exact coeff_eq_zero_of_degree_lt (h₃.trans_le (by exact_mod_cast hi))
    rw [← (hc _).eq]
    rwa [h₅, zero_add] at h₁
  · rintro ⟨T, rfl⟩
    rw [map_mul, hφ, mul_zero]

end Algebra

/-! ### Components of products -/

universe w

variable {K : Type w} [CommRing K] {X : TopCat.{w}}

/-- The components of a product with a homogeneous class. -/
theorem mul_cohomologyOf_apply {p q m : ℕ} (h : p + q = m) (x : CohomologyRing K X)
    (b : CohomologyGroup K X q) : (x * cohomologyOf q b) m = cohomologyCup h (x p) b := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add x x' hx hx' =>
    rw [add_mul, DirectSum.add_apply, hx, hx', DirectSum.add_apply, map_add, LinearMap.add_apply]
  | of p' a =>
    change (cohomologyOf p' a * cohomologyOf q b) m = cohomologyCup h (cohomologyOf p' a p) b
    by_cases hp : p' = p
    · subst hp
      rw [cohomologyOf_mul h]
      refine (DirectSum.of_eq_same _ _).trans ?_
      exact congrArg (fun z ↦ cohomologyCup h z b) (DirectSum.of_eq_same _ _).symm
    · rw [cohomologyOf_mul rfl]
      refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      have h₁ : cohomologyOf p' a p = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm hp)
      rw [h₁, map_zero, LinearMap.zero_apply]

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]

/-- The ring homomorphism `H*(BG; k)[T] → H*(X_G; k)` with `T ↦ y`, for `y ∈ H²(X_G; k)`. -/
def evalHom (y : CohomologyGroup k (of (Space G X)) 2) :
    (CohomologyRing k (of (MilnorJoin.Base G)))[X] →+* CohomologyRing k (of (Space G X)) :=
  eval₂RingHom' (cohomologyRingMap (projHom G X)).toRingHom (cohomologyOf 2 y)
    fun _ ↦ commute_of_even even_two y _

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem evalHom_C (y : CohomologyGroup k (of (Space G X)) 2) (a) :
    evalHom y (C a) = cohomologyRingMap (projHom G X) a :=
  eval₂_C _ _

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem evalHom_X (y : CohomologyGroup k (of (Space G X)) 2) :
    evalHom y Polynomial.X = cohomologyOf 2 y :=
  eval₂_X _ _

/-- The polynomial `Tⁿ⁺¹ - ∑ aᵢ Tⁱ` over `H*(BG; k)` for classes `aᵢ ∈ H^{2(n + 1 - i)}(BG; k)`. -/
def relationPolynomial {n : ℕ}
    (a : ∀ i : Fin (n + 1), CohomologyGroup k (of (MilnorJoin.Base G)) (2 * (n + 1 - i))) :
    (CohomologyRing k (of (MilnorJoin.Base G)))[X] :=
  Polynomial.X ^ (n + 1) - ∑ i : Fin (n + 1), C (cohomologyOf _ (a i)) * Polynomial.X ^ (i : ℕ)

section Polynomial

variable {n : ℕ}
  (a : ∀ i : Fin (n + 1), CohomologyGroup k (of (MilnorJoin.Base G)) (2 * (n + 1 - i)))

omit [IsTopologicalGroup G]

theorem degree_sum_lt : (∑ i : Fin (n + 1), C (cohomologyOf _ (a i)) *
    (Polynomial.X : (CohomologyRing k (of (MilnorJoin.Base G)))[X]) ^ (i : ℕ)).degree <
      ((n + 1 : ℕ) : WithBot ℕ) :=
  degree_sum_fin_lt fun i ↦ cohomologyOf _ (a i)

theorem monic_relationPolynomial : (relationPolynomial a).Monic := by
  rw [relationPolynomial, sub_eq_add_neg]
  exact monic_X_pow_add (by rw [degree_neg]; exact degree_sum_lt a)

theorem degree_relationPolynomial_le : (relationPolynomial a).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
  (degree_sub_le _ _).trans (max_le (degree_X_pow_le _) (degree_sum_lt a).le)

/-- The relation is a central polynomial. -/
theorem commute_relationPolynomial (Q : (CohomologyRing k (of (MilnorJoin.Base G)))[X]) :
    Commute (relationPolynomial a) Q := by
  refine (((commute_X Q).symm.pow_right _).sub_right (Commute.sum_right _ _ _ fun i _ ↦ ?_)).symm
  refine Commute.mul_right ?_ ((commute_X Q).symm.pow_right _)
  refine AddMonoidAlgebra.coeff_injective (DFunLike.ext _ _ fun m ↦ ?_)
  rw [coeff_mul_C, coeff_C_mul]
  exact (commute_of_even (even_two_mul _) (a i) (Q.coeff m)).eq

end Polynomial

/-- **The equivariant cohomology ring as a quotient of a polynomial ring.** Let `y ∈ H²(X_G; k)`
restrict to a projective class of height `n` on the fibre `X`. There are classes
`aᵢ ∈ H^{2(n + 1 - i)}(BG; k)`, `i ≤ n`, with `yⁿ⁺¹ = ∑ p^*(aᵢ) yⁱ`; the homomorphism
`H*(BG; k)[T] → H*(X_G; k)`, `T ↦ y`, is surjective, and its kernel is the ideal generated by the
central monic polynomial `Tⁿ⁺¹ - ∑ aᵢ Tⁱ`. -/
theorem exists_ker_evalHom_eq_span {n : ℕ} {e : MilnorJoin G}
    {y : CohomologyGroup k (of (Space G X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl G X e) 2 y)) :
    Function.Surjective (evalHom y) ∧
      ∃ a : ∀ i : Fin (n + 1), CohomologyGroup k (of (MilnorJoin.Base G)) (2 * (n + 1 - i)),
        cohomologyOf 2 y ^ (n + 1) = ∑ i : Fin (n + 1),
          cohomologyRingMap (projHom G X) (cohomologyOf _ (a i)) * cohomologyOf 2 y ^ (i : ℕ) ∧
        RingHom.ker (evalHom y) = Ideal.span {relationPolynomial a} := by
  let _ := ringModule G X k
  obtain ⟨b, hb⟩ := exists_basis_powers hy
  have hsmul (r : CohomologyRing k (of (MilnorJoin.Base G))) (i : Fin (n + 1)) :
      r • b i = cohomologyRingMap (projHom G X) r * cohomologyOf 2 y ^ (i : ℕ) := by
    rw [hb]
    rfl
  constructor
  · intro w
    refine ⟨∑ i, C (b.repr w i) * Polynomial.X ^ (i : ℕ), ?_⟩
    refine Eq.trans ?_ (b.sum_repr w)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, evalHom_C, evalHom_X, hsmul]
  · let r := b.repr (cohomologyOf 2 y ^ (n + 1))
    let a (i : Fin (n + 1)) : CohomologyGroup k (of (MilnorJoin.Base G)) (2 * (n + 1 - i)) :=
      r i (2 * (n + 1 - i))
    have h₁ : cohomologyOf 2 y ^ (n + 1) = ∑ i : Fin (n + 1),
        cohomologyRingMap (projHom G X) (cohomologyOf _ (a i)) * cohomologyOf 2 y ^ (i : ℕ) := by
      have h₂ : cohomologyOf 2 y ^ (n + 1) = ∑ i : Fin (n + 1),
          cohomologyRingMap (projHom G X) (r i) * cohomologyOf 2 y ^ (i : ℕ) :=
        (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ ↦ hsmul _ i)
      have hdeg (i : Fin (n + 1)) : 2 * (n + 1 - (i : ℕ)) + 2 * (i : ℕ) = 2 * (n + 1) := by omega
      have h₃ := congrArg (fun z : CohomologyRing k (of (Space G X)) ↦ z (2 * (n + 1))) h₂
      have h₄ : cohomologyPower y (n + 1) = ∑ i : Fin (n + 1), cohomologyCup (hdeg i)
          (cohomologyMap (projHom G X) _ (a i)) (cohomologyPower y i) := by
        refine Eq.trans ?_ (h₃.trans ?_)
        · rw [← cohomologyOf_power]
          exact (DirectSum.of_eq_same _ _).symm
        · refine (DirectSum.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [← cohomologyOf_power, mul_cohomologyOf_apply (hdeg i), cohomologyRingMap_apply]
      rw [← cohomologyOf_power, h₄, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cohomologyRingMap_of, ← cohomologyOf_power, cohomologyOf_mul (hdeg i)]
    refine ⟨a, h₁, Ideal.ext fun Q ↦ ?_⟩
    refine eval₂RingHom'_eq_zero_iff_of_monic _ _ _ (monic_relationPolynomial a)
      (degree_relationPolynomial_le a) (commute_relationPolynomial a) ?_ (fun c hc ↦ ?_) Q
    · change evalHom y (relationPolynomial a) = 0
      rw [relationPolynomial, map_sub, map_pow, evalHom_X, h₁, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, evalHom_C, evalHom_X]
    · refine funext fun i ↦ Fintype.linearIndependent_iff.1 b.linearIndependent c ?_ i
      exact (Finset.sum_congr rfl fun i _ ↦ hsmul (c i) i).trans hc

end JoinBorel

end TopComb
