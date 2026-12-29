module

public import TopComb.Index.Products.Ideal
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# The ideal of a product of projective spaces

Criteria for polynomials outside the ideal `(x₁ⁿ, …, x_sⁿ)` of `K[x₁, …, x_s]`, the kernel of
`H^*(BT; K) → H^*((ℂP^{n-1})ˢ; K)`, and the product
`∏_i x_i · ∏_{i<j} (x_i² - x_j²)`, which is up to a factor the product of the weights of the
equations that cut the Stiefel manifold `V_{2s}(ℝⁿ)` out of `(S^{2n-1})ˢ`.

* `SymRestr.not_mem_powIdeal_iff`: a polynomial lies outside the ideal if and only if it has a
  nonzero coefficient at an exponent `a` with `a_j < n` for all `j`;
* `SymRestr.not_mem_powIdeal_of_degreeOf_lt`: a nonzero polynomial of degree less than `n` in every
  variable lies outside the ideal;
* `SymRestr.mul_stiefelProd_not_mem_of_degreeOf_le`: the case of a product with `stiefelProd` and a
  polynomial of degree at most `n - 2s` in every variable;
* `SymRestr.mul_stiefelProd_not_mem`: the same for a nonzero polynomial whose monomials `x^a`
  satisfy `a_j + 2j ≤ n` for `j = 1, …, s`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace SymRestr

section General

variable {σ R : Type*} [CommRing R]

/-- The ideal `(x_jⁿ)_j` of the polynomial ring. -/
abbrev powIdeal (σ R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range fun j ↦ X j ^ n)

/-- A polynomial lies outside `(x_jⁿ)_j` if and only if it has a nonzero coefficient at an exponent
`a` with `a_j < n` for all `j`. -/
theorem not_mem_powIdeal_iff (n : ℕ) (P : MvPolynomial σ R) :
    P ∉ powIdeal σ R n ↔ ∃ a : σ →₀ ℕ, (∀ j, a j < n) ∧ P.coeff a ≠ 0 := by
  have hr : (Set.range fun j ↦ (X j : MvPolynomial σ R) ^ n) =
      (fun s ↦ monomial s (1 : R)) '' Set.range fun j ↦ Finsupp.single j n := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j ↦ X_pow_eq_monomial)
  rw [powIdeal, hr, mem_ideal_span_monomial_image]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, not_forall, not_exists,
    not_le, mem_support_iff, exists_prop]
  exact exists_congr fun a ↦ and_comm

/-- A factor of a polynomial outside an ideal lies outside the ideal. -/
theorem left_not_mem_of_mul_not_mem {A : Type*} [CommRing A] {I : Ideal A} {P Q : A}
    (h : P * Q ∉ I) : P ∉ I := fun hP ↦ h (I.mul_mem_right Q hP)

/-- A nonzero polynomial of degree less than `n` in every variable lies outside `(x_jⁿ)_j`. -/
theorem not_mem_powIdeal_of_degreeOf_lt {n : ℕ} {P : MvPolynomial σ R} (hP : P ≠ 0)
    (h : ∀ j, P.degreeOf j < n) : P ∉ powIdeal σ R n := by
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hP
  exact (not_mem_powIdeal_iff n P).2
    ⟨a, fun j ↦ (monomial_le_degreeOf j (mem_support_iff.2 ha)).trans_lt (h j), ha⟩

end General

section Stiefel

/-- The lexicographic monomial order on `x₁, …, x_s` in which `x_s` is the largest variable. -/
def lastLex (s : ℕ) : MonomialOrder (Fin s) := @MonomialOrder.lex (Fin s)ᵒᵈ _ _

variable (s : ℕ) (R : Type*) [CommRing R]

/-- The product `∏_i x_i · ∏_{i<j} (x_i² - x_j²)`. -/
def stiefelProd : MvPolynomial (Fin s) R :=
  (∏ i, X i) * ∏ i, ∏ j ∈ Ioi i, (X i ^ 2 - X j ^ 2)

variable [IsDomain R] {s}

theorem degree_sq_sub_sq {i j : Fin s} (h : i < j) :
    (lastLex s).degree (X i ^ 2 - X j ^ 2 : MvPolynomial (Fin s) R) = Finsupp.single j 2 := by
  have hd (i : Fin s) : (lastLex s).degree (X i ^ 2 : MvPolynomial (Fin s) R) =
      Finsupp.single i 2 := by
    rw [MonomialOrder.degree_pow, MonomialOrder.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← MonomialOrder.degree_neg, neg_sub, MonomialOrder.degree_sub_of_lt, hd]
  rw [hd, hd, ← mul_one 2, ← smul_eq_mul, ← Finsupp.smul_single, ← Finsupp.smul_single, map_nsmul,
    map_nsmul]
  exact nsmul_lt_nsmul_right two_ne_zero (Finsupp.Lex.single_lt_iff (α := (Fin s)ᵒᵈ).2 h)

theorem sq_sub_sq_ne_zero {i j : Fin s} (h : i < j) :
    (X i ^ 2 - X j ^ 2 : MvPolynomial (Fin s) R) ≠ 0 := fun h0 ↦ by
  have := degree_sq_sub_sq R h
  rw [h0, MonomialOrder.degree_zero] at this
  simpa using congrArg (· j) this

variable (s) in
theorem stiefelProd_ne_zero : stiefelProd s R ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ ↦ X_ne_zero i)
    (prod_ne_zero_iff.2 fun _ _ ↦ prod_ne_zero_iff.2 fun _ hj ↦ sq_sub_sq_ne_zero R (mem_Ioi.1 hj))

/-- The leading monomial of `∏_i x_i · ∏_{i<j} (x_i² - x_j²)` is `x₁ x₂³ ⋯ x_s^{2s-1}`. -/
theorem degree_stiefelProd (k : Fin s) : (lastLex s).degree (stiefelProd s R) k = 2 * k + 1 := by
  have h₂ (i : Fin s) := (lastLex s).degree_prod (R := R) (s := Ioi i)
    (P := fun j ↦ X i ^ 2 - X j ^ 2) fun j hj ↦ sq_sub_sq_ne_zero R (mem_Ioi.1 hj)
  have h₀ := stiefelProd_ne_zero s R
  rw [stiefelProd] at h₀ ⊢
  rw [MonomialOrder.degree_mul' h₀, MonomialOrder.degree_prod fun i _ ↦ X_ne_zero i,
    MonomialOrder.degree_prod fun i _ ↦ prod_ne_zero_iff.2 fun j hj ↦
      sq_sub_sq_ne_zero R (mem_Ioi.1 hj)]
  simp_rw [h₂, MonomialOrder.degree_X]
  have h₃ (i : Fin s) : ∑ j ∈ Ioi i, (lastLex s).degree (X i ^ 2 - X j ^ 2 : MvPolynomial _ R) =
      ∑ j ∈ Ioi i, Finsupp.single j 2 :=
    sum_congr rfl fun j hj ↦ degree_sq_sub_sq R (mem_Ioi.1 hj)
  simp_rw [h₃, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [sum_ite_eq', mem_univ, ite_true, mem_Ioi, ← sum_filter, sum_const, smul_eq_mul]
  rw [add_comm, mul_comm, ← Fin.card_Iio k]
  congr
  ext i
  simp

variable {R}

/-- **Products with the Stiefel factor.** Let `P ≠ 0` be a polynomial all of whose monomials `x^a`
satisfy `a_j + 2j ≤ n` for `j = 1, …, s` (the variables are numbered from `0` in Lean). Then
`P · ∏_i x_i · ∏_{i<j} (x_i² - x_j²)` is not in the ideal `(x₁ⁿ, …, x_sⁿ)`. -/
theorem mul_stiefelProd_not_mem {n : ℕ} {P : MvPolynomial (Fin s) R} (hP : P ≠ 0)
    (h : ∀ a ∈ P.support, ∀ j, a j + 2 * (j + 1) ≤ n) :
    P * stiefelProd s R ∉ Ideal.span (Set.range fun j ↦ X j ^ n) := by
  have h₀ := mul_ne_zero hP (stiefelProd_ne_zero s R)
  refine (not_mem_powIdeal_iff n _).2 ⟨(lastLex s).degree (P * stiefelProd s R), fun j ↦ ?_,
    (lastLex s).coeff_degree_ne_zero_iff.2 h₀⟩
  rw [MonomialOrder.degree_mul' h₀, Finsupp.add_apply, degree_stiefelProd]
  have := h _ ((lastLex s).degree_mem_support hP) j
  omega

/-- If `P ≠ 0` has degree at most `n - 2s` in every variable, then
`P · ∏_i x_i · ∏_{i<j} (x_i² - x_j²)` is not in the ideal `(x₁ⁿ, …, x_sⁿ)`. -/
theorem mul_stiefelProd_not_mem_of_degreeOf_le {n : ℕ} {P : MvPolynomial (Fin s) R} (hP : P ≠ 0)
    (h : ∀ j, P.degreeOf j + 2 * s ≤ n) :
    P * stiefelProd s R ∉ Ideal.span (Set.range fun j ↦ X j ^ n) :=
  mul_stiefelProd_not_mem hP fun a ha j ↦ by
    have h₁ := monomial_le_degreeOf j ha
    have h₂ := h j
    have h₃ := j.isLt
    omega

end Stiefel

end SymRestr
