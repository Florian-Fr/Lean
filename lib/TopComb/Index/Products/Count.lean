module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import TopComb.Combinatorics.Binary

@[expose] public section

/-!
# Choice functions and the coefficients of products of linear forms

For characters `χ : Fin N → Finset (Fin k)` and exponents `h : Fin k → ℕ`, `choiceCount h χ` is
the number of choice functions `c : Fin N → Fin k` with `c j ∈ χ j` for every `j` that take every
value `i` exactly `h i` times. It is the coefficient of `u₀^{h₀} ⋯ u_{k-1}^{h_{k-1}}` in the
product `∏ⱼ ∑_{i ∈ χ j} uᵢ` (`choiceCount_eq_coeff`), and it decides the parity condition of the
Borsuk–Ulam theorem for products of spheres (`Index/Products/Basic.lean`).

* `prod_sum_eq_choiceCount_smul`: in a commutative semiring, if `xᵢ^{hᵢ+1} = 0` for every `i`
  and `N = ∑ hᵢ`, then `∏ⱼ ∑_{i ∈ χ j} xᵢ = choiceCount h χ • ∏ᵢ xᵢ^{hᵢ}`.
* `choiceCount_univ`: with all characters full, the count is the multinomial coefficient.
* `twoChars a b c`, `choiceCount_two`: two factors, `a` coordinates of character `{0,1}`, `b` of
  character `{0}` and `c` of character `{1}`; the count is `(a choose p - b)`.
-/

noncomputable section

open Finset

namespace TopComb

/-- Choice functions: send coordinate `j` to a factor in `χ j`, hitting factor `i` exactly `h i`
times. -/
def choiceCount {k N : ℕ} (h : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) : ℕ :=
  #{c : Fin N → Fin k | (∀ j, c j ∈ χ j) ∧ ∀ i, #{j | c j = i} = h i}

/-- Expansion of a product of sums over the choice functions. -/
theorem prod_sum_eq_sum_choice {R : Type*} [CommSemiring R] {k N : ℕ}
    (χ : Fin N → Finset (Fin k)) (x : Fin k → R) :
    ∏ j, ∑ i ∈ χ j, x i = ∑ c ∈ Fintype.piFinset χ, ∏ i, x i ^ #{j | c j = i} := by
  rw [Finset.prod_univ_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← prod_fiberwise' univ c x]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const]

theorem sum_card_fiber {k N : ℕ} (c : Fin N → Fin k) : ∑ i, #{j | c j = i} = N := by
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, Fintype.card_fin]

/-- If `xᵢ^{hᵢ+1} = 0` for every `i` and `N = ∑ hᵢ`, only the monomial `x^h` survives in the
product `∏ⱼ ∑_{i ∈ χ j} xᵢ`, with coefficient `choiceCount h χ`. -/
theorem prod_sum_eq_choiceCount_smul {R : Type*} [CommSemiring R] {k N : ℕ} (h : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, h i) (x : Fin k → R)
    (hx : ∀ i, x i ^ (h i + 1) = 0) :
    ∏ j, ∑ i ∈ χ j, x i = choiceCount h χ • ∏ i, x i ^ h i := by
  classical
  rw [prod_sum_eq_sum_choice, ← sum_filter_add_sum_filter_not (Fintype.piFinset χ)
    (fun c => ∀ i, #{j | c j = i} = h i)]
  have h1 : ∑ c ∈ (Fintype.piFinset χ).filter (fun c => ∀ i, #{j | c j = i} = h i),
      ∏ i, x i ^ #{j | c j = i} =
      ∑ c ∈ (Fintype.piFinset χ).filter (fun c => ∀ i, #{j | c j = i} = h i), ∏ i, x i ^ h i :=
    sum_congr rfl fun c hc => prod_congr rfl fun i _ => by rw [((mem_filter.mp hc).2 i)]
  have h2 : ∑ c ∈ (Fintype.piFinset χ).filter (fun c => ¬∀ i, #{j | c j = i} = h i),
      ∏ i, x i ^ #{j | c j = i} = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have hne := (mem_filter.mp hc).2
    -- Some fiber is larger than its exponent, since both sum to `N`.
    obtain ⟨i, hi⟩ : ∃ i, h i < #{j | c j = i} := by
      by_contra! hle
      apply hne
      have := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hle i)).mp
        ((sum_card_fiber c).trans hN)
      exact fun i => this i (mem_univ _)
    exact prod_eq_zero (mem_univ i) (pow_eq_zero_of_le hi (hx i))
  rw [h1, h2, add_zero, sum_const, choiceCount]
  congr 2
  ext c
  simp [Fintype.mem_piFinset]

open MvPolynomial in
theorem prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {k : ℕ} (m : Fin k → ℕ) :
    ∏ i, (X i : MvPolynomial (Fin k) R) ^ m i =
      monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, Finsupp.equivFunOnFinite_symm_eq_sum]

open MvPolynomial in
/-- `choiceCount h χ` is the coefficient of `X^h` in `∏ⱼ ∑_{i ∈ χ j} Xᵢ`. -/
theorem choiceCount_eq_coeff {k N : ℕ} (h : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) :
    (choiceCount h χ : ℤ) =
      (∏ j, ∑ i ∈ χ j, MvPolynomial.X i : MvPolynomial (Fin k) ℤ).coeff
        (Finsupp.equivFunOnFinite.symm h) := by
  classical
  rw [prod_sum_eq_sum_choice, coeff_sum]
  simp_rw [prod_X_pow_eq_monomial, coeff_monomial]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, choiceCount]
  congr 2
  ext c
  simp only [mem_filter, Fintype.mem_piFinset, mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  rw [← (Finsupp.equivFunOnFinite).injective.eq_iff, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, funext_iff]

open MvPolynomial in
/-- The coefficients of `(∑ᵢ Xᵢ)ⁿ` are multinomial coefficients. -/
theorem coeff_sum_X_pow {k : ℕ} (m : Fin k → ℕ) (n : ℕ) :
    ((∑ i, MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ n).coeff
      (Finsupp.equivFunOnFinite.symm m) =
      if ∑ i, m i = n then (Nat.multinomial univ m : ℤ) else 0 := by
  classical
  rw [sum_pow_eq_sum_piAntidiag, coeff_sum]
  simp_rw [← nsmul_eq_mul, coeff_smul, prod_X_pow_eq_monomial, coeff_monomial,
    (Finsupp.equivFunOnFinite).symm.injective.eq_iff, smul_ite, smul_zero, nsmul_one]
  rw [sum_ite_eq']
  simp [mem_piAntidiag]

/-- With all characters full, the count is the multinomial coefficient. -/
theorem choiceCount_univ {k N : ℕ} (h : Fin k → ℕ) (hN : N = ∑ i, h i) :
    choiceCount h (fun _ : Fin N => Finset.univ) = Nat.multinomial Finset.univ h := by
  have e := choiceCount_eq_coeff h (fun _ : Fin N => Finset.univ)
  rw [prod_const, card_univ, Fintype.card_fin, coeff_sum_X_pow, ite_eq_left hN.symm] at e
  exact_mod_cast e

/-- The blockwise character assignment on `Fin (a+b+c)` for two factors: `a` coordinates of
character `{0,1}`, then `b` of character `{0}`, then `c` of character `{1}`. -/
def twoChars (a b c : ℕ) : Fin (a+b+c) → Finset (Fin 2) :=
  Fin.append (Fin.append (fun _ : Fin a => univ) (fun _ : Fin b => {0})) (fun _ : Fin c => {1})

/-- Two factors, with `a` coordinates of character `{0,1}`, `b` of character `{0}` and `c` of
character `{1}`: the count is `(a choose p - b)`. -/
theorem choiceCount_two {p q a b c : ℕ} (hdim : p + q = a + b + c) (hb : b ≤ p) (hc : c ≤ q) :
    choiceCount ![p, q] (twoChars a b c) = a.choose (p - b) := by
  classical
  have e := choiceCount_eq_coeff ![p, q] (twoChars a b c)
  rw [Fin.prod_univ_add, Fin.prod_univ_add] at e
  simp only [twoChars, Fin.append_left, Fin.append_right, prod_const, card_univ,
    Fintype.card_fin, sum_singleton] at e
  rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_mul_monomial'] at e
  have hle : Finsupp.single (0 : Fin 2) b + Finsupp.single 1 c ≤
      Finsupp.equivFunOnFinite.symm ![p, q] := by
    intro i
    fin_cases i <;> simp [hb, hc]
  have hsub : Finsupp.equivFunOnFinite.symm ![p, q] - (Finsupp.single (0 : Fin 2) b +
      Finsupp.single 1 c) = Finsupp.equivFunOnFinite.symm ![p - b, q - c] := by
    ext i
    fin_cases i <;> simp
  rw [ite_eq_left hle, mul_one, hsub, coeff_sum_X_pow, Fin.sum_univ_two,
    ite_eq_left (by simp; omega), Nat.multinomial_univ_two, ← Nat.add_choose,
    ← Nat.choose_symm_add] at e
  obtain rfl : a = p - b + (q - c) := by omega
  exact_mod_cast e

end TopComb
