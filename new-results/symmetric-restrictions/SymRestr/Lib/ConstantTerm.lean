module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Constant terms of the products `g(x) g(x⁻¹)`

For a polynomial `g` in the variables `x_i`, `i ∈ σ`, and an exponent `e` that bounds all exponents
of `g`, the polynomial `x^e g(x⁻¹)` is the reflection of `g`. The coefficient of `x^e` in
`g(x) · x^e g(x⁻¹)`, that is, the constant term of the Laurent polynomial `g(x) g(x⁻¹)`, is the sum
of the squares of the coefficients of `g`. So it is positive for `g ≠ 0` over an ordered ring.

* `SymRestr.reflect e g`: the polynomial `x^e g(x⁻¹)`;
* `SymRestr.Reflects e g h`: all exponents of `g` are at most `e`, and `h = x^e g(x⁻¹)`; this is
  compatible with products (`SymRestr.Reflects.mul`, `SymRestr.Reflects.prod`,
  `SymRestr.Reflects.pow`), and `X i + X j`, `X i - X j` and `X i ^ 2 - X j ^ 2` are their own
  reflections up to sign;
* `SymRestr.coeff_mul_reflect`: the coefficient is `∑ (coefficients of g)²`;
* `SymRestr.Reflects.coeff_mul_pos`: it is positive.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace SymRestr

variable {σ R : Type*} [CommRing R]

/-- The polynomial `x^e g(x⁻¹)`: the linear map with `x^m ↦ x^{e - m}`. It is used for polynomials
`g` whose exponents are at most `e`. -/
def reflect (e : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m ↦ monomial (e - m) 1

@[simp] theorem reflect_monomial (e m : σ →₀ ℕ) (c : R) :
    reflect e (monomial m c) = monomial (e - m) c := by
  have h : (monomial m c : MvPolynomial σ R) = c • basisMonomials σ R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, reflect, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_one]

/-- The reflection in terms of the coefficients. -/
theorem reflect_eq_sum (e : σ →₀ ℕ) (g : MvPolynomial σ R) :
    reflect e g = ∑ m ∈ g.support, monomial (e - m) (g.coeff m) := by
  conv_lhs => rw [← support_sum_monomial_coeff g, map_sum]
  simp

/-- **The constant term of `g(x) g(x⁻¹)`.** If all exponents of `g` are at most `e`, then the
coefficient of `x^e` in `g(x) · x^e g(x⁻¹)` is the sum of the squares of the coefficients of `g`. -/
theorem coeff_mul_reflect {e : σ →₀ ℕ} {g : MvPolynomial σ R} (hg : ∀ m ∈ g.support, m ≤ e) :
    (g * reflect e g).coeff e = ∑ m ∈ g.support, g.coeff m ^ 2 := by
  classical
  have h : g * reflect e g = (∑ m ∈ g.support, monomial m (g.coeff m)) *
      ∑ m ∈ g.support, monomial (e - m) (g.coeff m) := by
    rw [support_sum_monomial_coeff, reflect_eq_sum]
  rw [h, sum_mul_sum, coeff_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [coeff_sum, sum_eq_single m]
  · rw [monomial_mul_monomial, coeff_monomial, add_tsub_cancel_of_le (hg m hm), ite_eq_left rfl, sq]
  · intro k hk hkm
    rw [monomial_mul_monomial, coeff_monomial, ite_eq_right]
    intro h
    refine hkm (add_right_cancel (b := e - k) ?_)
    rw [h, add_tsub_cancel_of_le (hg k hk)]
  · exact fun h ↦ absurd hm h

/-- The relation `h(x) = x^e g(x⁻¹)` for a polynomial `g` whose exponents are at most `e`. -/
structure Reflects (e : σ →₀ ℕ) (g h : MvPolynomial σ R) : Prop where
  le : ∀ m ∈ g.support, m ≤ e
  eq : reflect e g = h

namespace Reflects

variable {e e' : σ →₀ ℕ} {g g' h h' : MvPolynomial σ R}

theorem one : Reflects 0 (1 : MvPolynomial σ R) 1 := by
  classical
  constructor
  · intro m hm
    rw [mem_support_iff, coeff_one] at hm
    exact (by_contra fun h ↦ hm (ite_eq_right fun h' ↦ h h'.ge) : m ≤ 0)
  · rw [← C_1, ← monomial_zero', reflect_monomial, tsub_self]

theorem monomial {m : σ →₀ ℕ} (hm : m ≤ e) (c : R) :
    Reflects e (monomial m c) (monomial (e - m) c) := by
  classical
  refine ⟨fun k hk ↦ ?_, reflect_monomial e m c⟩
  rw [mem_singleton.1 (support_monomial_subset hk)]
  exact hm

theorem add (hg : Reflects e g h) (hg' : Reflects e g' h') :
    Reflects e (g + g') (h + h') := by
  classical
  refine ⟨fun m hm ↦ ?_, by rw [map_add, hg.eq, hg'.eq]⟩
  exact (mem_union.1 (support_add hm)).elim (hg.le m) (hg'.le m)

theorem smul (hg : Reflects e g h) (c : R) : Reflects e (c • g) (c • h) :=
  ⟨fun m hm ↦ hg.le m (support_smul hm), by rw [map_smul, hg.eq]⟩

theorem sub (hg : Reflects e g h) (hg' : Reflects e g' h') : Reflects e (g - g') (h - h') := by
  have := hg.add (hg'.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

/-- The reflection is multiplicative. -/
theorem mul (hg : Reflects e g h) (hg' : Reflects e' g' h') :
    Reflects (e + e') (g * g') (h * h') := by
  classical
  constructor
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (support_mul g g' hm)
    exact add_le_add (hg.le a ha) (hg'.le b hb)
  · rw [← hg.eq, ← hg'.eq, reflect_eq_sum e, reflect_eq_sum e', sum_mul_sum]
    conv_lhs => rw [← support_sum_monomial_coeff g, ← support_sum_monomial_coeff g', sum_mul_sum]
    rw [map_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [monomial_mul_monomial, monomial_mul_monomial, reflect_monomial,
      tsub_add_tsub_comm (hg.le a ha) (hg'.le b hb)]

theorem prod {ι : Type*} (t : Finset ι) {e : ι → σ →₀ ℕ} {g h : ι → MvPolynomial σ R}
    (H : ∀ i ∈ t, Reflects (e i) (g i) (h i)) :
    Reflects (∑ i ∈ t, e i) (∏ i ∈ t, g i) (∏ i ∈ t, h i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact one
  | insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (H i (mem_insert_self i t)).mul (ih fun j hj ↦ H j (mem_insert_of_mem hj))

theorem pow (hg : Reflects e g h) (k : ℕ) : Reflects (k • e) (g ^ k) (h ^ k) := by
  simpa using prod (range k) (fun _ _ ↦ hg)

/-- The polynomial `x_i + x_j` is its own reflection, also for `i = j`. -/
theorem X_add_X (i j : σ) : Reflects (Finsupp.single i 1 + Finsupp.single j 1)
    (X i + X j : MvPolynomial σ R) (X i + X j) := by
  have h1 := monomial (R := R) (e := Finsupp.single i 1 + Finsupp.single j 1)
    (m := Finsupp.single i 1) le_self_add 1
  have h2 := monomial (R := R) (e := Finsupp.single i 1 + Finsupp.single j 1)
    (m := Finsupp.single j 1) le_add_self 1
  rw [add_tsub_cancel_left] at h1
  rw [add_tsub_cancel_right] at h2
  have := h1.add h2
  rwa [add_comm (MvPolynomial.monomial (Finsupp.single j 1) (1 : R))] at this

/-- The reflection of `x_i^k - x_j^k` is `-(x_i^k - x_j^k)`. -/
theorem X_pow_sub_X_pow (i j : σ) (k : ℕ) : Reflects (Finsupp.single i k + Finsupp.single j k)
    (X i ^ k - X j ^ k : MvPolynomial σ R) (-(X i ^ k - X j ^ k)) := by
  have h1 := monomial (R := R) (e := Finsupp.single i k + Finsupp.single j k)
    (m := Finsupp.single i k) le_self_add 1
  have h2 := monomial (R := R) (e := Finsupp.single i k + Finsupp.single j k)
    (m := Finsupp.single j k) le_add_self 1
  rw [add_tsub_cancel_left] at h1
  rw [add_tsub_cancel_right] at h2
  have := h1.sub h2
  rwa [← X_pow_eq_monomial, ← X_pow_eq_monomial, ← neg_sub (X i ^ k)] at this

/-- The coefficient of `x^e` in `g(x) · x^e g(x⁻¹)`. -/
theorem coeff_mul (hg : Reflects e g h) :
    (g * h).coeff e = ∑ m ∈ g.support, g.coeff m ^ 2 := by
  rw [← hg.eq, coeff_mul_reflect hg.le]

/-- **Positivity of the constant term.** If `g ≠ 0` and `h(x) = x^e g(x⁻¹)`, then the coefficient of
`x^e` in `g h` is positive. -/
theorem coeff_mul_pos [LinearOrder R] [IsStrictOrderedRing R] (hg : Reflects e g h) (h0 : g ≠ 0) :
    0 < (g * h).coeff e := by
  rw [hg.coeff_mul]
  obtain ⟨m, hm⟩ := support_nonempty.2 h0
  exact sum_pos (fun k hk ↦ sq_pos_of_ne_zero (mem_support_iff.1 hk)) ⟨m, hm⟩

end Reflects

/-- The case of equal exponents: if `g ≠ 0` has degree at most `N` in every variable, then the
coefficient of `∏ x_i^N` in `g(x) · (∏ x_i^N) g(x⁻¹)` is positive. -/
theorem coeff_mul_reflect_pos [Fintype σ] [LinearOrder R] [IsStrictOrderedRing R] {N : ℕ}
    {g : MvPolynomial σ R} (h0 : g ≠ 0) (hg : ∀ m ∈ g.support, ∀ i, m i ≤ N) :
    0 < (g * reflect (Finsupp.equivFunOnFinite.symm fun _ ↦ N) g).coeff
      (Finsupp.equivFunOnFinite.symm fun _ ↦ N) :=
  Reflects.coeff_mul_pos ⟨fun m hm i ↦ hg m hm i, rfl⟩ h0

end SymRestr
