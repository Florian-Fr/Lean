module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Monomials as sums of powers of linear forms

A monomial of degree `D` is a linear combination of `D`-th powers of linear forms with
nonnegative integral coefficients (`prod_pow_eq_sum_pow_linear`):

`x^α = 1 / |α|! ∑_{p ≤ α} (-1)^(|α| - |p|) (∏ i, (α i).choose (p i)) (∑ i, p i * x i)^|α|`.

The power on the right is expanded with the multinomial theorem. The sum over `p` is then a product
of the iterated differences `∑ p, (-1)^(a - p) (a.choose p) p^k`, which are `0` for `k < a` and `a!`
for `k = a`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Lemma 2.4.
* V. Baldoni, N. Berline, J. A. De Loera, M. Köppe, M. Vergne, *How to integrate a polynomial over a
  simplex*, Mathematics of Computation 80 (2011).
-/

public section

open Finset
open scoped Nat

namespace TopComb.PolytopeSections

variable {ι : Type*} [Fintype ι]

/-- The coefficient of `(∑ i, p i * x i)^|α|` in the monomial `x^α`:
`(-1)^(|α| - |p|) ∏ i, (α i).choose (p i)`. -/
@[expose]
def powerCoeff (α p : ι → ℕ) : ℤ := (-1) ^ (∑ i, α i - ∑ i, p i) * ∏ i, ((α i).choose (p i) : ℤ)

section CommRing

variable {R : Type*} [CommRing R]

/-- The iterated difference `∑ p, (-1)^(a - p) (a.choose p) p^k` vanishes for `k < a`. -/
theorem sum_choose_mul_pow_eq_zero {a k : ℕ} (h : k < a) :
    ∑ p ∈ range (a + 1), (-1 : R) ^ (a - p) * a.choose p * (p : R) ^ k = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := R) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simpa [zsmul_eq_mul] using h1

/-- The iterated difference `∑ p, (-1)^(a - p) (a.choose p) p^a` is `a!`. -/
theorem sum_choose_mul_pow_self (a : ℕ) :
    ∑ p ∈ range (a + 1), (-1 : R) ^ (a - p) * a.choose p * (p : R) ^ a = a ! := by
  have h1 := congrFun (fwdDiff_iter_eq_factorial (R := R) (n := a)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simpa [zsmul_eq_mul] using h1

theorem powerCoeff_eq_prod {α p : ι → ℕ} (h : p ≤ α) :
    (powerCoeff α p : R) = ∏ i, (-1 : R) ^ (α i - p i) * ((α i).choose (p i) : R) := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_tsub_distrib _ fun i _ ↦ h i]
  simp [powerCoeff]

variable [DecidableEq ι]

/-- `|α|! x^α` is a linear combination of `|α|`-th powers of linear forms, over a commutative ring.
Multiplied by `|α|!`, this is Lemma 2.4 of arXiv:2304.14239. -/
theorem factorial_mul_prod_pow (α : ι → ℕ) (x : ι → R) :
    ((∑ i, α i)! : R) * ∏ i, x i ^ α i =
      ∑ p ∈ Iic α, (powerCoeff α p : R) * (∑ i, (p i : R) * x i) ^ (∑ i, α i) := by
  have hI : (Iic α : Finset (ι → ℕ)) = Fintype.piFinset fun i ↦ range (α i + 1) := by
    ext p
    simp [Pi.le_def]
  -- the coefficient of the monomial `x^k` in the sum of the powers
  have key (k : ι → ℕ) (hk : ∑ i, k i = ∑ i, α i) :
      ∑ p ∈ Iic α, (powerCoeff α p : R) * ∏ i, (p i : R) ^ k i =
        if k = α then ∏ i, ((α i)! : R) else 0 := by
    have h1 : ∑ p ∈ Iic α, (powerCoeff α p : R) * ∏ i, (p i : R) ^ k i =
        ∏ i, ∑ p ∈ range (α i + 1), (-1 : R) ^ (α i - p) * (α i).choose p * (p : R) ^ k i := by
      rw [prod_univ_sum, ← hI]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [powerCoeff_eq_prod (mem_Iic.1 hp), ← prod_mul_distrib]
    rw [h1]
    split_ifs with h
    · subst h
      exact prod_congr rfl fun i _ ↦ sum_choose_mul_pow_self _
    · obtain ⟨i, hi⟩ : ∃ i, k i < α i := by
        by_contra! h2
        exact h (funext fun i ↦ ((sum_eq_sum_iff_of_le fun i _ ↦ h2 i).1 hk.symm i
          (mem_univ i)).symm)
      exact prod_eq_zero (mem_univ i) (sum_choose_mul_pow_eq_zero hi)
  simp_rw [sum_pow_eq_sum_piAntidiag, mul_sum]
  rw [sum_comm, sum_eq_single α]
  · have h2 : ((∑ i, α i)! : R) = (∏ i, ((α i)! : R)) * Nat.multinomial univ α := by
      rw [← Nat.multinomial_spec]
      push_cast
      rfl
    have h3 := key α rfl
    rw [ite_eq_left rfl] at h3
    rw [h2, ← h3, sum_mul, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    simp_rw [mul_pow, prod_mul_distrib]
    ring
  · intro k hk hne
    have h3 := key k (mem_piAntidiag.1 hk).1
    rw [ite_eq_right hne] at h3
    calc
      _ = (∑ p ∈ Iic α, (powerCoeff α p : R) * ∏ i, (p i : R) ^ k i) *
          (Nat.multinomial univ k * ∏ i, x i ^ k i) := by
        rw [sum_mul]
        refine sum_congr rfl fun p _ ↦ ?_
        simp_rw [mul_pow, prod_mul_distrib]
        ring
      _ = 0 := by rw [h3, zero_mul]
  · intro h
    exact absurd (by simp) h

end CommRing

variable [DecidableEq ι] {K : Type*} [Field K] [CharZero K]

/-- **Monomials as sums of powers of linear forms.** The monomial `x^α` is
`1 / |α|! ∑_{p ≤ α} (-1)^(|α| - |p|) (∏ i, (α i).choose (p i)) (∑ i, p i * x i)^|α|`.
Lemma 2.4 of arXiv:2304.14239, for a field of characteristic zero. -/
theorem prod_pow_eq_sum_pow_linear (α : ι → ℕ) (x : ι → K) :
    ∏ i, x i ^ α i = 1 / ((∑ i, α i)! : K) *
      ∑ p ∈ Iic α, (-1 : K) ^ (∑ i, α i - ∑ i, p i) * (∏ i, ((α i).choose (p i) : K)) *
        (∑ i, (p i : K) * x i) ^ (∑ i, α i) := by
  have h := factorial_mul_prod_pow α x
  have h0 : ((∑ i, α i)! : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [one_div, eq_inv_mul_iff_mul_eq₀ h0, h]
  refine sum_congr rfl fun p _ ↦ ?_
  simp [powerCoeff]

/-- The value of a polynomial as a combination of powers of linear forms:
`f(x) = ∑_α c_α / |α|! ∑_{p ≤ α} (-1)^(|α| - |p|) (∏ i, (α i).choose (p i)) (∑ i, p i * x i)^|α|`,
as in the proof of Theorem 2.5 of arXiv:2304.14239. -/
theorem eval_eq_sum_pow_linear (f : MvPolynomial ι K) (x : ι → K) :
    MvPolynomial.eval x f = ∑ α ∈ f.support, f.coeff α / ((∑ i, α i)! : K) *
      ∑ p ∈ Iic ⇑α, (powerCoeff α p : K) * (∑ i, (p i : K) * x i) ^ (∑ i, α i) := by
  rw [MvPolynomial.eval_eq']
  refine sum_congr rfl fun α _ ↦ ?_
  have h0 : ((∑ i, α i)! : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [← factorial_mul_prod_pow, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ h0]

end TopComb.PolytopeSections
