module

public import TopComb.Algebra.BorelProjectiveGenerator
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# The low degrees of a polynomial in an element of a graded algebra

Let `A = ⨁ᵢ Vᵢ` be a graded algebra over `R` and let `x ∈ A` have the constant `c` as component of
degree zero and no components in the degrees `0 < j < m`. For a polynomial `f` over `R` the
component of `f(x)` of degree zero is `f(c)` (`TopComb.degreePart_zero_aeval`), and the component of
degree `i`, `0 < i < 2m`, is `f'(c) xᵢ` (`TopComb.degreePart_aeval_of_lt`).
-/

@[expose] public section

noncomputable section

open DirectSum Polynomial Finset

namespace TopComb

variable {R : Type*} [CommRing R] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

variable [GRing V] [GAlgebra R V]

omit [GAlgebra R V] in
/-- If `x` has no component of degree less than `a` and `y` none of degree less than `b`, then `x y`
has no component of degree less than `a + b`. -/
theorem degreePart_mul_eq_zero_of_lt {a b i : ℕ} {x y : ⨁ i, V i}
    (hx : ∀ j < a, degreePart R V j x = 0) (hy : ∀ j < b, degreePart R V j y = 0) (hi : i < a + b) :
    degreePart R V i (x * y) = 0 := by
  rw [degreePart_mul]
  refine sum_eq_zero fun q hq => ?_
  have hq := mem_antidiagonal.1 hq
  rcases Nat.lt_or_ge q.1 a with h1 | h1
  · rw [hx _ h1, zero_mul]
  · rw [hy _ (by omega), mul_zero]

/-- **Expansion at a constant**: `f(c + y) = f(c) + f'(c) y + y² q(y)`. -/
theorem exists_aeval_add_algebraMap {A : Type*} [Ring A] [Algebra R A] (f : R[X]) (c : R) (y : A) :
    ∃ z, aeval (algebraMap R A c + y) f =
      algebraMap R A (f.eval c) + f.derivative.eval c • y + y * (y * z) := by
  refine ⟨aeval y (taylor c f).divX.divX, ?_⟩
  have h : aeval (algebraMap R A c + y) f = aeval y (taylor c f) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  rw [h]
  conv_lhs => rw [← (taylor c f).X_mul_divX_add, ← (taylor c f).divX.X_mul_divX_add]
  simp only [map_add, map_mul, aeval_X, aeval_C, mul_add, coeff_divX, zero_add, taylor_coeff_zero,
    taylor_coeff_one]
  rw [← Algebra.commutes (f.derivative.eval c) y, ← Algebra.smul_def]
  abel

variable {x : ⨁ i, V i} {c : R} (hc : degreePart R V 0 x = algebraMap R _ c)

include hc in
/-- **The component of degree zero** of `f(x)` is `f(c)`, where `c` is the component of degree zero
of `x`. -/
theorem degreePart_zero_aeval (f : R[X]) :
    degreePart R V 0 (aeval x f) = algebraMap R _ (f.eval c) := by
  obtain ⟨z, hz⟩ := exists_aeval_add_algebraMap f c (x - algebraMap R _ c)
  have hy : ∀ j < 1, degreePart R V j (x - algebraMap R _ c) = 0 := fun j hj => by
    rw [Nat.lt_one_iff.1 hj, map_sub, hc, degreePart_zero_algebraMap, sub_self]
  rw [add_sub_cancel] at hz
  rw [hz, map_add, map_add, degreePart_zero_algebraMap, map_smul, hy 0 one_pos, smul_zero, add_zero,
    degreePart_mul_eq_zero_of_lt hy (fun j hj => absurd hj (Nat.not_lt_zero j)) (by omega),
    add_zero]

include hc in
/-- **The components of low degree** of `f(x)`: if `x` has the constant `c` as component of degree
zero and no components in the degrees `0 < j < m`, then `f(x)` has the component `f'(c) xᵢ` in the
degrees `0 < i < 2m`. -/
theorem degreePart_aeval_of_lt (f : R[X]) {m i : ℕ}
    (hx : ∀ j < m, j ≠ 0 → degreePart R V j x = 0) (hi : i ≠ 0) (him : i < m + m) :
    degreePart R V i (aeval x f) = f.derivative.eval c • degreePart R V i x := by
  obtain ⟨z, hz⟩ := exists_aeval_add_algebraMap f c (x - algebraMap R _ c)
  have hy : ∀ j < m, degreePart R V j (x - algebraMap R _ c) = 0 := fun j hj => by
    by_cases hj0 : j = 0
    · rw [hj0, map_sub, hc, degreePart_zero_algebraMap, sub_self]
    · rw [map_sub, hx j hj hj0, degreePart_algebraMap hj0, sub_self]
  have hyz := fun j hj => degreePart_mul_eq_zero_of_lt (i := j) (y := z) (b := 0) hy
    (fun j hj => absurd hj (Nat.not_lt_zero j)) hj
  rw [add_sub_cancel] at hz
  rw [hz, map_add, map_add, degreePart_algebraMap hi, map_smul, map_sub, degreePart_algebraMap hi,
    sub_zero, zero_add, degreePart_mul_eq_zero_of_lt hy hyz him, add_zero]

/-- The expansion of a quadratic polynomial at a constant. -/
theorem aeval_add_algebraMap_quadratic {A : Type*} [Ring A] [Algebra R A] {f : R[X]}
    (hf : f.natDegree ≤ 2) (c : R) (y : A) : aeval (algebraMap R A c + y) f =
      algebraMap R A (f.eval c) + f.derivative.eval c • y + f.coeff 2 • (y * y) := by
  have h : aeval (algebraMap R A c + y) f = aeval y (taylor c f) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  have h2 : (taylor c f).coeff 2 = f.coeff 2 := by
    rcases hf.eq_or_lt with h2 | h2
    · have h3 := leadingCoeff_taylor (r := c) (f := f)
      rwa [leadingCoeff, leadingCoeff, natDegree_taylor, h2] at h3
    · rw [coeff_eq_zero_of_natDegree_lt h2,
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  rw [h, aeval_eq_sum_range' (n := 3) (by rw [natDegree_taylor]; omega), sum_range_succ,
    sum_range_succ, sum_range_one, h2, taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one,
    pow_two, Algebra.algebraMap_eq_smul_one]

end TopComb
