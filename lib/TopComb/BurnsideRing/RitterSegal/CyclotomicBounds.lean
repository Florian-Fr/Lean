module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dimensions of rational vector spaces with a root of minus one

Let `V ≠ 0` be a finite-dimensional rational vector space with an endomorphism `T` such that
`Tⁿ = -1`, where `n` is a power of two. The polynomial `Xⁿ + 1` is cyclotomic, hence irreducible
over `ℚ`, and so `dim V ≥ n` (`le_finrank_of_pow_eq_neg_one`). If there is moreover an endomorphism
`S` with `S² = -1` and `S T = T⁻¹ S`, then `dim V ≥ 2 n` (`two_mul_le_finrank_of_pow_eq_neg_one`):
otherwise `S v = q(T) v` for some `v ≠ 0` and a rational polynomial `q`, and a complex root `ζ` of
`Xⁿ + 1` would satisfy `|q(ζ)|² = -1`. The second estimate expresses that the rational quaternion
algebras of the generalized quaternion groups are division algebras.
-/

@[expose] public section

open Polynomial Module

namespace TopComb.RitterSegal

/-- For a power `n` of two the polynomial `Xⁿ + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_two_pow_add_one (m : ℕ) :
    Irreducible (X ^ 2 ^ m + 1 : ℚ[X]) := by
  have h : cyclotomic (2 ^ (m + 1)) ℚ = X ^ 2 ^ m + 1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, add_comm]
  exact h ▸ cyclotomic.irreducible_rat (by positivity)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {T S : End ℚ V} {m : ℕ}

/-- The degree of `Xⁿ + 1` for `n = 2ᵐ`. -/
theorem degree_X_pow_two_pow_add_one (m : ℕ) :
    (X ^ 2 ^ m + 1 : ℚ[X]).degree = (2 ^ m : ℕ) := by
  rw [← C_1, degree_X_pow_add_C (by positivity)]

/-- A polynomial which annihilates a nonzero vector is a multiple of `Xⁿ + 1`. -/
theorem dvd_of_aeval_apply_eq_zero (hT : T ^ 2 ^ m = -1) {v : V} (hv : v ≠ 0) {q : ℚ[X]}
    (hq : aeval T q v = 0) : X ^ 2 ^ m + 1 ∣ q := by
  refine ((irreducible_X_pow_two_pow_add_one m).isCoprime_or_dvd q).resolve_left fun ⟨a, b, h⟩ => ?_
  have h0 : aeval T (X ^ 2 ^ m + 1 : ℚ[X]) = 0 := by simp [hT]
  have h1 := LinearMap.congr_fun (congrArg (aeval T) h) v
  rw [map_add, map_mul, map_mul, h0, mul_zero, zero_add, map_one, mul_apply_eq_comp, hq,
    map_zero] at h1
  exact hv h1.symm

/-- A polynomial of degree less than `n` which annihilates a nonzero vector is zero. -/
theorem eq_zero_of_aeval_apply_eq_zero (hT : T ^ 2 ^ m = -1) {v : V} (hv : v ≠ 0) {q : ℚ[X]}
    (hd : q ∈ degreeLT ℚ (2 ^ m)) (hq : aeval T q v = 0) : q = 0 := by
  refine eq_zero_of_dvd_of_degree_lt (dvd_of_aeval_apply_eq_zero hT hv hq) ?_
  rw [degree_X_pow_two_pow_add_one]
  exact mem_degreeLT.1 hd

variable [FiniteDimensional ℚ V] [Nontrivial V]

/-- **First bound**: `Tⁿ = -1` with `n` a power of two implies `n ≤ dim V`. -/
theorem le_finrank_of_pow_eq_neg_one (hT : T ^ 2 ^ m = -1) : 2 ^ m ≤ finrank ℚ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : degreeLT ℚ (2 ^ m) →ₗ[ℚ] V :=
    ((LinearMap.applyₗ v).comp (aeval T).toLinearMap).comp (degreeLT ℚ (2 ^ m)).subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq =>
    Subtype.ext (eq_zero_of_aeval_apply_eq_zero hT hv q.2 hq)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [(degreeLTEquiv ℚ (2 ^ m)).finrank_eq, finrank_fin_fun] at h

omit [FiniteDimensional ℚ V] [Nontrivial V] in
/-- If `S T = Tʳ S`, then `S q(T) = q(Tʳ) S` for every polynomial `q`. -/
theorem mul_aeval_eq {r : ℕ} (h : S * T = T ^ r * S) (q : ℚ[X]) :
    S * aeval T q = aeval T (expand ℚ r q) * S := by
  rw [expand_aeval]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    have hn : S * T ^ n = (T ^ r) ^ n * S := (show SemiconjBy S T (T ^ r) from h).pow_right n
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes a S, mul_assoc, hn,
      mul_assoc]

omit [FiniteDimensional ℚ V] [Nontrivial V] in
/-- If `Tⁿ = -1`, `S² = -1` and `S T = T⁻¹ S`, then `S v` is not contained in `ℚ[T] v` for
`v ≠ 0`. -/
theorem apply_ne_aeval_apply (hT : T ^ 2 ^ m = -1) (hS : S * S = -1)
    (hST : S * T = T ^ (2 * 2 ^ m - 1) * S) {v : V} (hv : v ≠ 0) (q : ℚ[X]) :
    S v ≠ aeval T q v := by
  intro h
  set r := 2 * 2 ^ m - 1
  have h1 : aeval T (expand ℚ r q * q + 1) v = 0 := by
    rw [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp, ← h,
      ← mul_apply_eq_comp, ← mul_aeval_eq hST, mul_apply_eq_comp, ← h, ← mul_apply_eq_comp,
      hS]
    simp
  obtain ⟨c, hc⟩ := dvd_of_aeval_apply_eq_zero hT hv h1
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 2 ^ m) (by positivity)
  have h2 : ζ ^ (2 * 2 ^ m) = 1 := by rw [mul_comm, pow_mul, hζ, neg_one_sq]
  have h3 : ζ ^ r = (starRingEnd ℂ) ζ := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h2 (by positivity))]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos two_pos (by positivity)), h2]
  have h5 : aeval ((starRingEnd ℂ) ζ) q = (starRingEnd ℂ) (aeval ζ q) :=
    aeval_algHom_apply (Complex.conjAe.toAlgHom.restrictScalars ℚ) ζ q
  have h4 := congrArg (aeval ζ) hc
  rw [map_mul, map_add, map_add, map_mul, expand_aeval, h3, map_one, map_pow, aeval_X, hζ,
    neg_add_cancel, zero_mul, h5, ← Complex.normSq_eq_conj_mul_self] at h4
  have h6 := congrArg Complex.re h4
  rw [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at h6
  linarith [Complex.normSq_nonneg (aeval ζ q)]

/-- **Second bound**: if `Tⁿ = -1` with `n` a power of two, `S² = -1` and `S T = T⁻¹ S`, then
`2 n ≤ dim V`. -/
theorem two_mul_le_finrank_of_pow_eq_neg_one (hT : T ^ 2 ^ m = -1) (hS : S * S = -1)
    (hST : S * T = T ^ (2 * 2 ^ m - 1) * S) : 2 * 2 ^ m ≤ finrank ℚ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let D := degreeLT ℚ (2 ^ m)
  let f (w : V) : D →ₗ[ℚ] V :=
    ((LinearMap.applyₗ w).comp (aeval T).toLinearMap).comp D.subtype
  have hf : Function.Injective ((f v).coprod (f (S v))) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨p, q⟩ hpq => ?_
    have h0 : aeval T p.1 v + aeval T q.1 (S v) = 0 := hpq
    have hq : q = 0 := by
      by_contra hne
      have hq0 : q.1 ≠ 0 := fun h => hne (Subtype.ext h)
      have hndvd : ¬ X ^ 2 ^ m + 1 ∣ q.1 := fun h => hq0 (eq_zero_of_dvd_of_degree_lt h (by
        rw [degree_X_pow_two_pow_add_one]
        exact mem_degreeLT.1 q.2))
      obtain ⟨a, b, hab⟩ :=
        ((irreducible_X_pow_two_pow_add_one m).isCoprime_or_dvd q.1).resolve_right hndvd
      have h1 : aeval T (b * q.1) = 1 := by
        have h := congrArg (aeval T) hab
        have hz : aeval T (X ^ 2 ^ m + 1 : ℚ[X]) = 0 := by simp [hT]
        rwa [map_add, map_mul, hz, mul_zero, zero_add, map_one] at h
      refine apply_ne_aeval_apply hT hS hST hv (-(b * p.1)) ?_
      calc S v = aeval T (b * q.1) (S v) := by rw [h1, one_apply_eq_self]
        _ = aeval T b (aeval T q.1 (S v)) := by rw [map_mul, mul_apply_eq_comp]
        _ = _ := by
          rw [eq_neg_of_add_eq_zero_right h0, map_neg, map_neg, map_mul, LinearMap.neg_apply,
            mul_apply_eq_comp]
    subst hq
    refine Prod.ext (Subtype.ext (eq_zero_of_aeval_apply_eq_zero hT hv p.2 ?_)) rfl
    simpa using h0
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_prod, (degreeLTEquiv ℚ (2 ^ m)).finrank_eq, finrank_fin_fun, ← two_mul] at h

end TopComb.RitterSegal
