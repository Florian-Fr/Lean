module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Order of vanishing at `1` under `t ↦ t^q`

A polynomial `f(t)` is divisible by `(1 - t)^k` if and only if `f(t^q)` is, for `q ≥ 1`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Lemma VI.11.7, p. 365). The coefficients lie in an integral domain of characteristic zero; the
book uses integer coefficients.

The proof follows the book: `t^q - 1 = (t - 1) h(t)` with `h(1) = q ≠ 0`, so the substitution
`t ↦ t^q` does not change the order of the zero at `t = 1`.

* `TopComb.X_sub_one_pow_dvd_comp_X_pow_iff`: `(t - 1)^k ∣ f(t^q) ↔ (t - 1)^k ∣ f(t)`;
* `TopComb.one_sub_X_pow_dvd_comp_X_pow_iff`: the same for `(1 - t)^k`.
-/

@[expose] public section

open Polynomial

namespace TopComb

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- **Divisibility by `(t - 1)^k` is unchanged by `t ↦ t^q`.** For a polynomial `f` over an
integral domain of characteristic zero and `q ≥ 1`, `(t - 1)^k` divides `f(t^q)` if and only if
it divides `f(t)`. -/
theorem X_sub_one_pow_dvd_comp_X_pow_iff {f : R[X]} {k q : ℕ} (hq : 0 < q) :
    (X - 1) ^ k ∣ f.comp (X ^ q) ↔ (X - 1) ^ k ∣ f := by
  -- `t^q - 1 = (t - 1) h(t)` with `h = 1 + t + ⋯ + t^(q-1)`.
  set h : R[X] := ∑ i ∈ Finset.range q, X ^ i with hh
  have hXq : (X : R[X]) ^ q - 1 = (X - 1) * h := by rw [hh, mul_geom_sum]
  have hcomp : ∀ g : R[X], ∀ m : ℕ, ((X - 1) ^ m * g).comp (X ^ q) =
      (X - 1) ^ m * (h ^ m * g.comp (X ^ q)) := fun g m ↦ by
    rw [mul_comp, pow_comp, sub_comp, X_comp, one_comp, hXq, mul_pow, mul_assoc]
  constructor
  · intro hk
    by_cases hf : f = 0
    · rw [hf]
      exact dvd_zero _
    obtain ⟨g, hfg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 1
    rw [map_one] at hfg hg
    set m := rootMultiplicity 1 f
    -- The cofactor of `(t - 1)^m` in `f(t^q)` does not vanish at `1`.
    have hT : ¬ (X - 1 : R[X]) ∣ h ^ m * g.comp (X ^ q) := by
      have hroot : ¬ (h ^ m * g.comp (X ^ q)).IsRoot 1 := by
        have hg1 : g.eval 1 ≠ 0 := fun h0 ↦ hg (by
          simpa [map_one] using (dvd_iff_isRoot (a := (1 : R)) (p := g)).2 h0)
        have hh1 : h.eval 1 = q := by simp [hh]
        simp only [IsRoot, eval_mul, eval_pow, eval_comp, eval_X, one_pow, hh1]
        exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')) hg1
      rwa [← C_1, dvd_iff_isRoot]
    rw [hfg, hcomp] at hk
    have hkm : k ≤ m := by
      by_contra hlt
      have h1 : (X - 1 : R[X]) ^ (m + 1) ∣ (X - 1) ^ m * (h ^ m * g.comp (X ^ q)) :=
        (pow_dvd_pow _ (by omega)).trans hk
      rw [pow_succ] at h1
      exact hT ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero 1))).1 (by
        simpa [map_one] using h1))
    rw [hfg]
    exact (pow_dvd_pow _ hkm).mul_right _
  · rintro ⟨g, rfl⟩
    rw [hcomp]
    exact dvd_mul_right _ _

/-- **Lemma VI.11.7** (Bredon, *Introduction to Compact Transformation Groups*, p. 365). For a
polynomial `f` over an integral domain of characteristic zero and `q ≥ 1`, `f(t)` is divisible by
`(1 - t)^k` if and only if `f(t^q)` is. -/
theorem one_sub_X_pow_dvd_comp_X_pow_iff {f : R[X]} {k q : ℕ} (hq : 0 < q) :
    (1 - X) ^ k ∣ f ↔ (1 - X) ^ k ∣ f.comp (X ^ q) := by
  have hassoc : ∀ p : R[X], (1 - X) ^ k ∣ p ↔ (X - 1) ^ k ∣ p := fun p ↦ by
    rw [← neg_sub, neg_pow]
    exact ((isUnit_neg_one (α := R[X])).pow k).mul_left_dvd
  rw [hassoc, hassoc, X_sub_one_pow_dvd_comp_X_pow_iff hq]

end TopComb
