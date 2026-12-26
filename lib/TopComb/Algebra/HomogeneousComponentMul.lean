module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous components of the products with a linear form

* `TopComb.homogeneousComponent_succ_mul`, `TopComb.homogeneousComponent_zero_mul`: multiplication
  by a homogeneous polynomial of degree one maps the component of degree `p` to the component of
  degree `p + 1`, and the component of degree zero of the product vanishes.
-/

public section

open Finset MvPolynomial

namespace TopComb

variable {ι k : Type*} [CommSemiring k]

/-- Multiplication by a linear form raises the degree by one. -/
theorem homogeneousComponent_succ_mul {ℓ : MvPolynomial ι k} (hℓ : ℓ.IsHomogeneous 1) (p : ℕ)
    (q : MvPolynomial ι k) :
    homogeneousComponent (p + 1) (ℓ * q) = ℓ * homogeneousComponent p q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hm
  · refine sum_congr rfl fun y hy => ?_
    by_cases h1 : y.1.degree = 1
    · have h2 := congrArg Finsupp.degree (mem_antidiagonal.mp hy)
      rw [map_add] at h2
      rw [coeff_homogeneousComponent, ite_eq_left (by omega)]
    · rw [hℓ.coeff_eq_zero h1, zero_mul, zero_mul]
  · refine (sum_eq_zero fun y hy => ?_).symm
    by_cases h1 : y.1.degree = 1
    · have h2 := congrArg Finsupp.degree (mem_antidiagonal.mp hy)
      rw [map_add] at h2
      rw [coeff_homogeneousComponent, ite_eq_right (by omega), mul_zero]
    · rw [hℓ.coeff_eq_zero h1, zero_mul]

theorem homogeneousComponent_zero_mul {ℓ : MvPolynomial ι k} (hℓ : ℓ.IsHomogeneous 1)
    (q : MvPolynomial ι k) : homogeneousComponent 0 (ℓ * q) = 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rw [coeff_mul]
    refine sum_eq_zero fun y hy => ?_
    have h2 := congrArg Finsupp.degree (mem_antidiagonal.mp hy)
    rw [map_add] at h2
    rw [hℓ.coeff_eq_zero (by omega), zero_mul]
  · rfl

end TopComb
