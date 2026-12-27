module

public import TopComb.Polytopes.GalePointConfigurations

/-!
# Vectors and covectors of rational point configurations

Let `x i` be points in `ℝ ^ d` whose coordinates are the quotients of integers `W i j` by an integer
`k ≠ 0`. Then vectors and covectors of the oriented matroid of the points can be given by integer
coefficients, and the conditions are decidable. With
`TopComb.OrientedMatroid.cocircuits_eq_of_forall` and
`TopComb.OrientedMatroid.circuits_eq_of_forall` this gives complete lists of the circuits and the
cocircuits.

## Main results

* `mem_vectors_of_intCast`, `mem_covectors_of_intCast`: vectors and covectors from integer
  coefficients.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.1.
-/

public section

open TopComb.OrientedMatroid

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {d : ℕ} {x : ι → Fin d → ℝ} {W : ι → Fin d → ℤ} {k : ℤ}
  {X : ι → SignType}

private theorem sign_intCast_real (m : ℤ) : SignType.sign (m : ℝ) = SignType.sign m := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (Int.cast_lt_zero.2 h)]
  · rw [Int.cast_zero, sign_zero, sign_zero]
  · rw [sign_pos h, sign_pos (Int.cast_pos.2 h)]

/-- Integer coefficients `c i` of an affine dependence give a vector. -/
theorem mem_vectors_of_intCast (hk : k ≠ 0) (hW : ∀ i j, (k : ℝ) * x i j = W i j) (c : ι → ℤ)
    (h0 : ∑ i, c i = 0) (h1 : ∀ j, ∑ i, c i * W i j = 0) (hc : ∀ i, SignType.sign (c i) = X i) :
    X ∈ (pointMatroid x).vectors := by
  refine mem_vectors_pointMatroid.2 ⟨fun i => c i, ⟨by
    rw [← Int.cast_sum, h0, Int.cast_zero], funext fun j => ?_⟩,
    fun i => (sign_intCast_real _).trans (hc i)⟩
  have h2 : (k : ℝ) * ∑ i, (c i : ℝ) * x i j = 0 := by
    rw [Finset.mul_sum]
    have h3 : ∀ i, (k : ℝ) * ((c i : ℝ) * x i j) = ((c i * W i j : ℤ) : ℝ) := fun i => by
      rw [mul_left_comm, hW, Int.cast_mul]
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Int.cast_sum, h1, Int.cast_zero]
  rw [Finset.sum_apply]
  exact (mul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 hk)

/-- An affine function with integer coefficients gives a covector. -/
theorem mem_covectors_of_intCast (hW : ∀ i j, (k : ℝ) * x i j = W i j) (z : ℤ) (a : Fin d → ℤ)
    (h : ∀ i, SignType.sign (z + ∑ j, a j * W i j) = X i) : X ∈ (pointMatroid x).covectors := by
  let f : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ j, ((a j * k : ℤ) : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).toAffineMap +
      AffineMap.const ℝ _ (z : ℝ)
  refine mem_covectors_pointMatroid.2 ⟨f, fun i => ?_⟩
  have h1 : f (x i) = ((z + ∑ j, a j * W i j : ℤ) : ℝ) := by
    change (∑ j, ((a j * k : ℤ) : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) (x i) +
      (z : ℝ) = _
    rw [LinearMap.sum_apply, add_comm, Int.cast_add, Int.cast_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul,
      mul_assoc, hW]
  rw [h1, sign_intCast_real, h]

end TopComb.Polytopes
