module

public import TopComb.KTheory.Clutching.Sphere
public import TopComb.KTheory.EquivariantPeriodicity.SphereKernel

/-!
# The parametrization of the 2-sphere as the projective line

Each parameter `s` gives a unit vector `(s₀, s₁)` of `ℂ²`. The map `SphereKernel.toSphere` sends
`s` to the point `(2 Re (s₀ s̄₁), 2 Im (s₀ s̄₁), |s₀|² - |s₁|²)` of the 2-sphere, which corresponds
to the line through `(s₀, s₁)`. Two parameters with `|⟨s, t⟩| = 1` have the same image
(`SphereKernel.toSphere_eq_of_norm_pairing`).
-/

@[expose] public section

noncomputable section

open Complex Metric
open scoped ComplexConjugate

namespace TopComb.SphereKernel

open KTheory (Sphere2)

/-- The vector `(2 Re (s₀ s̄₁), 2 Im (s₀ s̄₁), |s₀|² - |s₁|²)`. -/
def toSphereVec (s : Param) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (coordZero s * conj (coordOne s)).re,
    2 * (coordZero s * conj (coordOne s)).im, normSq (coordZero s) - normSq (coordOne s)]

theorem normSq_add_normSq (s : Param) : normSq (coordZero s) + normSq (coordOne s) = 1 := by
  have h := pairing_self s
  rw [pairing, mul_conj, mul_conj] at h
  exact_mod_cast h

theorem toSphereVec_mem (s : Param) : toSphereVec s ∈ sphere (0 : _) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (2 * (coordZero s * conj (coordOne s)).re) ^ 2 +
    (2 * (coordZero s * conj (coordOne s)).im) ^ 2 +
      (normSq (coordZero s) - normSq (coordOne s)) ^ 2 = 1 ^ 2
  have h := normSq_add_normSq s
  have h1 : (coordZero s * conj (coordOne s)).re ^ 2 + (coordZero s * conj (coordOne s)).im ^ 2 =
      normSq (coordZero s) * normSq (coordOne s) := by
    rw [← normSq_conj (coordOne s), ← map_mul, normSq_apply]
    ring
  linear_combination 4 * h1 + (normSq (coordZero s) + normSq (coordOne s) + 1) * h

/-- The parametrization of the 2-sphere by the unit vectors of `ℂ²`. -/
def toSphere (s : Param) : Sphere2 := ⟨toSphereVec s, toSphereVec_mem s⟩

theorem continuous_toSphere : Continuous toSphere := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  have h0 := continuous_coordZero
  have h1 := continuous_coordOne
  have h2 := continuous_conj
  have h3 := continuous_normSq
  have h4 := continuous_re
  have h5 := continuous_im
  have h6 : Continuous fun s ↦ coordZero s * conj (coordOne s) := h0.mul (h2.comp h1)
  fin_cases i
  · exact continuous_const.mul (h4.comp h6)
  · exact continuous_const.mul (h5.comp h6)
  · exact (h3.comp h0).sub (h3.comp h1)

/-- Two parameters with `|⟨s, t⟩| = 1` give the same point of the 2-sphere. -/
theorem toSphere_eq_of_norm_pairing {s t : Param} (h : ‖pairing s t‖ = 1) :
    toSphere s = toSphere t := by
  set c := pairing s t with hc
  have hcc : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, h]; norm_num
  have hs := pairing_self s
  have ht := pairing_self t
  have hc' : conj c = pairing t s := conj_pairing s t
  -- the vector `s - ⟨s, t⟩ t` has length zero
  have h1 : (coordZero s - c * coordZero t) * conj (coordZero s - c * coordZero t) +
      (coordOne s - c * coordOne t) * conj (coordOne s - c * coordOne t) = 0 := by
    simp only [map_sub, map_mul]
    rw [pairing] at hs ht hc hc'
    linear_combination hs + conj c * hc + c * hc' + (c * conj c) * ht - hcc
  rw [mul_conj, mul_conj] at h1
  have h2 : normSq (coordZero s - c * coordZero t) + normSq (coordOne s - c * coordOne t) = 0 := by
    exact_mod_cast h1
  have h3 : coordZero s = c * coordZero t := sub_eq_zero.1 (normSq_eq_zero.1 (by
    linarith [normSq_nonneg (coordZero s - c * coordZero t),
      normSq_nonneg (coordOne s - c * coordOne t)]))
  have h4 : coordOne s = c * coordOne t := sub_eq_zero.1 (normSq_eq_zero.1 (by
    linarith [normSq_nonneg (coordZero s - c * coordZero t),
      normSq_nonneg (coordOne s - c * coordOne t)]))
  have h5 : coordZero s * conj (coordOne s) = coordZero t * conj (coordOne t) := by
    rw [h3, h4, map_mul]
    linear_combination coordZero t * conj (coordOne t) * hcc
  have h6 : normSq c = 1 := by rw [normSq_eq_norm_sq, h, one_pow]
  refine Subtype.ext ?_
  change toSphereVec s = toSphereVec t
  rw [toSphereVec, toSphereVec, h5, h3, h4, map_mul, map_mul, h6, one_mul, one_mul]

end TopComb.SphereKernel
