module

public import TopComb.TransformationGroups.CircleDegrees.DirectSums
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Odd self-maps of spheres of every odd degree

For `n ≥ 2` and an odd integer `d` there is a self-map `α` of `Sⁿ` of degree `d` with
`α(-x) = -α(x)` that fixes the north pole (`TopComb.exists_odd_sphereMap_sphereDegree_eq`): the join
of the power map `z ↦ zᵈ` of the unit circle with the identity of a sphere `Sⁿ⁻²`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti

namespace TopComb

namespace RadialMap

/-- The radial extension of the power map with an odd exponent is odd. -/
theorem pow_neg_of_odd {d : ℤ} (hd : Odd d) (z : ℂ) : pow d (-z) = -pow d z := by
  have h := pow_mul d (-1 : Circle) z
  rwa [Circle.coe_neg, Circle.coe_one, hd.neg_one_zpow, neg_one_mul, neg_one_mul] at h

/-- The power map of `ℂ` plus the identity of `ℝⁿ⁺¹` has degree `d`. -/
theorem degree_pow_prod_id (d : ℤ) (n : ℕ) :
    ((pow d).prod (id (EuclideanSpace ℝ (Fin (n + 1))))).degree = d := by
  have hC : 2 ≤ finrank ℝ ℂ := Complex.finrank_real_complex.ge
  rcases n with _ | n
  · have e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (0 + 1)) :=
      ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by simp))).repr
    refine Eq.trans (degree_conj (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℂ) e)
      ((pow d).prod (id ℝ)) _ fun x ↦ rfl) ?_
    rw [degree_prod_id_real hC, degree_pow]
  · rw [degree_prod hC (by simp), degree_pow, degree_id, mul_one]

end RadialMap

open RadialMap in
/-- **Odd self-maps of every odd degree.** For every odd integer `d` there is an odd self-map of
`Sⁿ⁺²` of degree `d` that fixes the north pole. -/
theorem exists_odd_sphereMap_sphereDegree_eq (n : ℕ) {d : ℤ} (hd : Odd d) :
    ∃ α : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1),
      (∀ x, α (-x) = -α x) ∧ α (sphereNorthPole (n + 2)) = sphereNorthPole (n + 2) ∧
        α.sphereDegree = d := by
  let W := WithLp 2 (ℂ × EuclideanSpace ℝ (Fin (n + 1)))
  let E := EuclideanSpace ℝ (Fin (n + 2 + 1))
  let R : RadialMap W W := (pow d).prod (RadialMap.id _)
  -- An isometry `W ≃ E` that sends a unit vector `w` with first coordinate `0` to the north pole.
  let u : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let w : W := WithLp.toLp 2 (0, u)
  have hw : ‖w‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [w, u]
  have e₀ : W ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ W).reindex (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
    omega))).repr
  let N : E := sphereNorthPole (n + 2)
  have hN : ‖e₀ w‖ = ‖N‖ := by
    rw [e₀.norm_map, hw]
    exact (norm_eq_of_mem_sphere (sphereNorthPole (n + 2))).symm
  let e : W ≃ₗᵢ[ℝ] E := e₀.trans (Submodule.reflection (Submodule.span ℝ {e₀ w - N})ᗮ)
  have he : e w = N := Submodule.reflection_sub hN
  let A : RadialMap E E := ((ofIsometry e).comp R).comp (ofIsometry e.symm)
  have hA (x : E) : A x = e (R (e.symm x)) := rfl
  refine ⟨A.sphereMap, fun x ↦ Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · change A (-(x : E)) = -A x
    have h : R (-e.symm x) = -R (e.symm x) :=
      congrArg (WithLp.toLp 2) (Prod.ext (pow_neg_of_odd hd _) rfl)
    rw [hA, hA, map_neg e.symm, h, map_neg e]
  · change A N = N
    have h : R w = w := congrArg (WithLp.toLp 2) (Prod.ext (RadialMap.map_zero (pow d)) rfl)
    rw [hA, ← he, e.symm_apply_apply, h]
  · rw [← degree_eq_sphereDegree]
    refine (degree_conj e R A fun x ↦ ?_).trans (degree_pow_prod_id d n)
    rw [hA, e.symm_apply_apply]

end TopComb
