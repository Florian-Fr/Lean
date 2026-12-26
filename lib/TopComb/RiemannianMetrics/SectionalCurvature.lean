module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi

/-!
# Sectional curvature: change of the basis, rotations and products

For tangent vectors `u`, `v` the number `⟪R(u, v)v, u⟫` depends only on the bivector `u ∧ v`, and on
a surface it is the product of the curvature and the square of the area of the parallelogram spanned
by `u` and `v`. The square of this area is `‖u‖² ‖v‖² - ⟪u, v⟫²`.

## Main results

* `inner_curvatureTensor_smul_add_smul`: the behaviour under a linear change of the two vectors.
* `inner_curvatureTensor_eq_of_mem_span`: pairs that span parallelograms of equal areas in the same
  plane have the same number `⟪R(u, v)v, u⟫`.
* `inner_curvatureTensor_eq_sectionalCurvature_mul`: this number is the sectional curvature times
  the square of the area.
* `inner_curvatureTensor_prod`: the sectional curvatures of a product of two manifolds whose
  curvatures at the point are constant.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.3.3.
-/

public section

open Bundle CovariantDerivative Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The curvature form under a change of the two vectors**: for `u' = a u + b v` and
`v' = c u + d v` the number `⟪R(u', v')v', u'⟫` is `(a d - b c)²` times `⟪R(u, v)v, u⟫`. -/
theorem inner_curvatureTensor_smul_add_smul (x : M) (u v : TangentSpace I x) (a b c d : ℝ) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x (a • u + b • v) (c • u + d • v)
        (c • u + d • v)) (a • u + b • v) =
      (a * d - b * c) ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u := by
  have hskew (w z : TangentSpace I x) :
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) z =
        -inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v z) w := by
    rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v w z,
      real_inner_comm]
  have h1 : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v u) u = (0 : ℝ) := by
    linarith [hskew u u]
  have h2 : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) v = (0 : ℝ) := by
    linarith [hskew v v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    (leviCivitaConnection I M).curvatureTensor_self,
    (leviCivitaConnection I M).curvatureTensor_antisymm x v u, LinearMap.neg_apply,
    LinearMap.zero_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_left, inner_zero_left, h1, h2, hskew u v]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The square of the area of the parallelogram spanned by `a u + b v` and `c u + d v`. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq_smul_add_smul (x : M) (u v : TangentSpace I x)
    (a b c d : ℝ) :
    ‖a • u + b • v‖ ^ 2 * ‖c • u + d • v‖ ^ 2 - inner ℝ (a • u + b • v) (c • u + d • v) ^ 2 =
      (a * d - b * c) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v]
  ring

/-- The number `⟪R(u, v)v, u⟫` is the sectional curvature of the plane of `u` and `v`, multiplied by
the square of the area of the parallelogram spanned by `u` and `v`. If the vectors are linearly
dependent, both sides vanish. -/
theorem inner_curvatureTensor_eq_sectionalCurvature_mul (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
  have hdet : (Matrix.gram ℝ ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [sectionalCurvature_apply, ← hdet]
  by_cases h : (Matrix.gram ℝ ![u, v]).det = 0
  · rw [h, mul_zero]
    have hli : ¬LinearIndependent ℝ ![u, v] := fun hli ↦
      Matrix.det_gram_ne_zero_iff_linearIndependent.2 hli h
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨c, hc⟩ := not_forall.mp ((LinearIndependent.pair_iff' hu).not.mp hli)
      rw [← not_not.mp hc]
      simp [(leviCivitaConnection I M).curvatureTensor_self]
  · rw [div_mul_cancel₀ _ h]

/-- **The curvature form depends only on the plane and the area.** If two pairs of vectors in the
same plane span parallelograms with equal areas, then the numbers `⟪R(u, v)v, u⟫` agree. -/
theorem inner_curvatureTensor_eq_of_mem_span (x : M) {u v u' v' : TangentSpace I x}
    (hu : u' ∈ Submodule.span ℝ {u, v}) (hv : v' ∈ Submodule.span ℝ {u, v})
    (h : ‖u'‖ ^ 2 * ‖v'‖ ^ 2 - inner ℝ u' v' ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u' v' v') u' =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [norm_sq_mul_norm_sq_sub_inner_sq_smul_add_smul] at h
  rw [inner_curvatureTensor_smul_add_smul, inner_curvatureTensor_eq_sectionalCurvature_mul x u v,
    mul_left_comm, h]

section Prod

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

open scoped TauCeti

/-- **Sectional curvatures of a product.** Let `M` and `N` have the constant sectional curvatures
`k` and `l` at the points `p.1` and `p.2`. For tangent vectors `u = (u₁, u₂)` and `v = (v₁, v₂)` of
the product, `⟪R(u, v)v, u⟫ = k A₁² + l A₂²`, where `A₁` and `A₂` are the areas of the
parallelograms spanned by the components `u₁, v₁` and `u₂, v₂`. -/
theorem inner_curvatureTensor_prod {p : M × N} {k l : ℝ}
    (hk : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p.1 k)
    (hl : (leviCivitaConnection J N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) p.2 l) (u v : TangentSpace (I.prod J) p) :
    inner ℝ ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p u v v) u =
      k * (‖(tangentSpaceProdEquiv p u).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).1‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 ^ 2) +
      l * (‖(tangentSpaceProdEquiv p u).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).2‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 ^ 2) := by
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    hk.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I),
    hl.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero J)]
  simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1,
    real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2]
  ring

end Prod

end TopComb.RiemannianMetrics
