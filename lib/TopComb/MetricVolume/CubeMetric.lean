module

public import TopComb.MetricVolume.Besikovitch
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Riemannian metrics on the cube

The cube `[0, 1]ⁿ` is a manifold with corners, the product of `n` copies of the unit interval, with
the model `cubeModel n`.

* `prod_iInf_riemannianEDist_faces_le_riemannianVolume`: the **Besikovitch inequality** for a
  continuous Riemannian metric on the cube: the volume is at least the product of the distances of
  the opposite faces. This is Theorem 5.6.9 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
  Geometry* (2001).
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module TauCeti
open scoped ENNReal NNReal Manifold Topology unitInterval

namespace TopComb.MetricVolume

/-- The model of the cube `[0, 1]ⁿ` as a manifold with corners: the product of `n` half-lines. -/
noncomputable abbrev cubeModel (n : ℕ) :
    ModelWithCorners ℝ (Fin n → EuclideanSpace ℝ (Fin 1))
      (ModelPi fun _ : Fin n ↦ EuclideanHalfSpace 1) :=
  ModelWithCorners.pi fun _ : Fin n ↦ 𝓡∂ 1

variable {n : ℕ}

theorem finrank_cubeModel : finrank ℝ (Fin n → EuclideanSpace ℝ (Fin 1)) = n := by
  simp [Module.finrank_pi_fintype]

section Besikovitch

variable [RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)]
  [IsContinuousRiemannianBundle (Fin n → EuclideanSpace ℝ (Fin 1))
    (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)]

/-- The **Besikovitch inequality**: for a continuous Riemannian metric on the cube `[0, 1]ⁿ`, if the
Riemannian distance between points of the `i`-th pair of opposite faces is at least `rᵢ`, then the
Riemannian volume of the cube is at least `∏ᵢ rᵢ`. -/
theorem prod_le_riemannianVolume_cube {r : Fin n → ℝ≥0∞}
    (hr : ∀ i (x y : Fin n → I), x i = 0 → y i = 1 → r i ≤ riemannianEDist (cubeModel n) x y) :
    ∏ i, r i ≤ riemannianVolume (cubeModel n) (Fin n → I) univ := by
  let : EMetricSpace (Fin n → I) := .ofRiemannianMetric (cubeModel n) (Fin n → I)
  have h := prod_le_riemannianVolume_range (J := cubeModel n) (h := id) finrank_cubeModel
    continuous_id hr
  rwa [range_id] at h

/-- The **Besikovitch inequality**: for a continuous Riemannian metric on the cube `[0, 1]ⁿ`, the
product of the Riemannian distances of the opposite faces is at most the Riemannian volume of the
cube. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.6.9.) -/
theorem prod_iInf_riemannianEDist_faces_le_riemannianVolume :
    ∏ i, ⨅ (x : Fin n → I) (_ : x i = 0) (y : Fin n → I) (_ : y i = 1),
        riemannianEDist (cubeModel n) x y ≤
      riemannianVolume (cubeModel n) (Fin n → I) univ :=
  prod_le_riemannianVolume_cube fun _ x y hx hy ↦ (iInf₂_le x hx).trans (iInf₂_le y hy)

end Besikovitch

end TopComb.MetricVolume
