module

public import TopComb.MetricVolume.CubeLargeVolume
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Chapter 5, Section 6: the Besikovitch inequality

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.6.2, pp. 205–207:
Theorem 5.6.9 and Exercise 5.6.16.

The cube `[0, 1]ⁿ` is the manifold with corners `Fin n → I` with the model `cubeModel n`, where `I`
is the unit interval. The faces of the `i`-th pair are `{x | x i = 0}` and `{x | x i = 1}`. The
distance of a Riemannian metric is `riemannianEDist`, the infimum of the lengths of curves in the
cube, and the volume is `TauCeti.riemannianVolume`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Metric TauCeti TopComb.MetricVolume
open scoped ENNReal Manifold ContDiff unitInterval

namespace MetricGeometry

/-- **Theorem 5.6.9** (p. 205), the Besikovitch inequality: for a Riemannian metric on the cube, the
product of the distances of the opposite faces is at most the volume. The metric is only assumed to
be continuous. -/
theorem theorem_5_6_9 {n : ℕ}
    [RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)]
    [IsContinuousRiemannianBundle (Fin n → EuclideanSpace ℝ (Fin 1))
      (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)] :
    ∏ i, ⨅ (x : Fin n → I) (_ : x i = 0) (y : Fin n → I) (_ : y i = 1),
        riemannianEDist (cubeModel n) x y ≤
      riemannianVolume (cubeModel n) (Fin n → I) univ :=
  prod_iInf_riemannianEDist_faces_le_riemannianVolume

/-- **Theorem 5.6.9** (p. 205) for metric spaces: if the points of the `i`-th pair of opposite faces
of a continuous image of the cube have distance at least `rᵢ`, then its `n`-dimensional Hausdorff
measure is at least the product of the `rᵢ`. The measure `μH[n]` is normalized by the cube with the
supremum distance. -/
theorem theorem_5_6_9_metric {n : ℕ} {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {h : (Fin n → I) → X} (hh : Continuous h) {r : Fin n → ℝ≥0∞}
    (hr : ∀ i x y, x i = 0 → y i = 1 → r i ≤ edist (h x) (h y)) :
    ∏ i, r i ≤ μH[n] (range h) :=
  prod_le_hausdorffMeasure_range hh hr

/-- **Exercise 5.6.16** (p. 207): for every `C` and every `n ≥ 2` there is a smooth Riemannian
metric on the cube for which the Hausdorff distance of any two opposite faces, with respect to the
Riemannian distance, is less than `1` and the volume is greater than `C`. -/
theorem exercise_5_6_16 {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ g : ContMDiffRiemannianMetric (cubeModel n) ∞ (Fin n → EuclideanSpace ℝ (Fin 1))
        (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x),
      letI : RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      letI : PseudoEMetricSpace (Fin n → I) := .ofRiemannianMetric (cubeModel n) (Fin n → I)
      (∀ i, hausdorffEDist {x : Fin n → I | x i = 0} {x | x i = 1} < 1) ∧
        ENNReal.ofReal C < riemannianVolume (cubeModel n) (Fin n → I) univ := by
  obtain ⟨g, hg, hC⟩ := exists_cubeMetric_lt_riemannianVolume hn (C := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top
  refine ⟨g, fun i ↦ ?_, hC⟩
  let : RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace (Fin n → I) := .ofRiemannianMetric (cubeModel n) (Fin n → I)
  have h : hausdorffEDist {x : Fin n → I | x i = 0} {x | x i = 1} ≤ 2⁻¹ := by
    refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨y, hy, hxy⟩ := (hg i).1 x hx
      exact ⟨y, hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := (hg i).2 x hx
      exact ⟨y, hy, hxy⟩
  exact h.trans_lt (ENNReal.inv_lt_one.2 (by norm_num))

end MetricGeometry
