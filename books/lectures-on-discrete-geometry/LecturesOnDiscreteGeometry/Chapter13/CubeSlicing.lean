module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TopComb.CubeSlicing.CubeAndBall

/-!
# Chapter 13: Hyperplane sections of the cube

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1, p. 313.
-/

public section

open MeasureTheory Module Set Filter Metric

namespace LecturesOnDiscreteGeometry

/-- **Ball's theorem on sections of the cube** (p. 313). The section of the unit cube `[0, 1]^n` by
a hyperplane has `(n - 1)`-dimensional volume at most `√2`. For `n ≥ 2` there is a hyperplane for
which the volume is `√2`. -/
theorem page_313_cube_sections (n : ℕ) :
    (∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ H.direction + 1 = n →
      μHE[n - 1] ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ H) ≤
        ENNReal.ofReal √2) ∧
    (2 ≤ n → ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ ∃ t : ℝ,
      μHE[n - 1] ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩
        {x | inner ℝ u x = t}) = ENNReal.ofReal √2) := by
  refine ⟨fun H hH ↦ TopComb.CubeSlicing.euclideanHausdorffMeasure_cube_inter_affineSubspace_le hH,
    fun hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun h ↦ ?_, 1, ?_⟩
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x 0) h
  · simpa [inner_add_left, EuclideanSpace.inner_single_left] using
      TopComb.CubeSlicing.euclideanHausdorffMeasure_cube_inter_diagonal m

/-- **The cube and a ball as an example for the problem of Busemann and Petty** (p. 313). In every
sufficiently high dimension there is a ball with centre `0` whose sections by hyperplanes through
`0` all have larger volume than those of the cube `[-1/2, 1/2]^n`, while the volume of the ball is
smaller than that of the cube. -/
theorem page_313_cube_and_ball : ∀ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
    (∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L + 1 = n →
      volume {x : L | ∀ i, (x : EuclideanSpace ℝ (Fin n)) i ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} <
        volume {x : L | (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 r}) ∧
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) <
      volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} := by
  simpa only [TopComb.CubeSlicing.centeredCube, mem_univ_pi] using
    TopComb.CubeSlicing.eventually_exists_ball_sections_gt_cube

end LecturesOnDiscreteGeometry
