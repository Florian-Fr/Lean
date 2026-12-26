module

public import TopComb.MetricCurves.SphereMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Chapter 2, Section 3: the intrinsic metric of the circle

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 2.3.6, p. 36.

The intrinsic metric is `TauCeti.intrinsicEDist`, the infimum of the lengths of the curves in the
circle.
-/

@[expose] public section

open Set Metric InnerProductGeometry TauCeti
open scoped ENNReal

namespace MetricGeometry

/-- The circle `x² + y² = 1` is the unit sphere of the Euclidean plane. -/
theorem circle_eq_sphere :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} = sphere 0 1 := by
  ext p
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sqrt_eq_one]
  rfl

private theorem one_lt_rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast one_lt_two

/-- **Exercise 2.3.6** (p. 36): the intrinsic metric on the circle `x² + y² = 1` that is induced by
the Euclidean distance is the angular metric: the distance of two points is the angle of the
corresponding vectors. -/
theorem exercise_2_3_6 (p q : {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}) :
    intrinsicEDist p q =
      ENNReal.ofReal (angle (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))) := by
  have key (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : S = sphere 0 1) (p q : S) :
      intrinsicEDist p q =
        ENNReal.ofReal (angle (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))) := by
    subst hS
    exact TopComb.MetricCurves.intrinsicEDist_sphere one_lt_rank p q
  exact key _ circle_eq_sphere p q

/-- **Exercise 2.3.6** (p. 36), in terms of the parameters of the points: the angle of
`(cos s, sin s)` and `(cos t, sin t)` is `|s - t|` if `|s - t| ≤ π`. -/
theorem exercise_2_3_6_param {s t : ℝ} (h : |s - t| ≤ Real.pi) :
    angle (!₂[Real.cos s, Real.sin s]) (!₂[Real.cos t, Real.sin t]) = |s - t| := by
  have hn (s : ℝ) : ‖(!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq]
  have hi : inner ℝ (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2))
      !₂[Real.cos t, Real.sin t] = Real.cos |s - t| := by
    rw [Real.cos_abs, Real.cos_sub]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [angle, hn, hn, hi, mul_one, div_one, Real.arccos_cos (abs_nonneg _) h]

/-- **Exercise 2.3.6** (p. 36) for spheres: the same holds for the unit sphere of an inner product
space of dimension at least `2`. -/
theorem exercise_2_3_6_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x y : sphere (0 : E) 1) :
    intrinsicEDist x y = ENNReal.ofReal (angle (x : E) y) :=
  TopComb.MetricCurves.intrinsicEDist_sphere h x y

end MetricGeometry
