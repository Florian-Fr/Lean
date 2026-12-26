module

public import TopComb.Globalization.Overview

/-!
# Chapter 4, Section 6: curvature bounds in the large

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 130: 4.6.9.

Curvature at most `κ` in the large is `IsCATSpace κ X`, curvature at least `κ` in the large is
`IsCBBSpace κ X`. The comparison concerns the triangles of perimeter less than `2π / √κ`, and the
definitions contain the existence of shortest paths between points at a distance less than
`π / √κ`. For `κ ≤ 0` there is no condition on perimeters and distances.
-/

@[expose] public section

open TauCeti TopComb.LengthSpaces TopComb.Globalization

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ₁ κ₂ : ℝ}

/-- **Exercise 4.6.9** (p. 130), first part: if `κ₁ > κ₂`, then a space of curvature at most `κ₂` in
the large is a space of curvature at most `κ₁` in the large. -/
theorem exercise_4_6_9_le (hκ : κ₂ < κ₁) [IsCATSpace κ₂ X] : IsCATSpace κ₁ X :=
  IsCATSpace.mono_curvature hκ.le

/-- **Exercise 4.6.9** (p. 130), second part: if `κ₁ > κ₂`, then a space of curvature at least `κ₁`
in the large in which any two points are joined by a shortest path is a space of curvature at least
`κ₂` in the large. The space need not be complete. -/
theorem exercise_4_6_9_ge (hκ : κ₂ < κ₁) [IsGeodesicSpace X] [IsCBBSpace κ₁ X] : IsCBBSpace κ₂ X :=
  isCBBSpace_anti_curvature hκ.le

/-- **Exercise 4.6.9** (p. 130), second part, for complete length spaces. The existence of shortest
paths is not a hypothesis. -/
theorem exercise_4_6_9_ge_complete (hκ : κ₂ < κ₁) [CompleteSpace X] [IsLengthSpace X]
    [IsCBBSpace κ₁ X] : IsCBBSpace κ₂ X :=
  isCBBSpace_anti_curvature_of_completeSpace hκ.le

end MetricGeometry
