module

public import TopComb.AlexandrovDirections.Compactness

/-!
# Chapter 8, Section 2: tangent cones for curvature bounded below

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.2.1, Remark 8.2.6, p. 276.

The remark is stated here for finite-dimensional Alexandrov spaces, the spaces with `IsAlexandrov k
X` and finite Hausdorff dimension. The statement for curvature bounded above is
`MetricGeometry.remark_8_2_6`.
-/

@[expose] public section

open Set TopComb.AlexandrovSpaces TopComb.MetricCones.KCone TopComb.PointedConvergence
open TopComb.TangentCones

namespace MetricGeometry

variable (k : ℝ) in
/-- **Remark 8.2.6** (p. 276) for curvature bounded below: at a point of a finite-dimensional
Alexandrov space the Gromov-Hausdorff tangent cone is the cone over the space of directions. -/
theorem remark_8_2_6_alexandrov {X : Type*} [MetricSpace X] [H : IsAlexandrov k X]
    (hX : dimH (univ : Set X) ≠ ⊤) (p : X) : IsTangentCone p (apex : TangentCone p) :=
  H.isTangentCone_apex k hX p

end MetricGeometry
