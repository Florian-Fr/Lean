module

public import TopComb.TangentCones.ConeBase

/-!
# Chapter 8, Section 2: tangent cones and spaces of directions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.2.1, Remark 8.2.6, p. 276.

The remark is stated here for geodesically complete, locally compact spaces with curvature bounded
above. The space of directions is `SpaceOfDirections p`, and `TangentCone p` is the Euclidean cone
over it with the origin `apex`.
-/

@[expose] public section

open TopComb.LengthSpaces TopComb.MetricCones.KCone TopComb.MetricAngles TopComb.NormalBalls
open TopComb.PointedConvergence TopComb.TangentCones

namespace MetricGeometry

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Remark 8.2.6** (p. 276): the Gromov-Hausdorff tangent cone is the cone over the space of
directions. The spaces are geodesically complete and locally compact, with curvature bounded
above. -/
theorem remark_8_2_6 [IsGeodesicallyComplete X] [LocallyCompactSpace X] [CurvatureBoundedAbove X]
    (p : X) : IsTangentCone p (apex : TangentCone p) :=
  isTangentCone_apex p

/-- **Remark 8.2.6** (p. 276), the same information: for all metric spaces the cones over the spaces
of directions at `p` and `q` are isometric by a map that preserves the origins if and only if the
spaces of directions are isometric. -/
theorem remark_8_2_6_information {p : X} {q : Y} :
    PointedIsometric (apex : TangentCone p) (apex : TangentCone q) ↔
      Nonempty (SpaceOfDirections p ≃ᵢ SpaceOfDirections q) :=
  pointedIsometric_tangentCone_iff

end MetricGeometry
