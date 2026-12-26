module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 10, Section 2: products

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 354: 10.2.1.

Alexandrov spaces of curvature at least `k` are given by `TopComb.AlexandrovSpaces.IsAlexandrov k X`
(complete spaces with the comparison for all triangles); the local bound is `CurvatureGE k X`. The
direct product is `WithLp 2 (X × Y)`.
-/

@[expose] public section

open TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.ModelSpaces

namespace MetricGeometry

/-- **Example 10.2.1** (p. 354): let `k ≤ 0`. The direct product of two Alexandrov spaces of
curvature at least `k` is an Alexandrov space of curvature at least `k`. The same holds for the
local bound without completeness. -/
theorem example_10_2_1 (X Y : Type*) [MetricSpace X] [MetricSpace Y] {k : ℝ} (hk : k ≤ 0) :
    (IsAlexandrov k X → IsAlexandrov k Y → IsAlexandrov k (WithLp 2 (X × Y))) ∧
      (CurvatureGE k X → CurvatureGE k Y → CurvatureGE k (WithLp 2 (X × Y))) :=
  ⟨fun _ _ => isAlexandrov_prod X Y hk, fun _ _ => curvatureGE_prod X Y hk⟩

/-- **After Example 10.2.1** (p. 354): if the direct product of two length spaces has curvature at
least `k > 0`, then one of the factors has at most one point. -/
theorem example_10_2_1_positive {X Y : Type*} [MetricSpace X] [MetricSpace Y] [IsLengthSpace X]
    [IsLengthSpace Y] {k : ℝ} (hk : 0 < k) [CurvatureGE k (WithLp 2 (X × Y))] :
    Subsingleton X ∨ Subsingleton Y :=
  have := preconnectedSpace_of_isLengthSpace X
  have := preconnectedSpace_of_isLengthSpace Y
  subsingleton_of_curvatureGE_prod hk

end MetricGeometry
