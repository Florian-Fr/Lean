module

public import TopComb.ConeCurvature.Overview

/-!
# Chapter 4, Sections 1 and 2: cones over circles and segments

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 103–106 and 111: 4.1.4, 4.1.6,
4.1.7, 4.2.13.

The circle of length `L > 0` is `AddCircle L`, the segment of length `L ≥ 0` is `Set.Icc 0 L`, and
the cone is `KCone 0 X`. A bound for a cone in the sense of small triangles implies the bound for
all triangles (`remark_4_7_3`).
-/

@[expose] public section

open Real Set TopComb.LengthSpaces TopComb.MetricCones TopComb.ConeCurvature

namespace MetricGeometry

variable {L : ℝ}

/-- **Example 4.1.4** (p. 103): the cone over a circle of length `L` is nonnegatively curved if
`L ≤ 2π` and nonpositively curved if `L ≥ 2π`. -/
theorem example_4_1_4 (hL : 0 < L) :
    (L ≤ 2 * π → CurvatureGE 0 (KCone 0 (AddCircle L))) ∧
      (2 * π ≤ L → CurvatureLE 0 (KCone 0 (AddCircle L))) :=
  ⟨(curvatureGE_kCone_addCircle_iff 0 hL).2, (curvatureLE_kCone_addCircle_iff 0 hL).2⟩

/-- **Remark 4.1.6** (p. 105): if the cone over a circle of length `L` is nonnegatively curved, then
`L ≤ 2π`; if it is nonpositively curved, then `L ≥ 2π`. -/
theorem remark_4_1_6 (hL : 0 < L) :
    (CurvatureGE 0 (KCone 0 (AddCircle L)) → L ≤ 2 * π) ∧
      (CurvatureLE 0 (KCone 0 (AddCircle L)) → 2 * π ≤ L) :=
  ⟨(curvatureGE_kCone_addCircle_iff 0 hL).1, (curvatureLE_kCone_addCircle_iff 0 hL).1⟩

/-- **Exercise 4.1.7 (1)** (p. 106): the cone over a segment is nonpositively curved. -/
theorem exercise_4_1_7_1 (L : ℝ) : CurvatureLE 0 (KCone 0 (Icc 0 L)) :=
  have := isCATSpace_kCone_of_ordConnected 0 (ordConnected_Icc (a := (0 : ℝ)) (b := L))
  inferInstance

/-- **Exercise 4.1.7 (2)** (p. 106): the cone over a segment of length `L` is nonnegatively curved
if and only if `L ≤ π`. -/
theorem exercise_4_1_7_2 (hL : 0 ≤ L) : CurvatureGE 0 (KCone 0 (Icc 0 L)) ↔ L ≤ π :=
  curvatureGE_kCone_Icc_iff 0 hL

/-- **Lemma 4.2.13** (p. 111): the cone over a circle is nonpositively curved if and only if the
length of the circle is at least `2π`, and nonnegatively curved if and only if the length is at most
`2π`. -/
theorem lemma_4_2_13 (hL : 0 < L) :
    (CurvatureLE 0 (KCone 0 (AddCircle L)) ↔ 2 * π ≤ L) ∧
      (CurvatureGE 0 (KCone 0 (AddCircle L)) ↔ L ≤ 2 * π) :=
  ⟨curvatureLE_kCone_addCircle_iff 0 hL, curvatureGE_kCone_addCircle_iff 0 hL⟩

end MetricGeometry
