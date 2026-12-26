module

public import TopComb.CurvatureOfGluings.Overview

/-!
# Chapter 4, Section 1: three rays with a common origin

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Example 4.1.3, pp. 103–104.

The space `R(3)` is the metric bouquet of three copies of the ray `[0, ∞) ⊆ ℝ`, glued at the
point `0`.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.CurvatureOfGluings

namespace MetricGeometry

/-- The origin of the ray `[0, ∞)`. -/
def rayOrigin : Ici (0 : ℝ) := ⟨0, mem_Ici.2 le_rfl⟩

/-- The space `R(ι)`: copies of the ray `[0, ∞)`, one for each index `i : ι`, glued at the
point `0`. -/
abbrev GluedRays (ι : Type*) : Type _ :=
  MetricBouquet fun _ : ι => rayOrigin

/-- The point `s` of the ray with the index `i`. -/
noncomputable abbrev GluedRays.mk {ι : Type*} (i : ι) (s : Ici (0 : ℝ)) : GluedRays ι :=
  MetricBouquet.mk (fun _ : ι => rayOrigin) i s

/-- The metric of `R(ι)`: the distance is `|s - t|` for points `s`, `t` of the same ray and `s + t`
for points of different rays. -/
theorem GluedRays.dist_mk {ι : Type*} (i j : ι) (s t : Ici (0 : ℝ)) :
    dist (mk i s) (mk i t) = |(s : ℝ) - t| ∧ (i ≠ j → dist (mk i s) (mk j t) = (s : ℝ) + t) := by
  refine ⟨by rw [MetricBouquet.dist_mk, Subtype.dist_eq, Real.dist_eq], fun h => ?_⟩
  rw [MetricBouquet.dist_mk_of_ne h, Subtype.dist_eq, Subtype.dist_eq, rayOrigin, dist_zero_right,
    dist_zero_left, Real.norm_of_nonneg s.2, Real.norm_of_nonneg t.2]

private theorem isCATSpace_ray : IsCATSpace 0 (Ici (0 : ℝ)) :=
  isCATSpace_zero_of_convex (convex_Ici 0)

/-- **Example 4.1.3** (p. 103): the space `R(3)` that is obtained from three copies of the ray
`[0, ∞)` by gluing them at the point `0` has nonpositive curvature. The comparison holds for all
triangles, and any two points are joined by a shortest path. -/
theorem example_4_1_3 : CurvatureLE 0 (GluedRays (Fin 3)) ∧ IsCATSpace 0 (GluedRays (Fin 3)) ∧
    IsGeodesicSpace (GluedRays (Fin 3)) := by
  have := isCATSpace_ray
  have h : IsCATSpace 0 (GluedRays (Fin 3)) := isCATSpace_metricBouquet _
  exact ⟨inferInstance, h, h.isGeodesicSpace le_rfl⟩

/-- **Example 4.1.3** (p. 103), addition: the space `R(3)` is not nonnegatively curved. Its
curvature is not bounded below by any real number. -/
theorem example_4_1_3_not_curvatureGE (κ : ℝ) : ¬ CurvatureGE κ (GluedRays (Fin 3)) := by
  have : ∀ _ : Fin 3, IsGeodesicSpace (Ici (0 : ℝ)) := fun _ =>
    isCATSpace_ray.isGeodesicSpace le_rfl
  let p : Ici (0 : ℝ) := ⟨1, mem_Ici.2 zero_le_one⟩
  refine @not_curvatureGE_metricBouquet (Fin 3) (fun _ => Ici (0 : ℝ)) _ (fun _ => rayOrigin)
    this 0 1 2 p p p (fun h => one_ne_zero (congrArg Subtype.val h)) (by decide) (by decide)
    le_rfl ?_ κ
  rw [(GluedRays.dist_mk (0 : Fin 3) 2 p p).2 (by decide), sub_self]
  norm_num [p]

end MetricGeometry
