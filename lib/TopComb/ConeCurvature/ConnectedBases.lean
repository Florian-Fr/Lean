module

public import TopComb.ConeCurvature.LengthSpaceBase
public import TopComb.Globalization.ExceptionalSpaces
import TopComb.Globalization.Diameter

/-!
# Lower curvature bounds for cones over length spaces

* `isCBBSpace_kCone_iff_connected`: **the theorem on cones for a base with an intrinsic metric.**
  The cone over a length space `X` has curvature at least `κ` if and only if `X` consists of two
  points (at infinite distance), or `X` is connected, has curvature at least `1` in the large, and
  all triangles have perimeter at most `2π`.
* `isCBBSpace_kCone_iff_isAlexandrov`: for a complete length space with finite distances the
  condition is that `X` is an Alexandrov space of curvature at least `1`.
* `perimeter_le_two_pi`: **in a complete length space of curvature at least `1`, in the local sense,
  the condition on the perimeters is satisfied except for some one-dimensional spaces**: the line,
  the half-line, the segments longer than `π` and the circles longer than `2π`.
* `curvatureGE_kCone_iff_not_isExceptional`: so the cone over a complete geodesic space has
  curvature at least `κ` if and only if the base has curvature at least `1` and is not one of these
  spaces.

For `κ = 0` these are Theorem 4.7.1 (3) and Remark 4.7.2 of D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001).
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.LengthStructures
open TopComb.AlexandrovSpaces TopComb.Globalization
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

variable {κ : ℝ}

/-- Two points that form a length space have infinite distance. -/
theorem edist_eq_top_of_pair {X : Type*} [EMetricSpace X] [IsLengthSpace X] {x y : X} (hxy : x ≠ y)
    (h : ∀ z, z = x ∨ z = y) : edist x y = ⊤ := by
  by_contra hfin
  have : Finite X := Set.finite_univ_iff.1 ((Set.toFinite {x, y}).subset fun z _ => h z)
  have : DiscreteTopology X := Finite.instDiscreteTopology
  have h1 : y ∈ finiteComponent x := mem_finiteComponent.2 hfin
  rw [← connectedComponent_eq_finiteComponent, connectedComponent_eq_singleton] at h1
  exact hxy (mem_singleton_iff.1 h1).symm

/-- **The theorem on cones for lower curvature bounds, for length spaces** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (3) for `κ = 0`): the cone over `X`
has curvature at least `κ` if and only if `X` consists of two points, or `X` is connected and has
curvature at least `1` in the large and all triangles have perimeter at most `2π`. -/
theorem isCBBSpace_kCone_iff_connected {X : Type*} [EMetricSpace X] [IsLengthSpace X] :
    IsCBBSpace κ (KCone κ X) ↔ (∃ x y : X, x ≠ y ∧ ∀ z, z = x ∨ z = y) ∨
      (PreconnectedSpace X ∧ (∀ x : X, IsCBBSpace 1 (finiteComponent x)) ∧
        ∀ x y z : X, edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π)) := by
  rw [isCBBSpace_kCone_iff_finiteComponent]
  refine or_congr ⟨?_, ?_⟩ ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨x, y, ?_, h2⟩
    rintro rfl
    simp at h1
  · rintro ⟨x, y, h1, h2⟩
    exact ⟨x, y, by rw [edist_eq_top_of_pair h1 h2]; exact ENNReal.ofReal_lt_top, h2⟩
  · refine preconnectedSpace_iff_connectedComponent.2 fun x => eq_univ_of_forall fun y => ?_
    rw [connectedComponent_eq_finiteComponent, mem_finiteComponent]
    exact ((edist_le_pi_of_perimeter h.2 x y).trans_lt ENNReal.ofReal_lt_top).ne

/-- **The cone over a complete length space `X` has curvature at least `κ` if and only if `X` is an
Alexandrov space of curvature at least `1`**, that is, a geodesic space with the comparison for all
triangles and distances at most `π`. -/
theorem isCBBSpace_kCone_iff_isAlexandrov {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsLengthSpace X] : IsCBBSpace κ (KCone κ X) ↔ IsAlexandrov 1 X := by
  have hpair (x y : X) (h1 : x ≠ y) (h2 : ∀ z, z = x ∨ z = y) : False :=
    edist_ne_top x y (edist_eq_top_of_pair h1 h2)
  rw [isCBBSpace_kCone_iff_metricSpace]
  constructor
  · rintro (⟨x, y, h1, h2⟩ | ⟨h1, h2⟩)
    · refine (hpair x y ?_ h2).elim
      rintro rfl
      rw [dist_self] at h1
      exact pi_pos.not_gt h1
    · refine (isAlexandrov_iff_of_pos one_pos).2 ⟨inferInstance, ?_, h1, fun x y => ?_⟩
      · rcases isGeodesicSpace_or_pair h2 with h | ⟨x, y, h3, h4⟩
        · exact h
        · refine (hpair x y ?_ h4).elim
          rintro rfl
          rw [dist_self] at h3
          exact pi_pos.ne h3
      · have := h2 x y x
        rw [dist_self, dist_comm y x] at this
        rw [sqrt_one, div_one]
        linarith
  · intro h
    refine .inr ⟨h.toIsCBBSpace, fun x y z => ?_⟩
    have := IsAlexandrov.perimeter_le 1 x y z
    rwa [sqrt_one, one_mul] at this

/-- **The condition on the perimeters** is satisfied in all complete length spaces of curvature at
least `1`, in the local sense, except for the line, the half-line, the segments longer than `π` and
the circles longer than `2π` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Remark 4.7.2). -/
theorem perimeter_le_two_pi {X : Type*} [MetricSpace X] [CompleteSpace X] [IsLengthSpace X]
    [CurvatureGE 1 X] (h : ¬ IsExceptional 1 X) (x y z : X) :
    dist x y + dist y z + dist z x ≤ 2 * π := by
  simpa using perimeter_le_of_forall_nhds one_pos (exists_quadrupleOn_of_curvatureGE 1) h x y z

/-- The four kinds of exceptional spaces do not satisfy the condition on the perimeters. -/
theorem exists_two_pi_lt_perimeter {X : Type*} [MetricSpace X] (h : IsExceptional 1 X) :
    ∃ x y z : X, 2 * π < dist x y + dist y z + dist z x := by
  obtain ⟨x, y, h1⟩ := h.exists_lt_dist
  refine ⟨x, y, x, ?_⟩
  rw [sqrt_one, div_one] at h1
  rw [dist_self, dist_comm y x]
  linarith

/-- **The cone over a complete geodesic space `X` has curvature at least `κ` if and only if `X` has
curvature at least `1`, in the local sense, and is not one of the exceptional one-dimensional
spaces.** -/
theorem curvatureGE_kCone_iff_not_isExceptional {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsGeodesicSpace X] :
    CurvatureGE κ (KCone κ X) ↔ CurvatureGE 1 X ∧ ¬ IsExceptional 1 X := by
  rw [curvatureGE_kCone_iff, ← isCBBSpace_kCone_iff (κ := κ), isCBBSpace_kCone_iff_isAlexandrov,
    isAlexandrov_iff_curvatureGE]

end TopComb.ConeCurvature
