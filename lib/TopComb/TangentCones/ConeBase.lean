module

public import TopComb.TangentCones.RadialBalls
import Mathlib.Tactic.Linarith

/-!
# The base of a Euclidean cone is determined by the cone

* `pointedIsometric_apex_iff`: two metric spaces of diameter at most `π` are isometric if and only
  if the Euclidean cones over them are isometric by a map that sends the apex to the apex.
* `pointedIsometric_tangentCone_iff`: the case of spaces of directions.
* `nonempty_spaceOfDirections_isometryEquiv`: hence in geodesically complete, locally compact spaces
  with curvature bounded above the Gromov-Hausdorff tangent cone determines the space of directions.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Remark 8.2.6.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.NormalBalls TopComb.PointedConvergence

namespace TopComb.TangentCones

section Cones

variable {A B : Type*} [MetricSpace A] [MetricSpace B]

private theorem zero_mul_le (r : ℝ) : √0 * r ≤ π := by simp [pi_pos.le]

/-- An isometry of cones that preserves the apex preserves the points at distance `1`. -/
private theorem exists_eq_mk (e : KCone 0 A ≃ᵢ KCone 0 B) (he : e apex = apex) (a : A) :
    ∃ b, e (mk 0 1 a) = mk 0 1 b := by
  have h1 : radius (e (mk 0 1 a)) = 1 := by
    rw [← dist_apex_right, ← he, e.dist_eq, dist_apex_right, radius_mk zero_le_one (zero_mul_le 1)]
  rcases (e (mk 0 1 a)).eq_apex_or_eq_coapex_or_exists with h | h | ⟨r, b, hr, -, h⟩
  · rw [h, radius_apex] at h1
    exact absurd h1 zero_ne_one
  · rw [h, radius_coapex, sqrt_zero, div_zero] at h1
    exact absurd h1 zero_ne_one
  · rw [h, radius_mk hr.le (zero_mul_le r)] at h1
    exact ⟨b, by rw [h, h1]⟩

private theorem dist_eq_of_eq_mk (hA : ∀ x y : A, dist x y ≤ π) (hB : ∀ x y : B, dist x y ≤ π)
    (e : KCone 0 A ≃ᵢ KCone 0 B) {a a' : A} {b b' : B} (h : e (mk 0 1 a) = mk 0 1 b)
    (h' : e (mk 0 1 a') = mk 0 1 b') : dist b b' = dist a a' := by
  have h1 := e.dist_eq (mk 0 1 a) (mk 0 1 a')
  have h2 : √0 * 1 < π := by simp [pi_pos]
  rw [h, h', dist_mk_mk zero_le_one h2.le zero_le_one h2.le,
    dist_mk_mk zero_le_one h2.le zero_le_one h2.le, angDist_eq_dist (hA _ _),
    angDist_eq_dist (hB _ _)] at h1
  exact (sideDist_inj one_pos h2 one_pos h2 ⟨dist_nonneg, hB _ _⟩ ⟨dist_nonneg, hA _ _⟩).1 h1

/-- **The base is determined by the cone**: two metric spaces of diameter at most `π` are isometric
if and only if the Euclidean cones over them are isometric by a map that sends the apex to the
apex. -/
theorem pointedIsometric_apex_iff (hA : ∀ x y : A, dist x y ≤ π) (hB : ∀ x y : B, dist x y ≤ π) :
    PointedIsometric (apex : KCone 0 A) (apex : KCone 0 B) ↔ Nonempty (A ≃ᵢ B) := by
  constructor
  · rintro ⟨e, he⟩
    have he' : e.symm apex = apex := by rw [← he, e.symm_apply_apply]
    choose f hf using exists_eq_mk e he
    choose g hg using exists_eq_mk e.symm he'
    have hfi : Isometry f := .of_dist_eq fun a a' => dist_eq_of_eq_mk hA hB e (hf a) (hf a')
    refine ⟨IsometryEquiv.mk' f g (fun b => ?_) hfi⟩
    have h1 : e (mk 0 1 (g b)) = mk 0 1 b := by rw [← hg, e.apply_symm_apply]
    exact dist_le_zero.1 ((dist_eq_of_eq_mk hA hB e (hf (g b)) h1).trans (dist_self _)).le
  · rintro ⟨e⟩
    have h1 (x y : A) : angDist (e x) (e y) = angDist x y := by
      rw [angDist_eq_dist (hA x y), angDist_eq_dist (hB _ _), e.dist_eq]
    have h2 (x y : B) : angDist (e.symm x) (e.symm y) = angDist x y := by
      rw [angDist_eq_dist (hA _ _), angDist_eq_dist (hB x y), e.symm.dist_eq]
    refine ⟨IsometryEquiv.mk' (map e fun x y => (h1 x y).le)
      (map e.symm fun x y => (h2 x y).le) (fun w => ?_) (isometry_map h1),
      map_apex fun x y => (h1 x y).le⟩
    rcases w.eq_apex_or_eq_coapex_or_exists with rfl | h | ⟨r, b, -, -, rfl⟩
    · rw [map_apex, map_apex]
    · have : w = apex := by rw [h, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
      rw [this, map_apex, map_apex]
    · rw [map_mk, map_mk, e.apply_symm_apply]

end Cones

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y}

/-- **The space of directions and the tangent cone carry the same information** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.2.6): the tangent cones at `p` and
`q` are isometric by a map that sends the apex to the apex if and only if the spaces of directions
are isometric. -/
theorem pointedIsometric_tangentCone_iff :
    PointedIsometric (apex : TangentCone p) (apex : TangentCone q) ↔
      Nonempty (SpaceOfDirections p ≃ᵢ SpaceOfDirections q) :=
  pointedIsometric_apex_iff dist_spaceOfDirections_le dist_spaceOfDirections_le

/-- In geodesically complete, locally compact spaces with curvature bounded above two points with
the same Gromov-Hausdorff tangent cone have isometric spaces of directions. -/
theorem nonempty_spaceOfDirections_isometryEquiv [IsGeodesicallyComplete X] [LocallyCompactSpace X]
    [CurvatureBoundedAbove X] [IsGeodesicallyComplete Y] [LocallyCompactSpace Y]
    [CurvatureBoundedAbove Y] {C : Type*} [MetricSpace C] [CompleteSpace C] {o : C}
    (hp : IsTangentCone p o) (hq : IsTangentCone q o) :
    Nonempty (SpaceOfDirections p ≃ᵢ SpaceOfDirections q) := by
  have := compactSpace_spaceOfDirections p
  have := compactSpace_spaceOfDirections q
  have h1 : ProperSpace (TangentCone p) := properSpace_iff.2 inferInstance
  have h2 : ProperSpace (TangentCone q) := properSpace_iff.2 inferInstance
  exact pointedIsometric_tangentCone_iff.1 (((isTangentCone_apex p).pointedIsometric hp).trans
    ((isTangentCone_apex q).pointedIsometric hq).symm)

end TopComb.TangentCones
