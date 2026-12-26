module

public import TopComb.AlexandrovDirections.Bishop
public import TopComb.AlexandrovDirections.ComparisonAngles
public import TopComb.AlexandrovDirections.RegularPoints

/-!
# Tangent cones and spaces of directions of Alexandrov spaces

`X` is an Alexandrov space of curvature at least `κ` (`IsAlexandrov κ X`), its dimension is the
Hausdorff dimension `dimH (univ : Set X)`, `SpaceOfDirections p` is the completed space of
directions of shortest paths from `p` with the angle as distance, and `TangentCone p` is the
Euclidean cone over it.

## Finite-dimensional spaces

* `IsAlexandrov.compactSpace_spaceOfDirections`: **spaces of directions are compact.**
* `IsAlexandrov.isTangentCone_apex`: **the pointed spaces `(λX, p)` converge for `λ → ∞` to the
  tangent cone.** `IsAlexandrov.exists_abs_dist_logMap_sub_le` and
  `IsAlexandrov.exists_abs_compAngle_sub_upperAngle_lt` are the uniform estimates of distances and
  of comparison angles near `p`.
* `IsAlexandrov.isAlexandrov_tangentCone`, `IsAlexandrov.dimH_tangentCone`: **the tangent cone is an
  Alexandrov space of curvature at least `0` with the dimension of `X`.**
* `IsAlexandrov.isAlexandrov_spaceOfDirections`, `IsAlexandrov.dimH_spaceOfDirections`: **the space
  of directions is an Alexandrov space of curvature at least `1`, and its dimension is smaller by
  `1`**, if the dimension of `X` is not `1`. In dimension `1` there are one or two directions
  (`IsAlexandrov.spaceOfDirections_of_dimH_eq_one`).
* `IsAlexandrov.measure_ball_le_modelVolume`: **Bishop's inequality** for the volume of balls;
  `IsAlexandrov.measure_univ_le_sphere`: the volume of spaces of positive curvature;
  `IsAlexandrov.exists_dist_le_model`: the noncontracting map to the space of constant curvature.
* `IsRegularPoint`: points with a sphere as space of directions, and the equivalent conditions.

## All dimensions

* `IsLogMap`, `IsLogMap.dist_le`: the logarithmic map into the `κ`-cone over the space of directions
  is noncontracting.
* `dimH_kCone`: the cone over an Alexandrov space `A` of curvature at least `1` has the dimension
  `dim A + 1`.
* `isTangentCone_of_totallyBounded`: the tangent cone is the pointed limit of the spaces `λX` at a
  point of any space with curvature bounded below near this point, if the space of directions is
  totally bounded.

The example is the space of directions at the apex of a Euclidean cone
(`nonempty_spaceOfDirections_apex_isometryEquiv`): every nonempty finite-dimensional Alexandrov
space of curvature at least `1` is a space of directions.
-/

@[expose] public section

open Set TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricAngles TopComb.TangentCones
open TopComb.AlexandrovSpaces TopComb.AlexandrovCones TopComb.PointedConvergence

namespace TopComb.AlexandrovDirections

/-- **The space of directions at the apex of a Euclidean cone** over a finite-dimensional Alexandrov
space `A` of curvature at least `1` is isometric to `A`. -/
theorem nonempty_spaceOfDirections_apex_isometryEquiv (A : Type*) [MetricSpace A] [Nonempty A]
    [H : IsAlexandrov 1 A] (hA : dimH (univ : Set A) ≠ ⊤) :
    Nonempty (SpaceOfDirections (apex : KCone 0 A) ≃ᵢ A) := by
  have := isAlexandrov_kCone (X := A) 0
  have := H.completeSpace
  refine IsAlexandrov.nonempty_spaceOfDirections_isometryEquiv (κ := 0) ?_ (fun x y => ?_)
    isScaleInvariant_apex.isTangentCone
  · rw [dimH_kCone A 0]
    exact ENNReal.add_ne_top.2 ⟨hA, ENNReal.one_ne_top⟩
  · simpa using H.dist_le one_pos x y

/-- The apex of the Euclidean cone over `A` is a regular point if and only if `A` is isometric to a
unit sphere. -/
example (A : Type*) [MetricSpace A] [Nonempty A] [IsAlexandrov 1 A]
    (hA : dimH (univ : Set A) ≠ ⊤) (n : ℕ) : IsRegularPoint n (apex : KCone 0 A) ↔
      Nonempty (A ≃ᵢ Discontinuity.AngSphere (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨e⟩ := nonempty_spaceOfDirections_apex_isometryEquiv A hA
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

end TopComb.AlexandrovDirections
