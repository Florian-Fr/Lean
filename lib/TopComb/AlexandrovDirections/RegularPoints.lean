module

public import TopComb.AlexandrovDirections.Structure
public import TopComb.MetricCones.Spheres
public import TopComb.TangentCones.Overview

/-!
# Regular points

A point `p` of a metric space is **regular** of dimension `n` if the space of directions at `p` is
isometric to the unit sphere of `ℝⁿ` with the angular metric (`IsRegularPoint`). This is equivalent
to each of the following statements:

* the tangent cone at `p`, the Euclidean cone over the space of directions, is isometric to `ℝⁿ`
  with the apex at `0` (`isRegularPoint_iff_pointedIsometric`), or only isometric to `ℝⁿ`
  (`isRegularPoint_iff_nonempty_isometryEquiv`);
* in an Alexandrov space of finite dimension: the pointed spaces `(λX, p)` converge to `(ℝⁿ, 0)` for
  `λ → ∞` (`IsAlexandrov.isRegularPoint_iff_isTangentCone`).

If an Alexandrov space has a regular point of dimension `n`, then `n` is its Hausdorff dimension
(`IsRegularPoint.dimH_eq`). All points of `ℝⁿ` are regular (`isRegularPoint_euclidean`).

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 10.9.7.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.PointedConvergence
open TopComb.AlexandrovSpaces TopComb.Discontinuity
open scoped Topology ENNReal

namespace TopComb.AlexandrovDirections

/-- A point `p` is **regular** of dimension `n` if the space of directions at `p` is isometric to
the unit sphere of `ℝⁿ` with the angular metric (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 10.9.7). For `n = 0` this means that there are no directions. -/
def IsRegularPoint {X : Type*} [PseudoMetricSpace X] (n : ℕ) (p : X) : Prop :=
  Nonempty (SpaceOfDirections p ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n)))

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {p : X} {n : ℕ}

/-- A point is regular if and only if the tangent cone, the Euclidean cone over the space of
directions, with its apex is isometric to `ℝⁿ` with the point `0`. -/
theorem isRegularPoint_iff_pointedIsometric : IsRegularPoint n p ↔
    PointedIsometric (apex : TangentCone p) (0 : EuclideanSpace ℝ (Fin n)) := by
  have h : PointedIsometric (apex : KCone 0 (AngSphere (EuclideanSpace ℝ (Fin n))))
      (0 : EuclideanSpace ℝ (Fin n)) := ⟨euclideanEquiv _, euclideanEquiv_apex⟩
  rw [IsRegularPoint, ← pointedIsometric_apex_iff dist_spaceOfDirections_le AngSphere.dist_le_pi]
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- **A point is regular if and only if the tangent cone is isometric to `ℝⁿ`** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 10.9.7). The isometry can be
composed with a translation, so there is no condition on the apex. -/
theorem isRegularPoint_iff_nonempty_isometryEquiv :
    IsRegularPoint n p ↔ Nonempty (TangentCone p ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  rw [isRegularPoint_iff_pointedIsometric]
  refine ⟨fun ⟨e, _⟩ => ⟨e⟩, fun ⟨e⟩ => ⟨e.trans (IsometryEquiv.subRight (e apex)), ?_⟩⟩
  simp

end Pseudo

/-- **All points of Euclidean spaces are regular.** -/
theorem isRegularPoint_euclidean {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : IsRegularPoint n p :=
  isRegularPoint_iff_pointedIsometric.2 (pointedIsometric_tangentCone_euclidean p)

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p : X} {n : ℕ}

variable (κ) in
/-- **Regular points and rescaled spaces**: a point `p` of an Alexandrov space `X` of finite
dimension is regular of dimension `n` if and only if the pointed spaces `(λX, p)` converge to
`(ℝⁿ, 0)` for `λ → ∞`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isRegularPoint_iff_isTangentCone
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) :
    IsRegularPoint n p ↔ IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)) := by
  have h := H.isTangentCone_apex κ hX p
  rw [isRegularPoint_iff_pointedIsometric]
  exact ⟨h.congr, fun h' => (h'.pointedIsometric h).symm⟩

variable (κ) in
/-- An Alexandrov space with a regular point of dimension `n` has the Hausdorff dimension `n`. -/
theorem IsRegularPoint.dimH_eq [H : IsAlexandrov κ X] (h : IsRegularPoint n p) :
    dimH (univ : Set X) = n := by
  obtain ⟨e⟩ := isRegularPoint_iff_nonempty_isometryEquiv.1 h
  have h1 := e.isometry.dimH_image univ
  rw [image_univ, e.surjective.range_eq, Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin,
    H.dimH_tangentCone κ p] at h1
  exact h1.symm

end Alexandrov

end TopComb.AlexandrovDirections
