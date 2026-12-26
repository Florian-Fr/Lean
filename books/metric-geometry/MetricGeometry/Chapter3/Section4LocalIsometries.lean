module

public import TopComb.MetricCoverings.Overview

/-!
# Chapter 3, Section 4: local isometries

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.4.1, p. 78.

`IsLocalIsometryAt f x` and `IsLocalIsometry f` are the local isometries of the book. A length
metric on a topological space `X` is `IsLengthMetric d`: the metric `d` induces the topology of `X`,
and `(X, d)` is a length space. Distances may be infinite.
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricCoverings
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Definition 3.4.1** (p. 78): `f` is a local isometry at `x` if it maps a neighbourhood `Ux` of
`x` isometrically onto an open set `Uy`; it is a local isometry if this holds at every point. The
two sets have the restrictions of the metrics. -/
theorem definition_3_4_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (∀ x, IsLocalIsometryAt f x ↔ ∃ Ux ∈ 𝓝 x, ∃ Uy : Set Y, IsOpen Uy ∧ f '' Ux = Uy ∧
      ∀ a ∈ Ux, ∀ b ∈ Ux, dist (f a) (f b) = dist a b) ∧
    (IsLocalIsometry f ↔ ∀ x, IsLocalIsometryAt f x) := by
  refine ⟨fun x => ?_, .rfl⟩
  constructor
  · rintro ⟨U, hU, ho, h⟩
    exact ⟨U, hU, _, ho, rfl, fun a ha b hb => by rw [dist_edist, dist_edist, h a ha b hb]⟩
  · rintro ⟨U, hU, _, ho, rfl, h⟩
    exact ⟨U, hU, ho, fun a ha b hb => by rw [edist_dist, edist_dist, h a ha b hb]⟩

/-- **Exercise 3.4.2** (p. 78): a local isometry of a length space does not increase distances. It
also preserves the length of all curves. -/
theorem exercise_3_4_2 {X Y : Type*} [EMetricSpace X] [IsLengthSpace X] [EMetricSpace Y] {f : X → Y}
    (hf : IsLocalIsometry f) :
    (∀ x y, edist (f x) (f y) ≤ edist x y) ∧
      ∀ (γ : ℝ → X) (a b : ℝ), ContinuousOn γ (Icc a b) →
        eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) :=
  ⟨hf.edist_le, hf.isArcwiseIsometry⟩

/-- **Example 3.4.3** (p. 78): the map `t ↦ (sin t, cos t)` from the line to the unit circle is a
local isometry for the angular metric of the circle. -/
theorem example_3_4_3 :
    (∀ t, (circleCurve t : EuclideanSpace ℝ (Fin 2)) = !₂[Real.sin t, Real.cos t]) ∧
    (∀ x y : AngularCircle, dist x y =
      InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))) ∧
    IsLocalIsometry circleCurve :=
  ⟨fun _ => rfl, fun _ _ => rfl, isLocalIsometry_circleCurve⟩

/-- **Example 3.4.4** (p. 78): let `f` be a local homeomorphism from a Hausdorff space `X` to a
length space `Y`. The distance of the length structure induced by `f` is a length metric on `X` that
induces the topology of `X`, and `f` is a local isometry for this metric. -/
theorem example_3_4_4 {X Y : Type*} [TopologicalSpace X] [T2Space X] [EMetricSpace Y]
    [IsLengthSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    ∃ d : EMetricSpace X, (∀ x y, d.edist x y = ((ofMetric Y).comap f).pathEDist x y) ∧
      IsLengthMetric d ∧ @IsLocalIsometry X Y d.toPseudoEMetricSpace _ f :=
  ⟨liftEMetricSpace f hf, fun _ _ => rfl, isLengthMetric_liftEMetricSpace hf,
    isLocalIsometry_liftEMetricSpace hf⟩

/-- **Exercise 3.4.5** (p. 78): the length metric of Example 3.4.4 is the only one for which `f` is
a local isometry. -/
theorem exercise_3_4_5 {X Y : Type*} [TopologicalSpace X] [T2Space X] [EMetricSpace Y]
    [IsLengthSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    ∃! d : EMetricSpace X, IsLengthMetric d ∧ @IsLocalIsometry X Y d.toPseudoEMetricSpace _ f :=
  existsUnique_isLengthMetric_isLocalIsometry hf

section Quotients

variable {G X : Type*} [Group G] [EMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **Exercise 3.4.6** (p. 78), "if": let `G` act by isometries on `X`, and let the orbit of `x` be
discrete. If only the identity fixes `x`, then the projection to the quotient is a local isometry
at `x`. -/
theorem exercise_3_4_6 {x : X} (hx : IsDiscrete (MulAction.orbit G x))
    (h : ∀ g : G, g ≠ 1 → g • x ≠ x) :
    IsLocalIsometryAt (MetricQuotient.mk (smulRel G (X := X))) x :=
  isMetricOrbitMap_mk.isLocalIsometryAt_of_free hx fun g hg => by_contra fun h1 => h g h1 hg

/-- **Exercise 3.4.6** (p. 78), "if and only if": let `G` act faithfully by isometries with discrete
orbits on a connected space `X`. The projection to the quotient is a local isometry if and only if
no point of `X` is fixed by an element different from the identity. -/
theorem exercise_3_4_6_iff [PreconnectedSpace X] [FaithfulSMul G X]
    (hd : ∀ x : X, IsDiscrete (MulAction.orbit G x)) :
    IsLocalIsometry (MetricQuotient.mk (smulRel G (X := X))) ↔ ∀ (x : X) (g : G), g ≠ 1 →
      g • x ≠ x := by
  rw [isMetricOrbitMap_mk.isLocalIsometry_iff_free hd]
  exact ⟨fun h x g hg hx => hg (h g x hx), fun h g x hx => by_contra fun hg => h x g hg hx⟩

/-- **Exercise 3.4.6** (p. 78), at one point: if the orbit of `x` is discrete, then the projection
is a local isometry at `x` if and only if the elements that fix `x` fix all points near `x`. -/
theorem exercise_3_4_6_at {x : X} (hx : IsDiscrete (MulAction.orbit G x)) :
    IsLocalIsometryAt (MetricQuotient.mk (smulRel G (X := X))) x ↔
      ∃ U ∈ 𝓝 x, ∀ g : G, g • x = x → ∀ w ∈ U, g • w = w :=
  isMetricOrbitMap_mk.isLocalIsometryAt_iff_of_isDiscrete_orbit hx

end Quotients

end MetricGeometry
