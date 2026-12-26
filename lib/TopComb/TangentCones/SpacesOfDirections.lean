module

public import TopComb.TangentCones.NonpositiveCurvature
public import TopComb.ConeCurvature.ConeTheorem
public import TopComb.MetricGluing.IntrinsicSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spaces of directions have curvature at most one

Let the curvature of a metric space be bounded above near a point `p`.

* `isCATZeroSpace_tangentCone`: the tangent cone at `p` is a CAT(0) space.
* `isCATSpace_spaceOfDirections`: **the space of directions at `p` is a CAT(1) space**, with the
  angle as distance.
* `isLocallyIntrinsic_spaceOfDirections`, `isGeodesicSpace_ball_spaceOfDirections`: the metric of
  the space of directions is locally intrinsic, and any two points of a ball of radius at most
  `π / 2` are joined by a shortest path in the ball.
* `isCATSpace_intrinsicSpace_spaceOfDirections`: also the induced length metric of the space of
  directions has curvature at most `1` in the large, on each component.
* `intrinsicEDist_spaceOfDirections_ne_top_iff`: the length metric is finite exactly for pairs of
  directions in the same component.

The last statements are proved for all CAT(1) spaces of diameter at most `π`. A metric is **locally
intrinsic** (`IsLocallyIntrinsic`) if every point has a neighbourhood that is a length space.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.1.8.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.NormalBalls TopComb.ConeCurvature TopComb.MetricGluing
open TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.TangentCones

/-- A metric is **locally intrinsic** if every point has a neighbourhood on which the restriction of
the metric is intrinsic (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 9.1.38). -/
def IsLocallyIntrinsic (M : Type*) [PseudoEMetricSpace M] : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, IsLengthSpace U

theorem isLocallyIntrinsic_of_isLengthSpace (M : Type*) [PseudoEMetricSpace M] [IsLengthSpace M] :
    IsLocallyIntrinsic M := fun _ =>
  ⟨univ, univ_mem, isLengthSpace_of_isometryEquiv
    (IsometryEquiv.mk (Equiv.Set.univ M) fun _ _ => rfl : (univ : Set M) ≃ᵢ M)⟩

/-! ### CAT(1) spaces of diameter at most `π` -/

section CATOne

variable {M : Type*} [MetricSpace M] [IsCATSpace 1 M] {x y : M} {r : ℝ}

/-- Balls of radius at most `π / 2` in a CAT(1) space are geodesic spaces. -/
theorem isGeodesicSpace_ball (x : M) (hr : r ≤ π / 2) : IsGeodesicSpace (ball x r) := by
  have hc : IsGeodConvex (ball x r) := IsCATSpace.isGeodConvex_ball (κ := 1) x (by simpa using hr)
  refine ⟨fun a b => ?_⟩
  have hab : dist (a : M) b < π := by
    have h1 := mem_ball.1 a.2
    have h2 := mem_ball.1 b.2
    linarith [dist_triangle_right (a : M) b x]
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := 1) (univ : Set M)).exists_isGeodesicSegment
    (mem_univ (a : M)) (mem_univ (b : M)) (by simpa using hab)
  obtain ⟨γ', h, -⟩ := exists_isGeodesicSegment_subtype hc hγ
  exact ⟨γ', h⟩

/-- The metric of a CAT(1) space is locally intrinsic. -/
theorem isLocallyIntrinsic_of_isCATSpace : IsLocallyIntrinsic M := fun x => by
  have := isGeodesicSpace_ball x (le_refl (π / 2))
  exact ⟨ball x (π / 2), ball_mem_nhds x (half_pos pi_pos), inferInstance⟩

theorem intrinsicEDist_eq_edist_of_lt_pi (h : dist x y < π) : intrinsicEDist x y = edist x y := by
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := 1) (univ : Set M)).exists_isGeodesicSegment
    (mem_univ x) (mem_univ y) (by simpa using h)
  refine le_antisymm ?_ (edist_le_intrinsicEDist x y)
  rw [← hγ.eVariationOn_eq]
  exact (intrinsicEDist_eq_iInf_isCurveJoining x y).trans_le (iInf₂_le γ hγ.isCurveJoining)

/-- The distance is the distance of the induced length metric, cut off at `π`. -/
theorem angDist_toIntrinsicSpace (hd : ∀ x y : M, dist x y ≤ π) (x y : M) :
    angDist (toIntrinsicSpace x) (toIntrinsicSpace y) = dist x y := by
  rcases (hd x y).lt_or_eq with h | h
  · rw [angDist_of_le, edist_toIntrinsicSpace, intrinsicEDist_eq_edist_of_lt_pi h, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    rw [edist_toIntrinsicSpace, intrinsicEDist_eq_edist_of_lt_pi h, edist_dist]
    exact ENNReal.ofReal_le_ofReal h.le
  · rw [angDist_of_ge, h]
    rw [edist_toIntrinsicSpace, ← h, ← edist_dist]
    exact edist_le_intrinsicEDist x y

/-- A CAT(1) space of diameter at most `π` is obtained from its induced length metric by cutting off
the distances at `π`. -/
noncomputable def intrinsicAngleSpaceEquiv (hd : ∀ x y : M, dist x y ≤ π) :
    M ≃ᵢ AngleSpace (IntrinsicSpace M) where
  toEquiv := toIntrinsicSpace.trans toAngleSpace
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (toAngleSpace (toIntrinsicSpace x)) (toAngleSpace (toIntrinsicSpace y)) = _
    rw [dist_toAngleSpace, angDist_toIntrinsicSpace hd]

/-- **The induced length metric** of a CAT(1) space of diameter at most `π` has curvature at most
`1` in the large: every component is a CAT(1) space. -/
theorem isCATSpace_finiteComponent_intrinsicSpace (hd : ∀ x y : M, dist x y ≤ π)
    (x : IntrinsicSpace M) : IsCATSpace 1 (finiteComponent x) :=
  isCATSpace_angleSpace_iff_finiteComponent.1
    (IsCATSpace.of_isometryEquiv (intrinsicAngleSpaceEquiv hd)) x

/-- The induced length metric of a CAT(1) space of diameter at most `π` is finite exactly on the
connected components. -/
theorem intrinsicEDist_ne_top_iff (hd : ∀ x y : M, dist x y ≤ π) (x y : M) :
    intrinsicEDist x y ≠ ∞ ↔ y ∈ connectedComponent x := by
  let e : M ≃ₜ IntrinsicSpace M := (intrinsicAngleSpaceEquiv hd).toHomeomorph.trans
    (isHomeomorph_toAngleSpace (X := IntrinsicSpace M)).homeomorph.symm
  have he (z : M) : e z = toIntrinsicSpace z :=
    (isHomeomorph_toAngleSpace (X := IntrinsicSpace M)).homeomorph.symm_apply_apply _
  have h1 : y ∈ connectedComponent x ↔ e y ∈ connectedComponent (e x) := by
    refine ⟨fun h => e.continuous.image_connectedComponent_subset x (mem_image_of_mem e h),
      fun h => ?_⟩
    simpa using e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem e.symm h)
  rw [h1, connectedComponent_eq_finiteComponent, mem_finiteComponent, he, he,
    edist_toIntrinsicSpace]

end CATOne

/-! ### Spaces with curvature bounded above -/

section Directions

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p : X}

/-- If the curvature is at most `κ` in a neighbourhood of `p`, the space of directions at `p` is a
CAT(1) space. -/
theorem isCATSpace_spaceOfDirections_of_mem_nhds {U : Set X} (hU : U ∈ 𝓝 p) (hκ : IsCATOn κ U) :
    IsCATSpace 1 (SpaceOfDirections p) := by
  have h := isCATZeroSpace_tangentCone_of_mem_nhds hU hκ
  exact isCATSpace_angleSpace_iff.1 (isCATSpace_kCone_iff.1 (isCATSpace_zero_iff.2 h))

variable [CurvatureBoundedAbove X] (p)

/-- **Tangent cones have nonpositive curvature** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 9.1.44, there for complete locally compact spaces): if the curvature
is bounded above, every tangent cone is a CAT(0) space. In particular it is a geodesic space. -/
theorem isCATZeroSpace_tangentCone : IsCATZeroSpace (TangentCone p) := by
  obtain ⟨κ, r, h, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  exact isCATZeroSpace_tangentCone_of_mem_nhds (ball_mem_nhds p h.pos) h.isCATOn

/-- **Spaces of directions have curvature at most `1`** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Corollary 9.1.45, there for complete locally compact spaces): if the
curvature is bounded above, every space of directions is a CAT(1) space. -/
theorem isCATSpace_spaceOfDirections : IsCATSpace 1 (SpaceOfDirections p) := by
  obtain ⟨κ, r, h, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  exact isCATSpace_spaceOfDirections_of_mem_nhds (ball_mem_nhds p h.pos) h.isCATOn

/-- **The angle is a locally intrinsic metric** on the space of directions (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Lemma 9.1.39). -/
theorem isLocallyIntrinsic_spaceOfDirections : IsLocallyIntrinsic (SpaceOfDirections p) :=
  have := isCATSpace_spaceOfDirections p
  isLocallyIntrinsic_of_isCATSpace

variable {p}

/-- Two directions in a ball of radius at most `π / 2` are joined by a shortest path in the ball. -/
theorem isGeodesicSpace_ball_spaceOfDirections (ξ : SpaceOfDirections p) {r : ℝ} (hr : r ≤ π / 2) :
    IsGeodesicSpace (ball ξ r) :=
  have := isCATSpace_spaceOfDirections p
  isGeodesicSpace_ball ξ hr

/-- The space of directions with the length metric that is induced by the angle has curvature at
most `1` in the large, on each component. -/
theorem isCATSpace_intrinsicSpace_spaceOfDirections (ξ : IntrinsicSpace (SpaceOfDirections p)) :
    IsCATSpace 1 (finiteComponent ξ) :=
  have := isCATSpace_spaceOfDirections p
  isCATSpace_finiteComponent_intrinsicSpace dist_spaceOfDirections_le ξ

/-- The length metric of the space of directions is finite exactly for two directions in the same
component. -/
theorem intrinsicEDist_spaceOfDirections_ne_top_iff (ξ ζ : SpaceOfDirections p) :
    intrinsicEDist ξ ζ ≠ ∞ ↔ ζ ∈ connectedComponent ξ :=
  have := isCATSpace_spaceOfDirections p
  intrinsicEDist_ne_top_iff dist_spaceOfDirections_le ξ ζ

end Directions

end TopComb.TangentCones
