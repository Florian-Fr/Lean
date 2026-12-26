module

public import TopComb.TangentCones.LogMap
public import TopComb.AlexandrovSpaces.Hinge

/-!
# The logarithmic map into the cone of curvature `κ`

Let `X` be an Alexandrov space of curvature at least `κ` and `p ∈ X`. A **logarithmic map** at `p`
sends `p` to the apex of the `κ`-cone over the space of directions at `p`, and a point `x ≠ p` to
the point on the direction of some shortest path from `p` to `x` at the distance `dist p x` from the
apex (`IsLogMap κ p L`). **Every logarithmic map is noncontracting**
(`IsAlexandrov.dist_le_dist_of_isLogMap`). There is no condition on the dimension. For `κ = 0` the
target is the tangent cone.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Lemma 10.6.11.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.AlexandrovSpaces

namespace TopComb.AlexandrovDirections

/-- A **logarithmic map** at `p` with values in the `κ`-cone over the space of directions: `p` goes
to the apex, and `x ≠ p` goes to the point at the distance `dist p x` from the apex on the direction
of a shortest path from `p` to `x`. The path can be chosen arbitrarily (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Lemma 10.6.11). -/
structure IsLogMap {X : Type*} [PseudoMetricSpace X] (κ : ℝ) (p : X)
    (L : X → KCone κ (SpaceOfDirections p)) : Prop where
  map_base : L p = apex
  exists_eq_mk (x : X) (hx : x ≠ p) :
    ∃ γ : ShortestFrom p, IsShortestTo γ x ∧ L x = mk κ (dist p x) (direction γ)

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ a b : ℝ} {p : X}

/-- Every point of a geodesic space has a logarithmic map. -/
theorem exists_isLogMap [IsGeodesicSpace X] (κ : ℝ) (p : X) : ∃ L, IsLogMap κ p L := by
  classical
  have h (x : X) (hx : x ≠ p) : ∃ γ : ShortestFrom p, IsShortestTo γ x :=
    let ⟨_, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p x
    exists_isShortestTo hσ hx
  choose γ hγ using h
  refine ⟨fun x => if hx : x = p then apex else mk κ (dist p x) (direction (γ x hx)), by simp,
    fun x hx => ⟨γ x hx, hγ x hx, by simp [hx]⟩⟩

/-- In a geodesic space `logMap p` is a logarithmic map for `κ = 0`. -/
theorem isLogMap_logMap [IsGeodesicSpace X] (p : X) : IsLogMap 0 p (logMap p) where
  map_base := logMap_self p
  exists_eq_mk x hx :=
    let ⟨_, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p x
    exists_logMap_eq (exists_isShortestTo hσ hx)

variable [H : IsAlexandrov κ X]

/-- **Two shortest paths from a point**, curvature at least `κ`: the distance of their points is at
most the distance of the corresponding points of the `κ`-cone over the space of directions. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dist_le_dist_mk_direction
    {γ η : ShortestFrom p} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : IsShortestOn γ.toFun (Icc 0 a))
    (hη : IsShortestOn η.toFun (Icc 0 b)) : dist (γ.toFun a) (η.toFun b) ≤
      dist (mk κ a (direction γ)) (mk κ b (direction η)) := by
  have h1 := hγ.dist_zero ⟨ha, le_rfl⟩
  have h2 := hη.dist_zero ⟨hb, le_rfl⟩
  have ha' : √κ * a ≤ π := h1 ▸ H.sqrt_mul_dist_le _ _
  have hb' : √κ * b ≤ π := h2 ▸ H.sqrt_mul_dist_le _ _
  have h := H.hav_dist_le ha hb hγ hη (γ.source.trans η.source.symm)
  rw [dist_mk_mk ha ha' hb hb', angDist_eq_dist (dist_spaceOfDirections_le _ _), dist_direction,
    ← hav_le_hav_iff dist_nonneg (sideDist_nonneg _ _ _ _) (H.sqrt_mul_dist_le _ _)
      (sqrt_mul_sideDist_le _ _ _ _), hav_sideDist ha ha' hb hb', sin_sq_eq_half_sub,
    mul_div_cancel₀ _ two_ne_zero, ← sub_div]
  exact h

namespace IsLogMap

variable {L : X → KCone κ (SpaceOfDirections p)} (h : IsLogMap κ p L)
include h

/-- A logarithmic map preserves the distances from the base point. -/
theorem radius_eq (x : X) : radius (L x) = dist p x := by
  rcases eq_or_ne x p with rfl | hx
  · rw [h.map_base, radius_apex, dist_self]
  · obtain ⟨γ, -, e⟩ := h.exists_eq_mk x hx
    rw [e, radius_mk dist_nonneg (H.sqrt_mul_dist_le _ _)]

/-- **The logarithmic map is noncontracting** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 10.6.11): if the curvature is at least `κ`, distances in the `κ`-cone over
the space of directions are not smaller than in the space. -/
theorem dist_le (x y : X) : dist x y ≤ dist (L x) (L y) := by
  rcases eq_or_ne x p with rfl | hx
  · rw [h.map_base, dist_apex_left, h.radius_eq]
  rcases eq_or_ne y p with rfl | hy
  · rw [h.map_base, dist_apex_right, h.radius_eq, dist_comm]
  obtain ⟨γ, hγ, e1⟩ := h.exists_eq_mk x hx
  obtain ⟨η, hη, e2⟩ := h.exists_eq_mk y hy
  have := H.dist_le_dist_mk_direction dist_nonneg dist_nonneg hγ.isShortestOn hη.isShortestOn
  rwa [hγ.target, hη.target, ← e1, ← e2] at this

end IsLogMap

end Alexandrov

end TopComb.AlexandrovDirections
