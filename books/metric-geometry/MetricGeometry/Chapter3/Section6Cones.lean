module

public import TopComb.MetricCones.Overview

/-!
# Chapter 3, Section 6: cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.6.2, pp. 90–94.

The cone `Con(X)` is `KCone 0 X`, the case `κ = 0` of the cones of curvature `κ`. The point `(x, r)`
of the book is `KCone.mk 0 r x`, and the origin is `KCone.apex`. The metric space `X` is arbitrary,
and its distances may be infinite: the angle of the rays over `x` and `y` is
`angDist x y = min (d(x, y)) π`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
open TopComb.MetricGluing
open scoped ENNReal Topology

namespace MetricGeometry

variable {X : Type*}

/-- **The cone** (p. 90) as a set and as a space: the points `(x, r)`, `r ≥ 0`, cover the cone,
`(x, 0)` is the origin for all `x`, and there are no other identifications. For a compact space the
cone has the quotient topology. -/
theorem cone_points [EMetricSpace X] [Nonempty X] :
    (∀ p : KCone 0 X, ∃ r x, 0 ≤ r ∧ p = .mk 0 r x) ∧ (∀ x : X, KCone.mk 0 0 x = KCone.apex) ∧
      (∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (KCone.mk 0 r x = .mk 0 s y ↔ r = s ∧ (r = 0 ∨ x = y))) ∧
      (CompactSpace X → Topology.IsQuotientMap
        fun p : {r : ℝ // 0 ≤ r ∧ √0 * r ≤ π} × X => KCone.mk 0 (p.1 : ℝ) p.2) := by
  have h0 (t : ℝ) : √0 * t ≤ π := by simp [pi_pos.le]
  refine ⟨fun p => ?_, KCone.mk_zero, fun x y r s hr hs => ?_, fun _ => KCone.isQuotientMap_mk⟩
  · obtain ⟨x, hx⟩ := p.exists_eq_mk
    exact ⟨_, x, KCone.radius_nonneg p, hx⟩
  · rw [KCone.mk_eq_mk_iff hr (h0 r) hs (h0 s), edist_eq_zero]
    simp [pi_pos.ne]

/-- **Definition 3.6.12** (p. 91): the cone metric over a space of diameter at most `π`. -/
theorem definition_3_6_12 [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (x y : X) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    dist (KCone.mk 0 t x) (KCone.mk 0 s y) = √(t ^ 2 + s ^ 2 - 2 * t * s * cos (dist x y)) := by
  rw [← sqrt_sq (dist_nonneg (x := KCone.mk 0 t x)), KCone.dist_mk_mk_sq ht hs,
    angDist_eq_dist (hX x y)]

/-- **Proposition 3.6.13** (p. 91): the formula of Definition 3.6.12 satisfies the triangle
inequality. The metric is the instance `MetricSpace (KCone 0 X)`. -/
theorem proposition_3_6_13 [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (x₁ x₂ x₃ : X)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃) :
    √(r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * cos (dist x₁ x₃)) ≤
      √(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos (dist x₁ x₂)) +
        √(r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * cos (dist x₂ x₃)) := by
  rw [← definition_3_6_12 hX x₁ x₃ h₁ h₃, ← definition_3_6_12 hX x₁ x₂ h₁ h₂,
    ← definition_3_6_12 hX x₂ x₃ h₂ h₃]
  exact dist_triangle _ _ _

/-- The third side of a planar triangle by the law of cosines. -/
private theorem sideDist_zero_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    sideDist 0 r s θ = √(r ^ 2 + s ^ 2 - 2 * r * s * cos θ) := by
  rw [← sideDist_zero_curvature_sq hr hs, sqrt_sq (sideDist_nonneg _ _ _ _)]

/-- **Exercise 3.6.14** (p. 92): the length of a curve in the cone is at least the distance of its
ends in the plane, for the angle `L(γ)` at the origin, if the projection `γ` has a length
`L(γ) ≤ π`, and it is at least the sum of the radii if `L(γ) ≥ π`. -/
theorem exercise_3_6_14 [PseudoEMetricSpace X] {r : ℝ → ℝ} {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, 0 ≤ r t) :
    (eVariationOn γ (Icc a b) ≤ ENNReal.ofReal π →
      ENNReal.ofReal √(r a ^ 2 + r b ^ 2 - 2 * r a * r b * cos (eVariationOn γ (Icc a b)).toReal) ≤
        eVariationOn (fun t => KCone.mk 0 (r t) (γ t)) (Icc a b)) ∧
    (ENNReal.ofReal π ≤ eVariationOn γ (Icc a b) →
      ENNReal.ofReal (r a + r b) ≤ eVariationOn (fun t => KCone.mk 0 (r t) (γ t)) (Icc a b)) := by
  have h0 (t : ℝ) : √0 * t ≤ π := by simp [pi_pos.le]
  have ha := hr a (left_mem_Icc.2 hab)
  have hb := hr b (right_mem_Icc.2 hab)
  have h := KCone.sideDist_le_eVariationOn (κ := 0) (x := γ) hab fun t ht => ⟨hr t ht, h0 _⟩
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · rwa [min_eq_left hL, sideDist_zero_eq ha hb] at h
  · rwa [min_eq_right hL, ENNReal.toReal_ofReal pi_pos.le, sideDist_pi ha (h0 _) hb (h0 _) (h0 _)]
      at h

/-- **Lemma 3.6.15** (p. 92): let `σ` be a shortest path of length `L ≤ π`, parametrized by arc
length. The map `r e^{iφ} ↦ (σ φ, r)` from the planar sector of angle `L` to the cone preserves
distances, and its image, the cone over `σ`, is convex. -/
theorem lemma_3_6_15 [EMetricSpace X] {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ π) {σ : Icc 0 L → X}
    (hσ : Isometry σ) :
    ∃ F : planarSector L → KCone 0 X, Isometry F ∧ IsMetricallyConvex (range F) ∧
      ∀ (r : ℝ) (φ : Icc 0 L) (hr : 0 ≤ r),
        F ⟨r * Complex.exp ((φ : ℝ) * Complex.I), r, φ, hr, φ.2, rfl⟩ = .mk 0 r (σ φ) :=
  KCone.exists_isometry_planarSector hL hL' hσ

/-- **After Lemma 3.6.15** (p. 93): a shortest path in the cone between points over `x` and `y` with
`d(x, y) < π` projects to a shortest path from `x` to `y`. -/
theorem lemma_3_6_15_projection [EMetricSpace X] {x y : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hxy : edist x y < ENNReal.ofReal π) {Γ : ℝ → KCone 0 X}
    (hΓ : IsGeodesicSegment Γ (.mk 0 r x) (.mk 0 s y)) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = .mk 0 (KCone.radius (Γ t)) (γ t) :=
  KCone.exists_projection hr (by simp [pi_pos]) hs (by simp [pi_pos]) hxy hΓ

/-- **After Lemma 3.6.15** (p. 93): over a shortest path `σ` of length `L < π` in `X` there is
exactly one shortest path of the cone, parametrized on `[0, 1]` with constant speed, between the
points with given positive radii over the ends of `σ`. -/
theorem lemma_3_6_15_correspondence [EMetricSpace X] {L : ℝ} {σ : Icc 0 L → X} (hσ : Isometry σ)
    (hL : 0 ≤ L) (hL' : L < π) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ Γ : ℝ → KCone 0 X, IsGeodesicSegment Γ (.mk 0 r (σ ⟨0, le_rfl, hL⟩))
        (.mk 0 s (σ ⟨L, hL, le_rfl⟩)) ∧ MapsTo Γ (Icc 0 1) {p | ∃ ρ t, p = .mk 0 ρ (σ t)} ∧
      ∀ Γ' : ℝ → KCone 0 X, IsGeodesicSegment Γ' (.mk 0 r (σ ⟨0, le_rfl, hL⟩))
        (.mk 0 s (σ ⟨L, hL, le_rfl⟩)) → MapsTo Γ' (Icc 0 1) {p | ∃ ρ t, p = .mk 0 ρ (σ t)} →
          EqOn Γ' Γ (Icc 0 1) := by
  have : Nonempty (Icc 0 L) := ⟨⟨0, le_rfl, hL⟩⟩
  rw [← KCone.range_overPath hσ]
  exact KCone.exists_eqOn_overPath hσ hL hL' hr (by simp [pi_pos]) hs (by simp [pi_pos])

/-- **After Lemma 3.6.15** (p. 93): every point of the cone is joined with the origin by a unique
shortest path, the segment of the ray. -/
theorem lemma_3_6_15_ray [PseudoEMetricSpace X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    (∃ Γ : ℝ → KCone 0 X, IsGeodesicSegment Γ .apex (.mk 0 r x)) ∧
      ∀ Γ : ℝ → KCone 0 X, IsGeodesicSegment Γ .apex (.mk 0 r x) →
        ∀ t ∈ Icc (0 : ℝ) 1, Γ t = .mk 0 (t * r) x := by
  refine ⟨⟨_, KCone.mk_zero (κ := 0) x ▸ KCone.isGeodesicSegment_ray le_rfl (by simp [pi_pos.le]) hr
    (by simp [pi_pos.le]) x⟩, fun Γ hΓ t ht => KCone.eq_ray hr (by simp [pi_pos]) hΓ ht⟩

/-- **After Lemma 3.6.15** (p. 93): two points of the cone are joined by a shortest path through the
origin if and only if `d(x₁, x₂) ≥ π`. -/
theorem lemma_3_6_15_origin [PseudoEMetricSpace X] {x₁ x₂ : X} {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) : (∃ Γ : ℝ → KCone 0 X, IsGeodesicSegment Γ (.mk 0 r₁ x₁) (.mk 0 r₂ x₂) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, Γ t = .apex) ↔ ENNReal.ofReal π ≤ edist x₁ x₂ :=
  KCone.exists_apply_eq_apex_iff h₁ h₂ (by simp [pi_pos.le])

/-- **Definition 3.6.16** (p. 93): the cone metric over an arbitrary metric space. -/
theorem definition_3_6_16 [PseudoMetricSpace X] (x y : X) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (dist x y ≤ π → dist (KCone.mk 0 t x) (KCone.mk 0 s y) =
      √(t ^ 2 + s ^ 2 - 2 * t * s * cos (dist x y))) ∧
    (π ≤ dist x y → dist (KCone.mk 0 t x) (KCone.mk 0 s y) = t + s) := by
  have h0 (t : ℝ) : √0 * t ≤ π := by simp [pi_pos.le]
  rw [KCone.dist_mk_mk ht (h0 _) hs (h0 _)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [angDist_eq_dist h, sideDist_zero_eq ht hs]
  · rw [angDist_eq_min, min_eq_right h, sideDist_pi ht (h0 _) hs (h0 _) (h0 _)]

/-- **Theorem 3.6.17** (p. 93): the metric of the cone over `X` is intrinsic (strictly intrinsic) if
and only if the metric of `X` is intrinsic (strictly intrinsic) at distances less than `π`. -/
theorem theorem_3_6_17 [EMetricSpace X] [Nonempty X] :
    (IsLengthSpace (KCone 0 X) ↔ ∀ x y : X, edist x y < ENNReal.ofReal π → ∀ c, edist x y < c →
      ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) < c) ∧
    (IsGeodesicSpace (KCone 0 X) ↔ ∀ x y : X, edist x y < ENNReal.ofReal π →
      ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y) :=
  ⟨KCone.isLengthSpace_iff, KCone.isGeodesicSpace_iff⟩

/-- **Exercise 3.6.18** (p. 94), for a space with more than two points: if the distances of `X` are
at most `π` and the cone over `X` is a length space, but `X` is not, then there are three distinct
points with `|xy| = |xz| = π`. -/
theorem exercise_3_6_18 [MetricSpace X] (hd : ∀ x y : X, dist x y ≤ π)
    (h3 : ∀ x y : X, ∃ z, z ≠ x ∧ z ≠ y) (h : IsLengthSpace (KCone 0 X)) (hX : ¬ IsLengthSpace X) :
    ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y = π ∧ dist x z = π := by
  have h1 (x y : X) : edist x y = ENNReal.ofReal π ↔ dist x y = π := by
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg pi_pos.le]
  obtain ⟨x, y, z, hyz, hxy, hxz⟩ := exists_edist_eq_pi
    (fun x y => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hd x y)) h3
    (KCone.isIntrinsicBelow_of_isLengthSpace 0) hX
  rw [h1] at hxy hxz
  exact ⟨x, y, z, dist_pos.1 (hxy ▸ pi_pos), dist_pos.1 (hxz ▸ pi_pos), hyz, hxy, hxz⟩

/-- **Exercise 3.6.18** (p. 94), two points: the cone over two points at the distance `π` is a
length space, and the two points are not a length space. -/
theorem exercise_3_6_18_two_points :
    IsLengthSpace (KCone 0 ({0, π} : Set ℝ)) ∧ ¬ IsLengthSpace ({0, π} : Set ℝ) := by
  have : Nonempty ({0, π} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  exact ⟨KCone.isLengthSpace_iff.2 isIntrinsicBelow_pair.1, isIntrinsicBelow_pair.2⟩

/-- **Exercise 3.6.19** (p. 94): for `0 < α < 2π` the cone over a segment of length `α` is isometric
to the planar sector of angle `α` with its intrinsic metric, by the map `(φ, r) ↦ r e^{iφ}`. -/
theorem exercise_3_6_19 {α : ℝ} (h0 : 0 < α) (hα : α < 2 * π) :
    ∃ e : KCone 0 (Icc 0 α) ≃ᵢ IntrinsicSpace (planarSector α), ∀ (r : ℝ) (φ : Icc 0 α), 0 ≤ r →
      ((toIntrinsicSpace.symm (e (.mk 0 r φ)) : planarSector α) : ℂ) =
        r * Complex.exp ((φ : ℝ) * Complex.I) :=
  KCone.exists_planarSector_equiv h0.le hα

end MetricGeometry
