module

public import TopComb.MetricCones.Overview

/-!
# Chapter 10, Section 2: cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Example 10.2.2, pp. 354–355.

The `k`-cone over `X` is `KCone k X`, with the points `KCone.mk k r x` for `0 ≤ r` and `√k * r ≤ π`.
The space `X` is arbitrary; for a space of diameter at most `π` the angle `angDist x y` is the
distance of `x` and `y`.
-/

@[expose] public section

open Real Set TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricConvergence
open TopComb.Discontinuity

namespace MetricGeometry

variable {X : Type*}

/-- **Example 10.2.2** (p. 354), the definition of the `k`-cone: the distance of `(x, r)` to the
origin is `r`, and the comparison angle in the plane of curvature `k` at the origin between `(x, r)`
and `(y, s)` is the distance of `x` and `y`. -/
theorem example_10_2_2 [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (k : ℝ) (x y : X)
    {r s : ℝ} (hr : 0 < r) (hr' : √k * r < π) (hs : 0 < s) (hs' : √k * s < π) :
    dist KCone.apex (KCone.mk k r x) = r ∧
      compAngle k (dist KCone.apex (KCone.mk k r x)) (dist KCone.apex (KCone.mk k s y))
        (dist (KCone.mk k r x) (KCone.mk k s y)) = dist x y := by
  rw [KCone.dist_apex_left, KCone.dist_apex_left, KCone.radius_mk hr.le hr'.le,
    KCone.radius_mk hs.le hs'.le, KCone.compAngle_mk_mk hr hr' hs hs', angDist_eq_dist (hX x y)]
  exact ⟨rfl, rfl⟩

/-- **Example 10.2.2** (p. 355), the case `k > 0`: the points `(x, π / √k)` are one point, the
second pole, and `(x, r) ↦ (x, π / √k - r)` is an isometry of the cone that exchanges the poles. -/
theorem example_10_2_2_poles [PseudoEMetricSpace X] {k : ℝ} (hk : 0 < k) :
    (∀ x : X, KCone.mk k (π / √k) x = KCone.coapex) ∧
      ∃ e : KCone k X ≃ᵢ KCone k X, e .apex = .coapex ∧
        ∀ (r : ℝ) (x : X), 0 ≤ r → √k * r ≤ π → e (.mk k r x) = .mk k (π / √k - r) x :=
  ⟨KCone.mk_pi_div, KCone.reflection hk X, KCone.reflection_apex hk, fun _ x hr hr' =>
    KCone.reflection_mk hk hr hr' x⟩

/-- **Example 10.2.2** (p. 355), the three kinds of cones for a space of diameter at most `π`: the
distances in the cones for `k = 0`, `k = 1` and `k = -1` are given by the laws of cosines of the
Euclidean plane, the sphere and the hyperbolic plane. -/
theorem example_10_2_2_formulas [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (x y : X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (KCone.mk 0 r x) (KCone.mk 0 s y) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (dist x y) ∧
      (r ≤ π → s ≤ π → cos (dist (KCone.mk 1 r x) (KCone.mk 1 s y)) =
        cos r * cos s + sin r * sin s * cos (dist x y)) ∧
      cosh (dist (KCone.mk (-1) r x) (KCone.mk (-1) s y)) =
        cosh r * cosh s - sinh r * sinh s * cos (dist x y) := by
  rw [← angDist_eq_dist (hX x y)]
  exact ⟨KCone.dist_mk_mk_sq hr hs x y, fun hr' hs' => KCone.cos_dist_mk_mk ⟨hr, hr'⟩ ⟨hs, hs'⟩ x y,
    KCone.cosh_dist_mk_mk hr hs x y⟩

/-- **Example 10.2.2** (p. 355), cones over spheres: the `k`-cone over the unit sphere of a real
inner product space `E`, for example over `Sⁿ`, is `E` for `k = 0`, the sphere of radius `1 / √k` in
`ℝ × E` for `k > 0`, and the hyperbolic space over `E` with the metric multiplied by `1 / √(-k)` for
`k < 0`. -/
theorem example_10_2_2_spheres (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℝ} :
    Nonempty (KCone 0 (AngSphere E) ≃ᵢ E) ∧
      (0 < k → Nonempty
        (KCone k (AngSphere E) ≃ᵢ ScaledSpace (1 / √k) (AngSphere (WithLp 2 (ℝ × E))))) ∧
      (k < 0 → Nonempty
        (KCone k (AngSphere E) ≃ᵢ ScaledSpace (1 / √(-k)) (TopComb.HyperbolicSpace E))) :=
  ⟨⟨KCone.euclideanEquiv E⟩, fun h => ⟨KCone.scaledSphereEquiv E h⟩,
    fun h => ⟨KCone.scaledHyperbolicEquiv E h⟩⟩

/-- **Example 10.2.2** (p. 355): the space `X` is recovered from the cone, for a space of diameter
at most `π`: the angle at the origin between the rays over `x` and `y` is the distance of `x` and
`y`. -/
theorem example_10_2_2_directions [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (k : ℝ)
    (x y : X) : HasAngle (fun t => KCone.mk k t x) (fun t => KCone.mk k t y) (dist x y) := by
  rw [← angDist_eq_dist (hX x y)]
  exact KCone.hasAngle_ray k x y

end MetricGeometry
