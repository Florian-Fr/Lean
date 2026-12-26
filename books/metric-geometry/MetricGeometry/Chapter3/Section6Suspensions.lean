module

public import TopComb.MetricCones.Overview

/-!
# Chapter 3, Section 6: spherical suspensions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.6.3, p. 95.

The spherical suspension `Σ(X)` is `KCone 1 X`, the case `κ = 1` of the cones of curvature `κ`. The
point `(x, t)` of the book, `0 ≤ t ≤ π`, is `KCone.mk 1 t x`; the poles are `KCone.apex` and
`KCone.coapex`. The sphere with its angular metric is `AngSphere`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
open TopComb.Discontinuity

namespace MetricGeometry

variable {X : Type*}

/-- **The metric of the suspension** (p. 95). -/
theorem suspension_metric [PseudoMetricSpace X] (hX : ∀ x y : X, dist x y ≤ π) (x y : X) {t s : ℝ}
    (ht : t ∈ Icc 0 π) (hs : s ∈ Icc 0 π) :
    cos (dist (KCone.mk 1 t x) (KCone.mk 1 s y)) =
        cos t * cos s + sin t * sin s * cos (dist x y) ∧
      dist (KCone.mk 1 t x) (KCone.mk 1 s y) ≤ π := by
  constructor
  · rw [KCone.cos_dist_mk_mk ht hs, angDist_eq_dist (hX x y)]
  · simpa using KCone.sqrt_mul_dist_le (KCone.mk 1 t x) (KCone.mk 1 s y)

/-- **Exercise 3.6.22 (1)** (p. 95): the suspension over the sphere `Sⁿ` is isometric to the sphere
`Sⁿ⁺¹`. -/
theorem exercise_3_6_22_1 (n : ℕ) :
    Nonempty (KCone 1 (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) ≃ᵢ
    AngSphere (EuclideanSpace ℝ (Fin (n + 2)))) :=
  KCone.nonempty_suspension_sphere n

/-- **Exercise 3.6.22 (2)** (p. 95): let `σ` be a shortest path of length `L ≤ π` in `X`,
parametrized by arc length. The suspension over the image of `σ` is convex in `Σ(X)`, and it is
isometric to a convex subset of the unit sphere `S²`. -/
theorem exercise_3_6_22_2 [EMetricSpace X] {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ π) {σ : Icc 0 L → X}
    (hσ : Isometry σ) :
    IsMetricallyConvex {p : KCone 1 X | ∃ r t, p = .mk 1 r (σ t)} ∧
      ∃ F : {p : KCone 1 X | ∃ r t, p = .mk 1 r (σ t)} → AngSphere (WithLp 2 (ℝ × ℂ)),
        Isometry F ∧ IsMetricallyConvex (range F) := by
  have : Nonempty (Icc 0 L) := ⟨⟨0, le_rfl, hL⟩⟩
  rw [← KCone.range_overPath hσ]
  refine ⟨KCone.isMetricallyConvex_range_overPath hL hσ, ?_⟩
  obtain ⟨F, hF, hF'⟩ := KCone.exists_isometry_modelPlane 1 hL hL' hσ
  refine ⟨KCone.sphereEquiv ℂ ∘ F, (KCone.sphereEquiv ℂ).isometry.comp hF, ?_⟩
  rw [isMetricallyConvex_iff_isGeodesicSegment] at hF' ⊢
  rintro - ⟨x, rfl⟩ - ⟨y, rfl⟩
  obtain ⟨γ, hγ, hm⟩ := hF' _ (mem_range_self x) _ (mem_range_self y)
  refine ⟨_, hγ.comp_isometry (KCone.sphereEquiv ℂ).isometry, fun t ht => ?_⟩
  obtain ⟨z, hz⟩ := hm ht
  exact ⟨z, by simp [hz]⟩

/-- **Exercise 3.6.22 (3)** (p. 95): the metric of the suspension over a length space is intrinsic.
More precisely, it is intrinsic (strictly intrinsic) if and only if the metric of `X` is so at
distances less than `π`. -/
theorem exercise_3_6_22_3 [EMetricSpace X] [Nonempty X] :
    (IsLengthSpace X → IsLengthSpace (KCone 1 X)) ∧
      (IsLengthSpace (KCone 1 X) ↔ IsIntrinsicBelow (ENNReal.ofReal π) X) ∧
      (IsGeodesicSpace (KCone 1 X) ↔ IsStrictlyIntrinsicBelow (ENNReal.ofReal π) X) :=
  ⟨fun _ => inferInstance, KCone.isLengthSpace_iff, KCone.isGeodesicSpace_iff⟩

end MetricGeometry
