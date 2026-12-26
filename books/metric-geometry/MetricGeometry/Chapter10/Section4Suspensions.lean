module

public import TopComb.AlexandrovCones.Overview
public import TopComb.Globalization.Diameter

/-!
# Chapter 10, Section 4: maximal diameter

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 10.4.3, p. 365.

The suspension over `Y` is the spherical cone `KCone 1 Y` (Example 10.2.2). The set `Y` of the hint
is `equator p q`, the set of points at distance `π / 2` from `p` and `q`. It is an Alexandrov space
of curvature at least `1`, except if the space is the circle of length `2π`: then `Y` consists of
two points at distance `π`. The same two cases occur in Theorem 10.2.3 (2).
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.MetricCones
open TopComb.AlexandrovCones TopComb.Globalization TopComb.Discontinuity

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- A compact length space of curvature at least `1` and diameter `π` is an Alexandrov space with
two points at distance `π`. -/
private theorem isAlexandrov_and_exists_of_diam [CompactSpace X] [IsLengthSpace X]
    [CurvatureGE 1 X] (hX : Metric.diam (univ : Set X) = π) :
    IsAlexandrov 1 X ∧ ∃ p q : X, dist p q = π := by
  have hle (x y : X) : dist x y ≤ π :=
    hX ▸ Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hA : IsAlexandrov 1 X := isAlexandrov_of_curvatureGE_of_locallyCompact fun h => by
    obtain ⟨x, y, hxy⟩ := h.exists_lt_dist
    rw [sqrt_one, div_one] at hxy
    exact (hle x y).not_gt hxy
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [univ_eq_empty_iff.2 h, Metric.diam_empty] at hX
    exact pi_pos.ne hX
  obtain ⟨⟨p, q⟩, -, hpq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_dist (α := X)).continuousOn
  exact ⟨hA, p, q, (hle p q).antisymm (hX ▸ Metric.diam_le_of_forall_dist_le dist_nonneg
    fun x _ y _ => hpq (mem_univ (x, y)))⟩

/-- **Exercise 10.4.3** (p. 365): a compact length space `X` of curvature at least `1` with diameter
`π` is isometric to the suspension over a compact space `Y`, which is an Alexandrov space of
curvature at least `1` or consists of two points at distance `π`. If `p`, `q` are points at distance
`π`, then `Y` can be taken as the set of points at distance `π / 2` from `p` and `q`, with `p` and
`q` as poles. -/
theorem exercise_10_4_3 [CompactSpace X] [IsLengthSpace X] [CurvatureGE 1 X]
    (hX : Metric.diam (univ : Set X) = π) :
    ∃ p q : X, dist p q = π ∧ ∃ Y : Set X, Y = {x | dist p x = π / 2 ∧ dist q x = π / 2} ∧
      Y.Nonempty ∧ IsCompact Y ∧
      (IsAlexandrov 1 Y ∨ ∃ x y : Y, dist x y = π ∧ ∀ z, z = x ∨ z = y) ∧
        ∃ e : KCone 1 Y ≃ᵢ X, e .apex = p ∧ e .coapex = q := by
  obtain ⟨h, p, q, hpq⟩ := isAlexandrov_and_exists_of_diam hX
  obtain ⟨e, he, he', -⟩ := exists_kCone_equator_equiv hpq
  exact ⟨p, q, hpq, _, rfl, nonempty_equator hpq, (isClosed_equator p q).isCompact,
    isAlexandrov_or_isAntipodalPair_equator hpq, e, he, he'⟩

/-- **Exercise 10.4.3** (p. 365), as printed, for a space that is not the circle of length `2π`:
the space `Y` is a compact Alexandrov space of curvature at least `1`. -/
theorem exercise_10_4_3_of_not_circle [CompactSpace X] [IsLengthSpace X] [CurvatureGE 1 X]
    (hX : Metric.diam (univ : Set X) = π) (hS : IsEmpty (X ≃ᵢ AngSphere ℂ)) :
    ∃ Y : Set X, Y.Nonempty ∧ IsCompact Y ∧ IsAlexandrov 1 Y ∧ Nonempty (KCone 1 Y ≃ᵢ X) := by
  obtain ⟨h, p, q, hpq⟩ := isAlexandrov_and_exists_of_diam hX
  obtain ⟨e, -⟩ := exists_kCone_equator_equiv hpq
  exact ⟨_, nonempty_equator hpq, (isClosed_equator p q).isCompact, isAlexandrov_equator hpq hS,
    ⟨e⟩⟩

/-- **Exercise 10.4.3** (p. 365), the circle of length `2π`: it is a compact Alexandrov space of
curvature at least `1` with diameter `π`, and every space `Y` with distances at most `π` whose
suspension is isometric to it consists of two points at distance `π`. -/
theorem exercise_10_4_3_circle :
    CompactSpace (AngSphere ℂ) ∧ IsAlexandrov 1 (AngSphere ℂ) ∧
      Metric.diam (univ : Set (AngSphere ℂ)) = π ∧
      ∀ (Y : Type*) [MetricSpace Y], (∀ x y : Y, dist x y ≤ π) →
        Nonempty (KCone 1 Y ≃ᵢ AngSphere ℂ) → ∃ x y : Y, dist x y = π ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨inferInstance, isAlexandrov_circle, ?_, fun Y _ hY ⟨e⟩ =>
    isAntipodalPair_of_circle_equiv hY e⟩
  refine (Metric.diam_le_of_forall_dist_le pi_pos.le fun x _ y _ =>
    AngSphere.dist_le_pi x y).antisymm ?_
  rw [← AngSphere.dist_self_neg (circlePoint 0)]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- **Exercise 10.4.3** without compactness: the Alexandrov spaces of curvature at least `1` with
two points at distance `π` are the suspensions over nonempty spaces that are Alexandrov spaces of
curvature at least `1` or consist of two points at distance `π`. -/
theorem exercise_10_4_3_iff : (IsAlexandrov 1 X ∧ ∃ p q : X, dist p q = π) ↔
    ∃ Y : Set X, Y.Nonempty ∧
      (IsAlexandrov 1 Y ∨ ∃ x y : Y, dist x y = π ∧ ∀ z, z = x ∨ z = y) ∧
        Nonempty (KCone 1 Y ≃ᵢ X) :=
  isAlexandrov_and_exists_dist_eq_pi_iff

end MetricGeometry
