module

public import TopComb.AlexandrovDirections.Compactness
public import TopComb.AlexandrovDirections.ConeDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tangent cones and spaces of directions of Alexandrov spaces

Let `X` be an Alexandrov space of finite dimension with any lower curvature bound, and `p ∈ X`. The
tangent cone at `p`, the Euclidean cone over the space of directions, is the limit of the spaces
`λX`, whose curvature bounds tend to `0`. So it is an Alexandrov space of curvature at least `0`,
and the theorem on cones gives the structure of the space of directions.

## Main results

* `IsAlexandrov.isAlexandrov_tangentCone`, `IsAlexandrov.dimH_tangentCone`: **the tangent cone is an
  Alexandrov space of curvature at least `0` with the dimension of `X`.** The formula for the
  dimension holds also for infinite dimension.
* `IsAlexandrov.isAlexandrov_or_isAntipodalPair_spaceOfDirections`: the space of directions is an
  Alexandrov space of curvature at least `1`, or a pair of points at distance `π`.
* `IsAlexandrov.dimH_spaceOfDirections_add_one`: its dimension is smaller by `1` than that of `X`.
* `IsAlexandrov.isAlexandrov_spaceOfDirections`: **if the dimension of `X` is not `1`, the space of
  directions is an Alexandrov space of curvature at least `1`.**
* `IsAlexandrov.spaceOfDirections_of_dimH_eq_one`: if `X` has the dimension `1`, there are one or
  two directions, and two directions have the angle `π`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Corollaries 10.9.5 and
10.9.6.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.PointedConvergence
open TopComb.AlexandrovSpaces TopComb.AlexandrovCones TopComb.AlexandrovLimits
open TopComb.AlexandrovVolume TopComb.AlexandrovDirections
open scoped Topology ENNReal

namespace TopComb.AlexandrovSpaces.IsAlexandrov

variable {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X]
include H

variable (κ) in
/-- A point has a direction if and only if the space has another point. -/
theorem nonempty_spaceOfDirections_iff (p : X) :
    Nonempty (SpaceOfDirections p) ↔ Nontrivial X := by
  rw [MetricAngles.nonempty_spaceOfDirections_iff]
  constructor
  · rintro ⟨γ⟩
    obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
    exact ⟨p, γ.toFun a, dist_pos.1 (by rw [dist_source hγ ha.le]; exact ha)⟩
  · intro _
    obtain ⟨x, hx⟩ := exists_ne p
    have := H.isGeodesicSpace
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p x
    exact (exists_isShortestTo hσ hx).nonempty

/-! ### The tangent cone -/

variable (κ) in
/-- **The tangent cone is an Alexandrov space of curvature at least `0`**, for every lower bound `κ`
of the curvature of a finite-dimensional Alexandrov space (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 10.9.5). -/
theorem isAlexandrov_tangentCone (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    IsAlexandrov 0 (TangentCone p) := by
  rcases H.exists_dimH_eq X κ with h | ⟨n, hn⟩
  · exact absurd h hX
  · exact (isAlexandrov_and_dimH_le_of_isTangentCone (κ := κ) hn.le
      (H.isTangentCone_apex κ hX p)).2.1

variable (κ) in
/-- The dimension of the tangent cone is not smaller than that of the space, because the logarithmic
map does not decrease distances by much. Finite dimension is not needed. -/
theorem le_dimH_tangentCone (p : X) :
    dimH (univ : Set X) ≤ dimH (univ : Set (TangentCone p)) := by
  have hκ : min κ 0 ≤ 0 := min_le_right κ 0
  have H' : IsAlexandrov (min κ 0) X := H.anti_curvature (min_le_left κ 0)
  have h : IsCBBOn (min κ 0) (closedBall p 1) := H'.isCBBOn_univ.mono (subset_univ _)
  have hsn : 0 < curvatureSine (min κ 0) 1 :=
    sn_pos one_pos (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos)
  rw [← H'.dimH_of_nonempty_interior (min κ 0) (s := closedBall p 1)
    ⟨p, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩]
  exact dimH_le_of_dist_le (f := logMap p) (div_pos hsn one_pos) (mapsTo_univ _ _)
    fun x hx y hy => h.dist_le_mul_dist_logMap hκ one_pos hx hy

variable (κ) in
/-- **The tangent cone has the dimension of the space** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Corollary 10.9.5). -/
theorem dimH_tangentCone (p : X) :
    dimH (univ : Set (TangentCone p)) = dimH (univ : Set X) := by
  refine le_antisymm ?_ (H.le_dimH_tangentCone κ p)
  rcases H.exists_dimH_eq X κ with h | ⟨n, hn⟩
  · rw [h]; exact le_top
  · rw [hn]
    exact (isAlexandrov_and_dimH_le_of_isTangentCone (κ := κ) hn.le
      (H.isTangentCone_apex κ (by rw [hn]; exact ENNReal.natCast_ne_top n) p)).2.2

/-! ### The space of directions -/

variable (κ) in
/-- **The space of directions is an Alexandrov space of curvature at least `1`, or a pair of points
at distance `π`**, at every point of a finite-dimensional Alexandrov space. For a space with one
point it is empty. -/
theorem isAlexandrov_or_isAntipodalPair_spaceOfDirections (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    IsAlexandrov 1 (SpaceOfDirections p) ∨ IsAntipodalPair (SpaceOfDirections p) :=
  have := H.isAlexandrov_tangentCone κ hX p
  isAlexandrov_or_isAntipodalPair 0 dist_spaceOfDirections_le

variable (κ) in
/-- **The dimension of the space of directions** is smaller by `1` than the dimension of the space
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.9.6). -/
theorem dimH_spaceOfDirections_add_one [Nontrivial X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    dimH (univ : Set (SpaceOfDirections p)) + 1 = dimH (univ : Set X) := by
  have := (H.nonempty_spaceOfDirections_iff κ p).2 inferInstance
  rw [← H.dimH_tangentCone κ p]
  rcases H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p with h | h
  · exact (dimH_kCone (SpaceOfDirections p) 0).symm
  · rw [h.dimH_eq_zero, zero_add]
    exact (h.dimH_kCone 0).symm

/-- In an Alexandrov space of dimension `n + 1` the spaces of directions have the dimension `n`. -/
theorem dimH_spaceOfDirections {n : ℕ} (hn : dimH (univ : Set X) = (n + 1 : ℕ)) (p : X) :
    dimH (univ : Set (SpaceOfDirections p)) = n := by
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [(subsingleton_univ (α := X)).dimH_zero] at hn
    exact absurd hn (by exact_mod_cast n.succ_ne_zero.symm)
  have h := H.dimH_spaceOfDirections_add_one κ (by rw [hn]; exact ENNReal.natCast_ne_top _) p
  rw [hn, Nat.cast_succ] at h
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h

variable (κ) in
/-- **The space of directions is an Alexandrov space of curvature at least `1`**, if the dimension
of the space is finite and not `1` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Corollary 10.9.6). -/
theorem isAlexandrov_spaceOfDirections (hX : dimH (univ : Set X) ≠ ⊤)
    (h1 : dimH (univ : Set X) ≠ 1) (p : X) : IsAlexandrov 1 (SpaceOfDirections p) := by
  refine (H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p).resolve_right fun h => h1 ?_
  rw [← H.dimH_tangentCone κ p]
  exact h.dimH_kCone 0

/-- **One-dimensional spaces**: in an Alexandrov space of dimension `1` there are one or two
directions at every point, and two directions have the angle `π` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Corollary 10.9.6). -/
theorem spaceOfDirections_of_dimH_eq_one (hn : dimH (univ : Set X) = 1) (p : X) :
    (∃ ξ : SpaceOfDirections p, ∀ ζ, ζ = ξ) ∨ IsAntipodalPair (SpaceOfDirections p) := by
  have hX : dimH (univ : Set X) ≠ ⊤ := by rw [hn]; exact ENNReal.one_ne_top
  refine (H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p).imp_left fun h => ?_
  have h0 : dimH (univ : Set (SpaceOfDirections p)) = (0 : ℕ) :=
    H.dimH_spaceOfDirections (n := 0) (by simpa using hn) p
  have := h.subsingleton_of_dimH_eq_zero (by simpa using h0)
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [(subsingleton_univ (α := X)).dimH_zero] at hn
    exact zero_ne_one hn
  obtain ⟨ξ⟩ := (H.nonempty_spaceOfDirections_iff κ p).2 inferInstance
  exact ⟨ξ, fun ζ => Subsingleton.elim _ _⟩

end TopComb.AlexandrovSpaces.IsAlexandrov
