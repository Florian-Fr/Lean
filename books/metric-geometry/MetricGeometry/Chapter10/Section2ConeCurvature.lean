module

public import TopComb.AlexandrovCones.Overview

/-!
# Chapter 10, Section 2: cones over Alexandrov spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Theorem 10.2.3, p. 355.

The `k`-cone over `X` is `KCone k X` (Example 10.2.2). Alexandrov spaces of curvature at least `k`
are the spaces with `IsAlexandrov k X`: complete, any two points joined by a shortest path, the
comparison for all triangles, and distances at most `π / √k` if `k > 0`; by
`definition_alexandrov_space_local` this agrees with the definition on p. 351. The space `X` is not
empty.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.MetricCones
open TopComb.AlexandrovCones TopComb.Discontinuity

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- **Theorem 10.2.3 (1)** (p. 355): if `X` is an Alexandrov space of curvature at least `1`, then
the `k`-cone over `X` is an Alexandrov space of curvature at least `k`. -/
theorem theorem_10_2_3_1 [Nonempty X] (k : ℝ) (hX : IsAlexandrov 1 X) :
    IsAlexandrov k (KCone k X) :=
  isAlexandrov_kCone k

/-- **Theorem 10.2.3 (2)** (p. 355): if the `k`-cone over `X` is an Alexandrov space of curvature at
least `k`, and all triangles in `X` have perimeter at most `2π`, then `X` is an Alexandrov space of
curvature at least `1`, or it consists of two points at distance `π`. -/
theorem theorem_10_2_3_2 (k : ℝ) (hK : IsAlexandrov k (KCone k X))
    (hX : ∀ x y z : X, dist x y + dist y z + dist x z ≤ 2 * π) :
    IsAlexandrov 1 X ∨ ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y :=
  isAlexandrov_or_isAntipodalPair k (dist_le_pi_of_perimeter_le fun x y z => by
    rw [dist_comm z x]
    exact hX x y z)

/-- **Theorem 10.2.3 (2)** (p. 355) with the hypothesis that distances in `X` are at most `π`, which
is part of the definition of the cone in 10.2.2. The bound for the perimeters of triangles is then a
consequence of the curvature bound for the cone. -/
theorem theorem_10_2_3_2_of_dist_le (k : ℝ) (hK : IsAlexandrov k (KCone k X))
    (hX : ∀ x y : X, dist x y ≤ π) :
    (IsAlexandrov 1 X ∨ ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y) ∧
      ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π :=
  ⟨isAlexandrov_or_isAntipodalPair k hX, perimeter_le_of_kCone k hX⟩

/-- **Theorem 10.2.3**, both parts (p. 355): for a nonempty space `X` with distances at most `π` the
two conditions are equivalent. The trivial case of two points at distance `π` occurs for every `k`:
the cone is a line for `k ≤ 0` and a circle for `k > 0`. -/
theorem theorem_10_2_3 [Nonempty X] (k : ℝ) (hX : ∀ x y : X, dist x y ≤ π) :
    IsAlexandrov k (KCone k X) ↔
      IsAlexandrov 1 X ∨ ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y :=
  isAlexandrov_kCone_iff k hX

end MetricGeometry
