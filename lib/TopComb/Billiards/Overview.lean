module

public import TopComb.Billiards.Development
public import TopComb.Billiards.HardBallsNondegenerate
public import TopComb.Billiards.ThreeBalls

/-!
# Semi-dispersing billiards: overview

This module imports the theory of billiards outside convex walls in Euclidean spaces. The source is
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.4.

`E` is a real inner product space of any dimension, and the *walls* are a family `B : ι → Set E` of
convex sets. The *table* `table B` is the closure of the complement of the walls.

## Trajectories

* `ReflectsAt C w u v`: the law of reflection for the velocities `u` and `v` before and after a
  collision with the wall `C` at `w`. The wall need not be smooth: the reflection is at a supporting
  hyperplane. For smooth walls see `isTrajectoryOn_iff_of_isSmoothAt`.
* `isMinOn_dist_add_dist_iff_reflectsAt`: the law of reflection is equivalent to the minimality of
  the length of the path among the paths through the wall.
* `IsTrajectoryOn B γ I`: the curve `γ` is a billiard trajectory at the times in `I`;
  `collisionTimes γ I` is the set of its collision times.
* `IsTrajectoryOn.exists_isItinerary`: on compact intervals trajectories are finite broken lines.
  `isTrajectoryOn_univ_of_breaks` constructs trajectories from broken lines.

## Lengths and the number of collisions

* `IsReflectedLine.sum_dist_le`: a trajectory is not longer than any broken line with the same
  endpoints that visits the same walls in the same order.
* `IsTrajectoryOn.sub_le_dist_add_dist`: the comparison with a common point of the walls.
* `exists_nhds_encard_collisionTimes_le`: for two walls with the nondegeneracy condition
  `IsNondegenerate` the number of collisions near a point has a uniform bound;
  `IsTrajectoryOn.encard_collisionTimes_le` has the bound `2 * (c + 1) ^ 2 + 4`.
* `exists_isDevelopment`, `IsTrajectoryOn.exists_development`: the development of a trajectory is a
  shortest path in a CAT(0) space that is glued from copies of `E`.

## Hard balls

* `isTrajectoryOn_configPoint_iff`: systems of balls with elastic collisions are billiards. The
  walls are cylinders (`ballWall`). See `isElasticCollision_iff` for the conservation laws.
* `isNondegenerate_ballWall`: the nondegeneracy condition holds for all systems of balls.
* `encard_collisionTimes_two_balls_le_one`, `exists_isTrajectoryOn_two_balls`: two balls collide at
  most once, and one collision occurs.
* `exists_isTrajectoryOn_three_balls`: three equal balls can collide four times.
-/

public section

open Set

namespace TopComb.Billiards

/-- For two walls that satisfy the nondegeneracy condition with the constant `1` for all distances,
every trajectory has at most `12` collisions in infinite time. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Fin 2 → Set E}
    (hB : ∀ i, Convex ℝ (B i)) (hnd : ∀ ε₀, IsNondegenerateWith B 1 ε₀) {γ : ℝ → E}
    (h : IsTrajectoryOn B γ univ) : (collisionTimes γ univ).encard ≤ 12 := by
  have := h.encard_collisionTimes_le_of_forall (by simp) hB hnd ordConnected_univ
  norm_num at this
  exact this

end TopComb.Billiards
