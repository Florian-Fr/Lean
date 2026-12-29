import TopComb.BorsukUlamForms.SetValued
import TopComb.Discontinuity.SphereDistortion

/-! # Axiom audit of the library: the distortion of functions from spheres to Euclidean spaces

Source: J. Dibble, *Distortion from spheres into Euclidean spaces*, arXiv:2504.02276. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/SphereDistortion.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.1: functions from the sphere of radius `r` in `ℝⁿ⁺¹` to `ℝⁿ`.
#check TopComb.Discontinuity.ofReal_le_mapEDistortion_sphere

/-- info: 'TopComb.Discontinuity.ofReal_le_mapEDistortion_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.ofReal_le_mapEDistortion_sphere

-- Theorem 1.1 in terms of pairs of points of the sphere `{x | ‖x‖ = r}`.
#check TopComb.Discontinuity.exists_lt_abs_norm_sub_sub_mul_angle_sphere

/-- info: 'TopComb.Discontinuity.exists_lt_abs_norm_sub_sub_mul_angle_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_lt_abs_norm_sub_sub_mul_angle_sphere

-- The bound of dimension `m` for functions to a space of dimension at most `m ≤ n`.
#check TopComb.Discontinuity.ofReal_le_mapEDistortion_roundSphere

/-- info: 'TopComb.Discontinuity.ofReal_le_mapEDistortion_roundSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.ofReal_le_mapEDistortion_roundSphere

-- Corollary 1.2: the distortion is larger than `π r / 2`.
#check TopComb.Discontinuity.ofReal_pi_mul_div_two_lt_mapEDistortion

/-- info: 'TopComb.Discontinuity.ofReal_pi_mul_div_two_lt_mapEDistortion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.ofReal_pi_mul_div_two_lt_mapEDistortion

-- Corollary 1.2 in terms of pairs of points.
#check TopComb.Discontinuity.exists_pi_mul_div_two_lt_abs

/-- info: 'TopComb.Discontinuity.exists_pi_mul_div_two_lt_abs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_pi_mul_div_two_lt_abs

-- The geodesic metric of the sphere of radius `r`.
#check TopComb.Discontinuity.intrinsicEDist_sphere_radius

/-- info: 'TopComb.Discontinuity.intrinsicEDist_sphere_radius' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.intrinsicEDist_sphere_radius

-- Theorem 1.3: vertices of two simplices that meet.
#check TopComb.Convex.exists_dist_vertices_le

/-- info: 'TopComb.Convex.exists_dist_vertices_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_dist_vertices_le

-- Theorem 1.3 for arbitrary sets.
#check TopComb.Convex.exists_dist_le_of_convexHull_inter

/-- info: 'TopComb.Convex.exists_dist_le_of_convexHull_inter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_dist_le_of_convexHull_inter

-- Sharpness of Theorem 1.3.
#check TopComb.Convex.exists_simplices_dist_eq_meetingRatio

/-- info: 'TopComb.Convex.exists_simplices_dist_eq_meetingRatio' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_simplices_dist_eq_meetingRatio

-- Orthogonal regular simplices of dimensions `k` and `m` with the same barycentre.
#check TopComb.Convex.exists_orthogonal_equilateral_simplices

/-- info: 'TopComb.Convex.exists_orthogonal_equilateral_simplices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_orthogonal_equilateral_simplices

-- Lemma 4.2: enclosing balls.
#check TopComb.Convex.exists_dist_le_of_mem_closedBall

/-- info: 'TopComb.Convex.exists_dist_le_of_mem_closedBall' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_dist_le_of_mem_closedBall

-- Lemma 4.4: the bound for given numbers of vertices.
#check TopComb.Convex.exists_dist_le_of_card

/-- info: 'TopComb.Convex.exists_dist_le_of_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_dist_le_of_card

-- Lemma 4.5: reduction of the number of vertices.
#check TopComb.Convex.exists_finset_card_add_le

/-- info: 'TopComb.Convex.exists_finset_card_add_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.exists_finset_card_add_le

-- The constants for even and odd dimension, and their monotonicity.
#check TopComb.Convex.meetingRatio_of_even

/-- info: 'TopComb.Convex.meetingRatio_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.meetingRatio_of_even

#check TopComb.Convex.meetingRatio_of_odd

/-- info: 'TopComb.Convex.meetingRatio_of_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.meetingRatio_of_odd

#check TopComb.Convex.meetingRatio_strictMono

/-- info: 'TopComb.Convex.meetingRatio_strictMono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.meetingRatio_strictMono

-- Theorem 2.2: functions from a circle to the line.
#check TopComb.Discontinuity.ofReal_le_mapEDistortion_circle

/-- info: 'TopComb.Discontinuity.ofReal_le_mapEDistortion_circle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.ofReal_le_mapEDistortion_circle

-- Example 2.3: the bound for the circle is attained.
#check TopComb.Discontinuity.exists_mapEDistortion_circle_eq

/-- info: 'TopComb.Discontinuity.exists_mapEDistortion_circle_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_mapEDistortion_circle_eq

-- Section 1: continuous maps have distortion at least `π r`, and a projection attains the bound.
#check TopComb.Discontinuity.ofReal_pi_mul_le_mapEDistortion_of_continuous

/-- info: 'TopComb.Discontinuity.ofReal_pi_mul_le_mapEDistortion_of_continuous' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.ofReal_pi_mul_le_mapEDistortion_of_continuous

#check TopComb.Discontinuity.exists_continuous_mapEDistortion_eq

/-- info: 'TopComb.Discontinuity.exists_continuous_mapEDistortion_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_continuous_mapEDistortion_eq

-- Corollary 3.3: the Borsuk–Ulam theorem for set-valued maps.
#check TopComb.BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph

/-- info: 'TopComb.BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph

#check TopComb.BorsukUlam.exists_inter_neg_nonempty

/-- info: 'TopComb.BorsukUlam.exists_inter_neg_nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_inter_neg_nonempty
