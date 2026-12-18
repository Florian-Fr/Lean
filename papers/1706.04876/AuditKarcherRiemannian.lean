module

import MetricReconstruction.KarcherRiemannian
import MetricReconstruction.KarcherRipsReconstruction
import MetricReconstruction.KarcherEndpointRanges

/-! Statements and transitive axioms for the Riemannian reconstruction theorems. -/

#check MetricReconstruction.mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE

/--
info: 'MetricReconstruction.mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE

#check MetricReconstruction.existsUnique_karcherMean_riemannian

/--
info: 'MetricReconstruction.existsUnique_karcherMean_riemannian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_karcherMean_riemannian

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover

#check MetricReconstruction.exists_karcherReconstruction_scale

/--
info: 'MetricReconstruction.exists_karcherReconstruction_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_karcherReconstruction_scale

#check MetricReconstruction.mem_ball_of_karcherMinimizer_of_support_diam_lt

/--
info: 'MetricReconstruction.mem_ball_of_karcherMinimizer_of_support_diam_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_of_karcherMinimizer_of_support_diam_lt

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_support_diam_lt

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_support_diam_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_support_diam_lt

#check MetricReconstruction.existsUnique_karcherMean_riemannian_of_support_diam_lt

/--
info: 'MetricReconstruction.existsUnique_karcherMean_riemannian_of_support_diam_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_karcherMean_riemannian_of_support_diam_lt

#check MetricReconstruction.mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius

/--
info: 'MetricReconstruction.mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius

#check MetricReconstruction.existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius

/--
info: 'MetricReconstruction.existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_lt_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_lt_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_lt_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_lt_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_lt_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_lt_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_convexityRadius

#check MetricReconstruction.geodesicallyConvex_ball_of_le_convexityRadius

/--
info: 'MetricReconstruction.geodesicallyConvex_ball_of_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.geodesicallyConvex_ball_of_le_convexityRadius

#check MetricReconstruction.isNormalDomain_ball_of_half_le_convexityRadius

/--
info: 'MetricReconstruction.isNormalDomain_ball_of_half_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isNormalDomain_ball_of_half_le_convexityRadius

#check MetricReconstruction.exists_subset_ball_near_point_of_diam_le

/--
info: 'MetricReconstruction.exists_subset_ball_near_point_of_diam_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_subset_ball_near_point_of_diam_le

#check MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_support_diam_le

/--
info: 'MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_support_diam_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_support_diam_le

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius

#check MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_half_triple_le_convexityRadius

/--
info: 'MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_half_triple_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_half_triple_le_convexityRadius

#check MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_half_triple_le_convexityRadius

/--
info: 'MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_half_triple_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_half_triple_le_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius

#check MetricReconstruction.sq_midpoint_bound_of_cos_add_le

/--
info: 'MetricReconstruction.sq_midpoint_bound_of_cos_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sq_midpoint_bound_of_cos_add_le

#check MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three

/--
info: 'MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three

#check MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three

/--
info: 'MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three

#check MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three

/--
info: 'MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three
