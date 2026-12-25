module

import NormedGH

/-! Statements of the formalized results of arXiv:2607.18447 and a `#print axioms` guard for
each. -/

#check NormedGH.relChebyshevRadius

#check NormedGH.chebyshevRadius

#check NormedGH.jungConst

#check NormedGH.relJungConst

#check NormedGH.IntersectionProperty

#check NormedGH.IsCylindrical

#check NormedGH.outerSet

#check NormedGH.ballCover

#check NormedGH.jungConst_le_one

/--
info: 'NormedGH.jungConst_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_le_one

#check NormedGH.half_le_jungConst

/--
info: 'NormedGH.half_le_jungConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.half_le_jungConst

#check NormedGH.chebyshevRadius_le_jungConst_mul_diam

/--
info: 'NormedGH.chebyshevRadius_le_jungConst_mul_diam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.chebyshevRadius_le_jungConst_mul_diam

#check NormedGH.jungConst_eq_sSup_diam_eq_one

/--
info: 'NormedGH.jungConst_eq_sSup_diam_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_eq_sSup_diam_eq_one

#check NormedGH.jungConst_le_relJungConst

/--
info: 'NormedGH.jungConst_le_relJungConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_le_relJungConst

#check NormedGH.relJungConst_le_one

/--
info: 'NormedGH.relJungConst_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relJungConst_le_one

#check NormedGH.relChebyshevRadius_convexHull_le

/--
info: 'NormedGH.relChebyshevRadius_convexHull_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relChebyshevRadius_convexHull_le

#check NormedGH.relChebyshevRadius_convexHull

/--
info: 'NormedGH.relChebyshevRadius_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relChebyshevRadius_convexHull

#check NormedGH.relJungConst_eq_sSup_convex

/--
info: 'NormedGH.relJungConst_eq_sSup_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relJungConst_eq_sSup_convex

#check NormedGH.jungConst_pi

/--
info: 'NormedGH.jungConst_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_pi

#check NormedGH.jungConst_eq_one_of_forall_dist_eq

/--
info: 'NormedGH.jungConst_eq_one_of_forall_dist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_eq_one_of_forall_dist_eq

#check NormedGH.remark_2_7

/--
info: 'NormedGH.remark_2_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.remark_2_7

#check NormedGH.lemma_3_2

/--
info: 'NormedGH.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_3_2

#check NormedGH.lemma_3_3

/--
info: 'NormedGH.lemma_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_3_3

#check NormedGH.lemma_3_4

/--
info: 'NormedGH.lemma_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_3_4

#check NormedGH.theorem_3_1

/--
info: 'NormedGH.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.theorem_3_1

#check NormedGH.corollary_3_5

/--
info: 'NormedGH.corollary_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.corollary_3_5

#check NormedGH.lemma_5_1

/--
info: 'NormedGH.lemma_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_5_1

#check NormedGH.lemma_5_2

/--
info: 'NormedGH.lemma_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_5_2

#check NormedGH.lemma_5_3

/--
info: 'NormedGH.lemma_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_5_3

#check NormedGH.lemma_4_1

/--
info: 'NormedGH.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_4_1

#check NormedGH.intersectionProperty_of_innerProductSpace

/--
info: 'NormedGH.intersectionProperty_of_innerProductSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.intersectionProperty_of_innerProductSpace

#check NormedGH.lemma_4_2

/--
info: 'NormedGH.lemma_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_4_2

#check NormedGH.lemma_4_3

/--
info: 'NormedGH.lemma_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_4_3

#check NormedGH.contractibleSpace_ball_diff_closedBall

/--
info: 'NormedGH.contractibleSpace_ball_diff_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_ball_diff_closedBall

#check NormedGH.convex_cone_ball_diff_closedBall

/--
info: 'NormedGH.convex_cone_ball_diff_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.convex_cone_ball_diff_closedBall

#check NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two

/--
info: 'NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two

#check NormedGH.lemma_4_4

/--
info: 'NormedGH.lemma_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lemma_4_4

#check NormedGH.contractibleSpace_iInter_ball_diff_closedBall_prod

/--
info: 'NormedGH.contractibleSpace_iInter_ball_diff_closedBall_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_iInter_ball_diff_closedBall_prod

#check NormedGH.exists_starConvex_iInter_ball_diff_closedBall_pi

/--
info: 'NormedGH.exists_starConvex_iInter_ball_diff_closedBall_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.exists_starConvex_iInter_ball_diff_closedBall_pi

#check NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_inner

/--
info: 'NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_inner

#check NormedGH.contractibleSpace_iInter_ball_diff_closedBall_pi

/--
info: 'NormedGH.contractibleSpace_iInter_ball_diff_closedBall_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_iInter_ball_diff_closedBall_pi

#check NormedGH.contractibleSpace_outerSet

/--
info: 'NormedGH.contractibleSpace_outerSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.contractibleSpace_outerSet

#check NormedGH.exists_ballCover_good

/--
info: 'NormedGH.exists_ballCover_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.exists_ballCover_good

#check NormedGH.exists_dist_lt_of_edistortion_lt

/--
info: 'NormedGH.exists_dist_lt_of_edistortion_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.exists_dist_lt_of_edistortion_lt

#check NormedGH.theorem_6_1

/--
info: 'NormedGH.theorem_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.theorem_6_1

#check NormedGH.theorem_6_1_general

/--
info: 'NormedGH.theorem_6_1_general' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.theorem_6_1_general

#check NormedGH.corollary_6_2

/--
info: 'NormedGH.corollary_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.corollary_6_2

#check NormedGH.corollary_6_2_general

/--
info: 'NormedGH.corollary_6_2_general' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.corollary_6_2_general

#check NormedGH.IntersectionProperty.of_linearIsometryEquiv

/--
info: 'NormedGH.IntersectionProperty.of_linearIsometryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.IntersectionProperty.of_linearIsometryEquiv

#check NormedGH.theorem_1_1

/--
info: 'NormedGH.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.theorem_1_1

#check NormedGH.theorem_1_1_general

/--
info: 'NormedGH.theorem_1_1_general' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.theorem_1_1_general
#check NormedGH.corollary_3_6_le_two

/--
info: 'NormedGH.corollary_3_6_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.corollary_3_6_le_two

#check NormedGH.corollary_3_6

/--
info: 'NormedGH.corollary_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.corollary_3_6

#check NormedGH.correspondenceEGHDist_eq_hausdorffEDist_pi

/--
info: 'NormedGH.correspondenceEGHDist_eq_hausdorffEDist_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.correspondenceEGHDist_eq_hausdorffEDist_pi

#check NormedGH.holeRadius_eq_hausdorffEDist
/--
info: 'NormedGH.holeRadius_eq_hausdorffEDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.holeRadius_eq_hausdorffEDist

#check NormedGH.holes_finite_iff_net
/--
info: 'NormedGH.holes_finite_iff_net' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.holes_finite_iff_net

#check NormedGH.finite_gh_iff_bounded_holes
/--
info: 'NormedGH.finite_gh_iff_bounded_holes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.finite_gh_iff_bounded_holes

#check NormedGH.mikhailov_tuzhilin_theorem_3_1
/--
info: 'NormedGH.mikhailov_tuzhilin_theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.mikhailov_tuzhilin_theorem_3_1

#check NormedGH.isometry_hilbertShift
/--
info: 'NormedGH.isometry_hilbertShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.isometry_hilbertShift

#check NormedGH.range_hilbertShift
/--
info: 'NormedGH.range_hilbertShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.range_hilbertShift

#check NormedGH.mikhailov_tuzhilin_example_3_1
/--
info: 'NormedGH.mikhailov_tuzhilin_example_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.mikhailov_tuzhilin_example_3_1

#check NormedGH.shift_range_unbounded_holes
/--
info: 'NormedGH.shift_range_unbounded_holes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.shift_range_unbounded_holes

#check NormedGH.ivanov_mikhailov_tuzhilin_9_2
/--
info: 'NormedGH.ivanov_mikhailov_tuzhilin_9_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.ivanov_mikhailov_tuzhilin_9_2

#check NormedGH.neighborhoodPath_zero
/--
info: 'NormedGH.neighborhoodPath_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.neighborhoodPath_zero

#check NormedGH.neighborhoodPath_one
/--
info: 'NormedGH.neighborhoodPath_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.neighborhoodPath_one

#check NormedGH.neighborhoodPath_dist
/--
info: 'NormedGH.neighborhoodPath_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.neighborhoodPath_dist

#check NormedGH.lineGeodesic_zero
/--
info: 'NormedGH.lineGeodesic_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lineGeodesic_zero

#check NormedGH.lineGeodesic_one
/--
info: 'NormedGH.lineGeodesic_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lineGeodesic_one

#check NormedGH.lineGeodesic_dist
/--
info: 'NormedGH.lineGeodesic_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.lineGeodesic_dist

#check NormedGH.ivanov_mikhailov_tuzhilin_9_3
/--
info: 'NormedGH.ivanov_mikhailov_tuzhilin_9_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.ivanov_mikhailov_tuzhilin_9_3

#check NormedGH.integerLattice_closed
/--
info: 'NormedGH.integerLattice_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.integerLattice_closed

#check NormedGH.ivanov_mikhailov_tuzhilin_9_5
/--
info: 'NormedGH.ivanov_mikhailov_tuzhilin_9_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.ivanov_mikhailov_tuzhilin_9_5

#check NormedGH.integerLattice_dist
/--
info: 'NormedGH.integerLattice_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.integerLattice_dist

#check NormedGH.ivanov_mikhailov_tuzhilin_9_6
/--
info: 'NormedGH.ivanov_mikhailov_tuzhilin_9_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.ivanov_mikhailov_tuzhilin_9_6

#check NormedGH.jungConst_le_finrank_div
/--
info: 'NormedGH.jungConst_le_finrank_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_le_finrank_div

#check NormedGH.jungConst_l1_eq_iff
/--
info: 'NormedGH.jungConst_l1_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_l1_eq_iff

#check NormedGH.jungConst_l1_le_of_even
/--
info: 'NormedGH.jungConst_l1_le_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_l1_le_of_even

#check NormedGH.jungConst_l1_of_isHadamard
/--
info: 'NormedGH.jungConst_l1_of_isHadamard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_l1_of_isHadamard

#check NormedGH.jungConst_eq_one_div_sqrt_two
/--
info: 'NormedGH.jungConst_eq_one_div_sqrt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.jungConst_eq_one_div_sqrt_two

#check NormedGH.relJungConst_pi
/--
info: 'NormedGH.relJungConst_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relJungConst_pi
