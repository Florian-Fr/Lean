import TopComb.LengthSpaceLimits.Overview

/-! # Axiom audit for limits of length spaces -/

#check @TopComb.LengthSpaceLimits.isLengthSpace_of_tendsto
/--
info: 'TopComb.LengthSpaceLimits.isLengthSpace_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.isLengthSpace_of_tendsto

#check @TopComb.LengthSpaceLimits.isGeodesicSpace_of_tendsto
/--
info: 'TopComb.LengthSpaceLimits.isGeodesicSpace_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.isGeodesicSpace_of_tendsto

#check @TopComb.LengthSpaceLimits.isClosed_setOf_isLengthSpace
/--
info: 'TopComb.LengthSpaceLimits.isClosed_setOf_isLengthSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.isClosed_setOf_isLengthSpace

#check @TopComb.LengthSpaceLimits.intrinsicEDist_compl_le
/--
info: 'TopComb.LengthSpaceLimits.intrinsicEDist_compl_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.intrinsicEDist_compl_le

#check @TopComb.LengthSpaceLimits.tendsto_compl_of_intrinsicEDist_le
/--
info: 'TopComb.LengthSpaceLimits.tendsto_compl_of_intrinsicEDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.tendsto_compl_of_intrinsicEDist_le

#check @TopComb.LengthSpaceLimits.tendsto_sphere_ballComplement
/--
info: 'TopComb.LengthSpaceLimits.tendsto_sphere_ballComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.tendsto_sphere_ballComplement

#check @TopComb.LengthSpaceLimits.exists_metricSpace_sphere_ballComplement
/--
info: 'TopComb.LengthSpaceLimits.exists_metricSpace_sphere_ballComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_metricSpace_sphere_ballComplement

#check @TopComb.LengthSpaceLimits.not_tendsto_circle_ballComplement
/--
info: 'TopComb.LengthSpaceLimits.not_tendsto_circle_ballComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.not_tendsto_circle_ballComplement

#check @TopComb.LengthSpaceLimits.exists_finiteMetricGraph_correspondenceEGHDist_le
/--
info: 'TopComb.LengthSpaceLimits.exists_finiteMetricGraph_correspondenceEGHDist_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_finiteMetricGraph_correspondenceEGHDist_le

#check @TopComb.LengthSpaceLimits.exists_tendsto_finiteMetricGraph
/--
info: 'TopComb.LengthSpaceLimits.exists_tendsto_finiteMetricGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_tendsto_finiteMetricGraph

#check @TopComb.LengthSpaceLimits.correspondenceEGHDist_graphSpace_le
/--
info: 'TopComb.LengthSpaceLimits.correspondenceEGHDist_graphSpace_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.correspondenceEGHDist_graphSpace_le

#check @TopComb.LengthSpaceLimits.exists_graphSpace_isometryEquiv_of_pos
/--
info: 'TopComb.LengthSpaceLimits.exists_graphSpace_isometryEquiv_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_graphSpace_isometryEquiv_of_pos

#check @TopComb.LengthSpaceLimits.exists_isometryEquiv_finiteMetricGraph_of_tendsto
/--
info: 'TopComb.LengthSpaceLimits.exists_isometryEquiv_finiteMetricGraph_of_tendsto'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_isometryEquiv_finiteMetricGraph_of_tendsto

#check @TopComb.LengthSpaceLimits.compactSpace_graphSpace
/--
info: 'TopComb.LengthSpaceLimits.compactSpace_graphSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.compactSpace_graphSpace

#check @TopComb.LengthSpaceLimits.exists_isometryEquiv_graphSpace_of_tendsto_of_vertices
/--
info: 'TopComb.LengthSpaceLimits.exists_isometryEquiv_graphSpace_of_tendsto_of_vertices'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_isometryEquiv_graphSpace_of_tendsto_of_vertices

#check @TopComb.IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry
/--
info: 'TopComb.IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry

#check @TopComb.LengthSpaceLimits.eventually_exists_continuous_isApproxIsometry_of_chartedSpace
/--
info: 'TopComb.LengthSpaceLimits.eventually_exists_continuous_isApproxIsometry_of_chartedSpace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.LengthSpaceLimits.eventually_exists_continuous_isApproxIsometry_of_chartedSpace

#check @TopComb.LengthSpaceLimits.exists_seq_continuous_isApproxIsometry
/--
info: 'TopComb.LengthSpaceLimits.exists_seq_continuous_isApproxIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_seq_continuous_isApproxIsometry

#check @TopComb.LengthSpaceLimits.coarseFunctor_eq_map
/--
info: 'TopComb.LengthSpaceLimits.coarseFunctor_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.coarseFunctor_eq_map

#check @TopComb.LengthSpaceLimits.exists_coarseFunctor_map_eq
/--
info: 'TopComb.LengthSpaceLimits.exists_coarseFunctor_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_coarseFunctor_map_eq

#check @TopComb.LengthSpaceLimits.exists_forall_surjective_fundamentalGroup
/--
info: 'TopComb.LengthSpaceLimits.exists_forall_surjective_fundamentalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_forall_surjective_fundamentalGroup

#check @TopComb.LengthSpaceLimits.eventually_forall_exists_surjective_fundamentalGroup
/--
info: 'TopComb.LengthSpaceLimits.eventually_forall_exists_surjective_fundamentalGroup'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.eventually_forall_exists_surjective_fundamentalGroup

#check @TopComb.LengthSpaceLimits.eventually_forall_surjective_fundamentalGroup_map
/--
info: 'TopComb.LengthSpaceLimits.eventually_forall_surjective_fundamentalGroup_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.eventually_forall_surjective_fundamentalGroup_map

#check @TopComb.LengthSpaceLimits.simplyConnectedSpace_of_tendsto
/--
info: 'TopComb.LengthSpaceLimits.simplyConnectedSpace_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.simplyConnectedSpace_of_tendsto

#check @TopComb.LengthSpaceLimits.not_tendsto_circle_of_simplyConnectedSpace
/--
info: 'TopComb.LengthSpaceLimits.not_tendsto_circle_of_simplyConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.not_tendsto_circle_of_simplyConnectedSpace

#check @TopComb.LengthSpaceLimits.tendsto_image_coe_Icc_addCircle
/--
info: 'TopComb.LengthSpaceLimits.tendsto_image_coe_Icc_addCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.tendsto_image_coe_Icc_addCircle

#check @TopComb.LengthSpaceLimits.exists_forall_volume_ball_ge
/--
info: 'TopComb.LengthSpaceLimits.exists_forall_volume_ball_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_forall_volume_ball_ge

#check @TopComb.LengthSpaceLimits.exists_forall_exists_finset_net
/--
info: 'TopComb.LengthSpaceLimits.exists_forall_exists_finset_net' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaceLimits.exists_forall_exists_finset_net
