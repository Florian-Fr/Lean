import TopComb.LengthSpaces.Overview

/-! # Axiom audit for length spaces and curvature bounds -/

#check @TopComb.LengthSpaces.isGeodesicSpace_iff_exists_midpoint
#check @TopComb.LengthSpaces.isLengthSpace_iff_exists_approx_midpoint
#check @TopComb.LengthSpaces.isLengthSpace_iff_exists_chain
#check @TopComb.LengthSpaces.isLengthSpace_completion
#check @TopComb.LengthSpaces.hopfRinow_cohnVossen
#check @TopComb.LengthSpaces.isGeodesicSpace_of_completeSpace
#check @TopComb.LengthSpaces.isCATSpace_zero_iff
#check @TopComb.LengthSpaces.isCBBSpace_zero_iff
#check @TopComb.LengthSpaces.isCATOn_iff_compAngle_le
#check @TopComb.LengthSpaces.isCATOn_iff_pi_le
#check @TopComb.LengthSpaces.isCBBOn_iff_le_compAngle
#check @TopComb.LengthSpaces.isCBBOn_iff_le_pi
#check @TopComb.LengthSpaces.curvatureLE_iff_forall_segments
#check @TopComb.LengthSpaces.curvatureGE_iff_forall_segments
#check @TopComb.LengthSpaces.IsCATSpace.mono_curvature
#check @TopComb.LengthSpaces.CurvatureLE.mono_curvature
#check @TopComb.LengthSpaces.CurvatureGE.anti_curvature
#check @TopComb.LengthSpaces.IsCATSpace.of_dilation
#check @TopComb.LengthSpaces.IsCBBSpace.of_dilation
#check @TopComb.LengthSpaces.dist_eq_cevianDist_euclidean
#check @TopComb.LengthSpaces.AngSphere.dist_eq_cevianDist
#check @TopComb.LengthSpaces.HyperbolicSpace.dist_eq_cevianDist
#check @TopComb.LengthSpaces.tendsto_compAngleAt_iff
#check @TopComb.LengthSpaces.upperAngle_le_add
#check @TopComb.LengthSpaces.hasAngle_pi_of_isShortestOn
#check @TopComb.LengthSpaces.CurvatureLE.exists_hasAngle
#check @TopComb.LengthSpaces.CurvatureGE.exists_hasAngle
#check @TopComb.LengthSpaces.CurvatureGE.upperAngle_add_eq_pi
#check @TopComb.LengthSpaces.isCATSpace_iff_upperAngle_le
#check @TopComb.LengthSpaces.isCBBSpace_iff_compAngle_le_upperAngle
#check @TopComb.LengthSpaces.IsCBBSpace.quadruple
#check @TopComb.LengthSpaces.isCBBSpace_iff_quadruple
#check @TopComb.LengthSpaces.curvatureGE_iff_quadruple
#check @TopComb.LengthSpaces.eventually_dist_le_sub_mul_cos
#check @TopComb.LengthSpaces.IsCATSpace.hasDerivWithinAt_dist
#check @TopComb.LengthSpaces.IsCATSpace.isGeodConvex_ball
#check @TopComb.LengthSpaces.IsCATSpace.eqOn_of_isGeodesicSegment
#check @TopComb.LengthSpaces.IsCATSpace.isShortestOn_of_isLocalGeodesicOn
#check @TopComb.LengthSpaces.exists_projection
#check @TopComb.LengthSpaces.existsUnique_isCircumcenter
#check @TopComb.LengthSpaces.exists_mem_fixedPoints_of_isBounded_orbit
#check @TopComb.LengthSpaces.nonempty_fixedPoints_of_finite
#check @TopComb.LengthSpaces.convexOn_dist_apply
#check @TopComb.LengthSpaces.convexOn_infDist_apply
#check @TopComb.LengthSpaces.existsUnique_isFrechetBarycenter_two
#check @TauCeti.IsFrechetBarycenter.frechetPower_add_edist_sq_le
#check @TauCeti.IsFrechetBarycenter.mem_of_isGeodConvex
#check @TopComb.LengthSpaces.edist_barycenters_le_lintegral
#check @TopComb.LengthSpaces.edist_barycenters_le_wassersteinEDist
#check @TopComb.LengthSpaces.existsUnique_forall_sum_dist_sq_le
#check @TopComb.LengthSpaces.HyperbolicSpace.nonempty_fixedPoints_of_finite
#check @TopComb.LengthSpaces.two_pi_le_angle_add
#check @TopComb.LengthSpaces.compAngle_add_compAngle_le
#check @TopComb.LengthSpaces.isCATSpace_of_angleLE
#check @TopComb.LengthSpaces.isCATSpace_of_isClosed_union
#check @TopComb.LengthSpaces.exists_dist_add_dist_eq
#check @TopComb.LengthSpaces.isCATSpace_of_isComplete_inter
#check @TopComb.LengthSpaces.isCATSpace_glueSpace
#check @TopComb.LengthSpaces.isCATSpace_wedge
#check @TopComb.LengthSpaces.isCATZeroSpace_prod
#check @TopComb.LengthSpaces.isCBBZeroSpace_prod
#check @TopComb.LengthSpaces.isCATSpace_of_continuousOn
#check @TopComb.LengthSpaces.isCATSpace_of_properSpace
#check @TopComb.LengthSpaces.CurvatureLE.exists_isConvexRegion
#check @TopComb.LengthSpaces.IsWindowGeodesic.dist_le
#check @TopComb.LengthSpaces.IsWindowGeodesic.of_mapsTo
#check @TopComb.LengthSpaces.IsWindowGeodesic.exists_near
#check @TopComb.LengthSpaces.IsMetricLocalIsometry.exists_lift
#check @TopComb.LengthSpaces.IsMetricLocalIsometry.isCoveringMap
#check @TopComb.LengthSpaces.bijective_of_isCoveringMap
#check @TopComb.LengthSpaces.isMetricLocalIsometry_eval
#check @TopComb.LengthSpaces.completeSpace_geodesicsFrom
#check @TopComb.LengthSpaces.contractibleSpace_geodesicsFrom
#check @TopComb.LengthSpaces.isCoveringMap_eval
#check @TopComb.LengthSpaces.isGeodesicSpace_of_simplyConnectedSpace
#check @TopComb.LengthSpaces.uniqueBelow_of_simplyConnectedSpace
#check @TopComb.LengthSpaces.isCATSpace_of_simplyConnectedSpace
#check @TopComb.LengthSpaces.isShortestOn_of_simplyConnectedSpace

/-- info: 'TopComb.LengthSpaces.isGeodesicSpace_iff_exists_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isGeodesicSpace_iff_exists_midpoint

/-- info: 'TopComb.LengthSpaces.isLengthSpace_iff_exists_approx_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isLengthSpace_iff_exists_approx_midpoint

/-- info: 'TopComb.LengthSpaces.isLengthSpace_iff_exists_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isLengthSpace_iff_exists_chain

/-- info: 'TopComb.LengthSpaces.isLengthSpace_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isLengthSpace_completion

/-- info: 'TopComb.LengthSpaces.hopfRinow_cohnVossen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.hopfRinow_cohnVossen

/-- info: 'TopComb.LengthSpaces.isGeodesicSpace_of_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isGeodesicSpace_of_completeSpace

/-- info: 'TopComb.LengthSpaces.isCATSpace_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_zero_iff

/-- info: 'TopComb.LengthSpaces.isCBBSpace_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBSpace_zero_iff

/-- info: 'TopComb.LengthSpaces.isCATOn_iff_compAngle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATOn_iff_compAngle_le

/-- info: 'TopComb.LengthSpaces.isCATOn_iff_pi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATOn_iff_pi_le

/-- info: 'TopComb.LengthSpaces.isCBBOn_iff_le_compAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBOn_iff_le_compAngle

/-- info: 'TopComb.LengthSpaces.isCBBOn_iff_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBOn_iff_le_pi

/-- info: 'TopComb.LengthSpaces.curvatureLE_iff_forall_segments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.curvatureLE_iff_forall_segments

/-- info: 'TopComb.LengthSpaces.curvatureGE_iff_forall_segments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.curvatureGE_iff_forall_segments

/-- info: 'TopComb.LengthSpaces.IsCATSpace.mono_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.mono_curvature

/-- info: 'TopComb.LengthSpaces.CurvatureLE.mono_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureLE.mono_curvature

/-- info: 'TopComb.LengthSpaces.CurvatureGE.anti_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureGE.anti_curvature

/-- info: 'TopComb.LengthSpaces.IsCATSpace.of_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.of_dilation

/-- info: 'TopComb.LengthSpaces.IsCBBSpace.of_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCBBSpace.of_dilation

/-- info: 'TopComb.LengthSpaces.dist_eq_cevianDist_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.dist_eq_cevianDist_euclidean

/-- info: 'TopComb.LengthSpaces.AngSphere.dist_eq_cevianDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.AngSphere.dist_eq_cevianDist

/-- info: 'TopComb.LengthSpaces.HyperbolicSpace.dist_eq_cevianDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.HyperbolicSpace.dist_eq_cevianDist

/-- info: 'TopComb.LengthSpaces.tendsto_compAngleAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.tendsto_compAngleAt_iff

/-- info: 'TopComb.LengthSpaces.upperAngle_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.upperAngle_le_add

/-- info: 'TopComb.LengthSpaces.hasAngle_pi_of_isShortestOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.hasAngle_pi_of_isShortestOn

/-- info: 'TopComb.LengthSpaces.CurvatureLE.exists_hasAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureLE.exists_hasAngle

/-- info: 'TopComb.LengthSpaces.CurvatureGE.exists_hasAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureGE.exists_hasAngle

/-- info: 'TopComb.LengthSpaces.CurvatureGE.upperAngle_add_eq_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureGE.upperAngle_add_eq_pi

/-- info: 'TopComb.LengthSpaces.isCATSpace_iff_upperAngle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_iff_upperAngle_le

/-- info: 'TopComb.LengthSpaces.isCBBSpace_iff_compAngle_le_upperAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBSpace_iff_compAngle_le_upperAngle

/-- info: 'TopComb.LengthSpaces.IsCBBSpace.quadruple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCBBSpace.quadruple

/-- info: 'TopComb.LengthSpaces.isCBBSpace_iff_quadruple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBSpace_iff_quadruple

/-- info: 'TopComb.LengthSpaces.curvatureGE_iff_quadruple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.curvatureGE_iff_quadruple

/-- info: 'TopComb.LengthSpaces.eventually_dist_le_sub_mul_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.eventually_dist_le_sub_mul_cos

/-- info: 'TopComb.LengthSpaces.IsCATSpace.hasDerivWithinAt_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.hasDerivWithinAt_dist

/-- info: 'TopComb.LengthSpaces.IsCATSpace.isGeodConvex_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.isGeodConvex_ball

/-- info: 'TopComb.LengthSpaces.IsCATSpace.eqOn_of_isGeodesicSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.eqOn_of_isGeodesicSegment

/-- info: 'TopComb.LengthSpaces.IsCATSpace.isShortestOn_of_isLocalGeodesicOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsCATSpace.isShortestOn_of_isLocalGeodesicOn

/-- info: 'TopComb.LengthSpaces.exists_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.exists_projection

/-- info: 'TopComb.LengthSpaces.existsUnique_isCircumcenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.existsUnique_isCircumcenter

/-- info: 'TopComb.LengthSpaces.exists_mem_fixedPoints_of_isBounded_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.exists_mem_fixedPoints_of_isBounded_orbit

/-- info: 'TopComb.LengthSpaces.nonempty_fixedPoints_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.nonempty_fixedPoints_of_finite

/-- info: 'TopComb.LengthSpaces.convexOn_dist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.convexOn_dist_apply

/-- info: 'TopComb.LengthSpaces.convexOn_infDist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.convexOn_infDist_apply

/-- info: 'TopComb.LengthSpaces.existsUnique_isFrechetBarycenter_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.existsUnique_isFrechetBarycenter_two

/-- info: 'TauCeti.IsFrechetBarycenter.frechetPower_add_edist_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsFrechetBarycenter.frechetPower_add_edist_sq_le

/-- info: 'TauCeti.IsFrechetBarycenter.mem_of_isGeodConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsFrechetBarycenter.mem_of_isGeodConvex

/-- info: 'TopComb.LengthSpaces.edist_barycenters_le_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.edist_barycenters_le_lintegral

/-- info: 'TopComb.LengthSpaces.edist_barycenters_le_wassersteinEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.edist_barycenters_le_wassersteinEDist

/-- info: 'TopComb.LengthSpaces.existsUnique_forall_sum_dist_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.existsUnique_forall_sum_dist_sq_le

/-- info: 'TopComb.LengthSpaces.HyperbolicSpace.nonempty_fixedPoints_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.HyperbolicSpace.nonempty_fixedPoints_of_finite

/-- info: 'TopComb.LengthSpaces.two_pi_le_angle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.two_pi_le_angle_add

/-- info: 'TopComb.LengthSpaces.compAngle_add_compAngle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.compAngle_add_compAngle_le

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_angleLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_angleLE

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_isClosed_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_isClosed_union

/-- info: 'TopComb.LengthSpaces.exists_dist_add_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.exists_dist_add_dist_eq

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_isComplete_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_isComplete_inter

/-- info: 'TopComb.LengthSpaces.isCATSpace_glueSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_glueSpace

/-- info: 'TopComb.LengthSpaces.isCATSpace_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_wedge

/-- info: 'TopComb.LengthSpaces.isCATZeroSpace_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATZeroSpace_prod

/-- info: 'TopComb.LengthSpaces.isCBBZeroSpace_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCBBZeroSpace_prod

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_continuousOn

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_properSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_properSpace

/-- info: 'TopComb.LengthSpaces.CurvatureLE.exists_isConvexRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.CurvatureLE.exists_isConvexRegion

/-- info: 'TopComb.LengthSpaces.IsWindowGeodesic.dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsWindowGeodesic.dist_le

/-- info: 'TopComb.LengthSpaces.IsWindowGeodesic.of_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsWindowGeodesic.of_mapsTo

/-- info: 'TopComb.LengthSpaces.IsWindowGeodesic.exists_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsWindowGeodesic.exists_near

/-- info: 'TopComb.LengthSpaces.IsMetricLocalIsometry.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsMetricLocalIsometry.exists_lift

/-- info: 'TopComb.LengthSpaces.IsMetricLocalIsometry.isCoveringMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsMetricLocalIsometry.isCoveringMap

/-- info: 'TopComb.LengthSpaces.bijective_of_isCoveringMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.bijective_of_isCoveringMap

/-- info: 'TopComb.LengthSpaces.isMetricLocalIsometry_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isMetricLocalIsometry_eval

/-- info: 'TopComb.LengthSpaces.completeSpace_geodesicsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.completeSpace_geodesicsFrom

/-- info: 'TopComb.LengthSpaces.contractibleSpace_geodesicsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.contractibleSpace_geodesicsFrom

/-- info: 'TopComb.LengthSpaces.isCoveringMap_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCoveringMap_eval

/-- info: 'TopComb.LengthSpaces.isGeodesicSpace_of_simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isGeodesicSpace_of_simplyConnectedSpace

/-- info: 'TopComb.LengthSpaces.uniqueBelow_of_simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.uniqueBelow_of_simplyConnectedSpace

/-- info: 'TopComb.LengthSpaces.isCATSpace_of_simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isCATSpace_of_simplyConnectedSpace

/-- info: 'TopComb.LengthSpaces.isShortestOn_of_simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isShortestOn_of_simplyConnectedSpace
