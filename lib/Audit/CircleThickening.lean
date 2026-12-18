module

import TopComb.MetricThickening.CircleThickening
import TopComb.MetricThickening.Circle.CaseGeneral

/-! Axiom audits for the shared circle metric-thickening and orbitope results of
arXiv:1907.06276 and the homotopy types cited in arXiv:2106.14677. -/

#check TopComb.CircleThickening.exists_small_zero_hull_circle
/-- info: 'TopComb.CircleThickening.exists_small_zero_hull_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_small_zero_hull_circle

#check TopComb.CircleThickening.exists_small_antipodal_balance_circle
/-- info: 'TopComb.CircleThickening.exists_small_antipodal_balance_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_small_antipodal_balance_circle

#check TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_circle_scale
/-- info: 'TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_circle_scale'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_circle_scale

#check TopComb.CircleThickening.symMomentGeo_avoids_zero_below_critical_scale
/-- info: 'TopComb.CircleThickening.symMomentGeo_avoids_zero_below_critical_scale'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.symMomentGeo_avoids_zero_below_critical_scale

#check TopComb.CircleThickening.exists_small_zero_hull_odd_sphere
/-- info: 'TopComb.CircleThickening.exists_small_zero_hull_odd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_small_zero_hull_odd_sphere

#check TopComb.CircleThickening.exists_small_zero_hull_even_sphere
/-- info: 'TopComb.CircleThickening.exists_small_zero_hull_even_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_small_zero_hull_even_sphere

#check TopComb.CircleThickening.exists_zero_hull_at_simplex_angle
/-- info: 'TopComb.CircleThickening.exists_zero_hull_at_simplex_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_zero_hull_at_simplex_angle

#check TopComb.CircleThickening.inclusion_avoids_zero_below_simplex_angle
/-- info: 'TopComb.CircleThickening.inclusion_avoids_zero_below_simplex_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.inclusion_avoids_zero_below_simplex_angle

#check TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_simplex_angle
/-- info: 'TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_simplex_angle'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_simplex_angle

#check TopComb.CircleThickening.det_momentMatrix_eq_prod_sin
/-- info: 'TopComb.CircleThickening.det_momentMatrix_eq_prod_sin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.det_momentMatrix_eq_prod_sin

#check TopComb.CircleThickening.det_momentMatrix_eq_prod_sin_explicit
/-- info: 'TopComb.CircleThickening.det_momentMatrix_eq_prod_sin_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.det_momentMatrix_eq_prod_sin_explicit

#check TopComb.CircleThickening.det_momentMatrix_minor
/-- info: 'TopComb.CircleThickening.det_momentMatrix_minor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.det_momentMatrix_minor

#check TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount
/-- info: 'TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount

#check TopComb.CircleThickening.farkas_alternative
/-- info: 'TopComb.CircleThickening.farkas_alternative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.farkas_alternative

#check TopComb.CircleThickening.cone_inter_eq_zero_of_separator
/-- info: 'TopComb.CircleThickening.cone_inter_eq_zero_of_separator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.cone_inter_eq_zero_of_separator

#check TopComb.CircleThickening.exists_rakedPoly_alternating_signs
/-- info: 'TopComb.CircleThickening.exists_rakedPoly_alternating_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_rakedPoly_alternating_signs

#check TopComb.CircleThickening.exists_momentSeparator_alternating_signs
/-- info: 'TopComb.CircleThickening.exists_momentSeparator_alternating_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_momentSeparator_alternating_signs

#check TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero
/-- info: 'TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero

#check TopComb.CircleThickening.isProperFace_orbitope_two_iff
/-- info: 'TopComb.CircleThickening.isProperFace_orbitope_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isProperFace_orbitope_two_iff

#check TopComb.CircleThickening.isProperFace_orbitope_one_iff
/-- info: 'TopComb.CircleThickening.isProperFace_orbitope_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isProperFace_orbitope_one_iff

#check TopComb.CircleThickening.zero_mem_interior_orbitope
/-- info: 'TopComb.CircleThickening.zero_mem_interior_orbitope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.zero_mem_interior_orbitope

#check TopComb.CircleThickening.isCompact_orbitope
/-- info: 'TopComb.CircleThickening.isCompact_orbitope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isCompact_orbitope

#check TopComb.CircleThickening.exists_vertices_properFace_one
/-- info: 'TopComb.CircleThickening.exists_vertices_properFace_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_vertices_properFace_one

#check TopComb.CircleThickening.exists_vertices_properFace_two
/-- info: 'TopComb.CircleThickening.exists_vertices_properFace_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_vertices_properFace_two

#check TopComb.CircleThickening.exists_vertices_properFace_le_two
/-- info: 'TopComb.CircleThickening.exists_vertices_properFace_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_vertices_properFace_le_two

#check TopComb.CircleThickening.isCircleForm_rakedPoly
/-- info: 'TopComb.CircleThickening.isCircleForm_rakedPoly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isCircleForm_rakedPoly

#check TopComb.CircleThickening.isCircleForm_rakedPolyDeriv
/-- info: 'TopComb.CircleThickening.isCircleForm_rakedPolyDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isCircleForm_rakedPolyDeriv

#check TopComb.CircleThickening.hasDerivAt_rakedPoly
/-- info: 'TopComb.CircleThickening.hasDerivAt_rakedPoly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.hasDerivAt_rakedPoly

#check TopComb.CircleThickening.dist_le_of_rakedPoly_max
/-- info: 'TopComb.CircleThickening.dist_le_of_rakedPoly_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.dist_le_of_rakedPoly_max

#check TopComb.CircleThickening.card_le_of_rakedPoly_max
/-- info: 'TopComb.CircleThickening.card_le_of_rakedPoly_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.card_le_of_rakedPoly_max

#check TopComb.CircleThickening.affineIndepOn_symTrigMoment
/-- info: 'TopComb.CircleThickening.affineIndepOn_symTrigMoment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.affineIndepOn_symTrigMoment

#check TopComb.CircleThickening.affineIndepOn_of_rakedPoly_max
/-- info: 'TopComb.CircleThickening.affineIndepOn_of_rakedPoly_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.affineIndepOn_of_rakedPoly_max

#check TopComb.CircleThickening.exists_finset_rakedPoly_max
/-- info: 'TopComb.CircleThickening.exists_finset_rakedPoly_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_finset_rakedPoly_max

#check TopComb.CircleThickening.IsProperFace.exists_rakedPoly_max_finset
/-- info: 'TopComb.CircleThickening.IsProperFace.exists_rakedPoly_max_finset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.IsProperFace.exists_rakedPoly_max_finset

#check TopComb.CircleThickening.exists_vertices_properFace
/-- info: 'TopComb.CircleThickening.exists_vertices_properFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_vertices_properFace

#check TopComb.CircleThickening.mem_frontier_orbitope_iff
/-- info: 'TopComb.CircleThickening.mem_frontier_orbitope_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.mem_frontier_orbitope_iff

#check TopComb.CircleThickening.exists_face_vertices_of_mem_frontier
/-- info: 'TopComb.CircleThickening.exists_face_vertices_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_face_vertices_of_mem_frontier

#check TopComb.CircleThickening.exists_unique_rep_of_mem_frontier
/-- info: 'TopComb.CircleThickening.exists_unique_rep_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_unique_rep_of_mem_frontier

#check TopComb.CircleThickening.dist_le_of_mem_support_rep
/-- info: 'TopComb.CircleThickening.dist_le_of_mem_support_rep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.dist_le_of_mem_support_rep

#check TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_two
/-- info: 'TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_two

#check TopComb.CircleThickening.dist_le_of_mem_support_rep_two
/-- info: 'TopComb.CircleThickening.dist_le_of_mem_support_rep_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.dist_le_of_mem_support_rep_two

#check TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_one
/-- info: 'TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_one

#check TopComb.CircleThickening.rep_eq_dirac_of_mem_frontier_one
/-- info: 'TopComb.CircleThickening.rep_eq_dirac_of_mem_frontier_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.rep_eq_dirac_of_mem_frontier_one

#check TopComb.CircleThickening.continuous_smExt
/-- info: 'TopComb.CircleThickening.continuous_smExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuous_smExt

#check TopComb.CircleThickening.smExt_ne_zero
/-- info: 'TopComb.CircleThickening.smExt_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.smExt_ne_zero

#check TopComb.CircleThickening.smProj
/-- info: 'TopComb.CircleThickening.smProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.smProj

#check TopComb.CircleThickening.symMomentGeo_mem_of_isExtreme
/-- info: 'TopComb.CircleThickening.symMomentGeo_mem_of_isExtreme' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.symMomentGeo_mem_of_isExtreme

#check TopComb.CircleThickening.nonempty_frontier_orbitope_homeomorph_sphere
/-- info: 'TopComb.CircleThickening.nonempty_frontier_orbitope_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nonempty_frontier_orbitope_homeomorph_sphere

#check TopComb.CircleThickening.orbitope_one
/-- info: 'TopComb.CircleThickening.orbitope_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.orbitope_one

#check TopComb.CircleThickening.frontier_orbitope_one
/-- info: 'TopComb.CircleThickening.frontier_orbitope_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.frontier_orbitope_one

#check TopComb.CircleThickening.eq_dirac_of_smLaw_one_mem_sphere
/-- info: 'TopComb.CircleThickening.eq_dirac_of_smLaw_one_mem_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.eq_dirac_of_smLaw_one_mem_sphere

#check TopComb.CircleThickening.iota_one
/-- info: 'TopComb.CircleThickening.iota_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.iota_one

#check TopComb.CircleThickening.continuous_iotaAt_one
/-- info: 'TopComb.CircleThickening.continuous_iotaAt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuous_iotaAt_one

#check TopComb.CircleThickening.diameterCondition_one
/-- info: 'TopComb.CircleThickening.diameterCondition_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.diameterCondition_one

#check TopComb.CircleThickening.diameterConditionAt_one
/-- info: 'TopComb.CircleThickening.diameterConditionAt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.diameterConditionAt_one

#check TopComb.CircleThickening.nontrivial_of_sphere_retract
/-- info: 'TopComb.CircleThickening.nontrivial_of_sphere_retract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nontrivial_of_sphere_retract

#check TopComb.CircleThickening.nontrivial_groups_of_iota
/-- info: 'TopComb.CircleThickening.nontrivial_groups_of_iota' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nontrivial_groups_of_iota

#check TopComb.CircleThickening.pathConnectedSpace_vrm
/-- info: 'TopComb.CircleThickening.pathConnectedSpace_vrm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.pathConnectedSpace_vrm

#check TopComb.CircleThickening.nontrivial_groups_circle_below_two_pi_div_three
/-- info: 'TopComb.CircleThickening.nontrivial_groups_circle_below_two_pi_div_three'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nontrivial_groups_circle_below_two_pi_div_three

#check TopComb.CircleThickening.homotopyEquiv_of_diameterConditionAt
/-- info: 'TopComb.CircleThickening.homotopyEquiv_of_diameterConditionAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.homotopyEquiv_of_diameterConditionAt

#check TopComb.CircleThickening.sphereHomotopyType_of_diameterCondition
/-- info: 'TopComb.CircleThickening.sphereHomotopyType_of_diameterCondition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.sphereHomotopyType_of_diameterCondition

#check TopComb.CircleThickening.circleHomotopyType_of_diameterCondition
/-- info: 'TopComb.CircleThickening.circleHomotopyType_of_diameterCondition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.circleHomotopyType_of_diameterCondition

#check TopComb.CircleThickening.vrm_lt_two_pi_div_three
/-- info: 'TopComb.CircleThickening.vrm_lt_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.vrm_lt_two_pi_div_three

#check TopComb.CircleThickening.smExt_iota_two
/-- info: 'TopComb.CircleThickening.smExt_iota_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.smExt_iota_two

#check TopComb.CircleThickening.iota_smExt_two
/-- info: 'TopComb.CircleThickening.iota_smExt_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.iota_smExt_two

#check TopComb.CircleThickening.continuousOn_iota_two
/-- info: 'TopComb.CircleThickening.continuousOn_iota_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuousOn_iota_two

#check TopComb.CircleThickening.frontier_orbitope_zero
/-- info: 'TopComb.CircleThickening.frontier_orbitope_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.frontier_orbitope_zero

#check TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier
/-- info: 'TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier

#check TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier
/-- info: 'TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier

#check TopComb.CircleThickening.smExt_iota_of_mem_frontier
/-- info: 'TopComb.CircleThickening.smExt_iota_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.smExt_iota_of_mem_frontier

#check TopComb.CircleThickening.iota_smExt_of_mem_frontier
/-- info: 'TopComb.CircleThickening.iota_smExt_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.iota_smExt_of_mem_frontier

#check TopComb.CircleThickening.card_support_le_of_mem_frontier
/-- info: 'TopComb.CircleThickening.card_support_le_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.card_support_le_of_mem_frontier

#check TopComb.CircleThickening.isCompact_boundaryLaws
/-- info: 'TopComb.CircleThickening.isCompact_boundaryLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.isCompact_boundaryLaws

#check TopComb.CircleThickening.continuousOn_iota
/-- info: 'TopComb.CircleThickening.continuousOn_iota' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuousOn_iota

#check TopComb.CircleThickening.continuous_iotaAt
/-- info: 'TopComb.CircleThickening.continuous_iotaAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuous_iotaAt

#check TopComb.CircleThickening.nontrivial_groups_circle
/-- info: 'TopComb.CircleThickening.nontrivial_groups_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nontrivial_groups_circle

#check TopComb.CircleThickening.diameterCondition_imp_sphereHomotopyType
/-- info: 'TopComb.CircleThickening.diameterCondition_imp_sphereHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.diameterCondition_imp_sphereHomotopyType

#check TopComb.CircleThickening.continuous_iotaAt_two
/-- info: 'TopComb.CircleThickening.continuous_iotaAt_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.continuous_iotaAt_two

#check TopComb.CircleThickening.nontrivial_groups_circle_below_four_pi_div_five
/-- info: 'TopComb.CircleThickening.nontrivial_groups_circle_below_four_pi_div_five'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.nontrivial_groups_circle_below_four_pi_div_five

#check TopComb.CircleThickening.threeSphereHomotopyType_of_diameterCondition
/-- info: 'TopComb.CircleThickening.threeSphereHomotopyType_of_diameterCondition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.threeSphereHomotopyType_of_diameterCondition

#check TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc
/-- info: 'TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc

#check TopComb.CircleThickening.arc_or_triangle_of_dist_le
/-- info: 'TopComb.CircleThickening.arc_or_triangle_of_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.arc_or_triangle_of_dist_le

#check TopComb.CircleThickening.mem_convexHull_of_mem_hull_of_mem_frontier
/-- info: 'TopComb.CircleThickening.mem_convexHull_of_mem_hull_of_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.mem_convexHull_of_mem_hull_of_mem_frontier

#check TopComb.CircleThickening.diameterConditionAt_two_critical
/-- info: 'TopComb.CircleThickening.diameterConditionAt_two_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.diameterConditionAt_two_critical

#check TopComb.CircleThickening.diam_support_eq_union_iota_critical
/-- info: 'TopComb.CircleThickening.diam_support_eq_union_iota_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.diam_support_eq_union_iota_critical

#check TopComb.CircleThickening.vrm_two_pi_div_three
/-- info: 'TopComb.CircleThickening.vrm_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleThickening.vrm_two_pi_div_three

#check TopComb.MetricThickening.nonempty_circleHomotopyEquiv
/-- info: 'TopComb.MetricThickening.nonempty_circleHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.nonempty_circleHomotopyEquiv

#check TopComb.MetricThickening.nonempty_circleCriticalHomotopyEquiv
/-- info: 'TopComb.MetricThickening.nonempty_circleCriticalHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.nonempty_circleCriticalHomotopyEquiv
