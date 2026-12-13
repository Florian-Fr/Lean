import TopComb.Discontinuity.AngularSphere
import TopComb.Discontinuity.SphericalJung
import TopComb.Discontinuity.Approximation
import TopComb.Discontinuity.SphereMap
import TopComb.Discontinuity.Normalization
import TopComb.Tverberg.DeletedProduct
import TopComb.MetricThickening.Barycenter

/-! Public statements and their transitive axioms. -/

#check TopComb.Discontinuity.AngSphere.chord_eq_two_mul_sin
/--
info: 'TopComb.Discontinuity.AngSphere.chord_eq_two_mul_sin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.chord_eq_two_mul_sin

#check TopComb.Discontinuity.AngSphere.chord_le_angle
/--
info: 'TopComb.Discontinuity.AngSphere.chord_le_angle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.chord_le_angle

#check TopComb.Discontinuity.AngSphere.angle_le_mul_chord
/--
info: 'TopComb.Discontinuity.AngSphere.angle_le_mul_chord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.angle_le_mul_chord

#check TopComb.Discontinuity.AngSphere.uniformity_eq
/--
info: 'TopComb.Discontinuity.AngSphere.uniformity_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.uniformity_eq

#check TopComb.Discontinuity.AngSphere.homeomorph
/--
info: 'TopComb.Discontinuity.AngSphere.homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.homeomorph

#check TopComb.Discontinuity.AngSphere.continuous_normalize
/--
info: 'TopComb.Discontinuity.AngSphere.continuous_normalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.continuous_normalize

#check TopComb.Discontinuity.AngSphere.isometry_map
/--
info: 'TopComb.Discontinuity.AngSphere.isometry_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.isometry_map

#check TopComb.Discontinuity.AngSphere.mapEquiv
/--
info: 'TopComb.Discontinuity.AngSphere.mapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.mapEquiv

#check TopComb.Discontinuity.AngSphere.geoSphereIsometry
/--
info: 'TopComb.Discontinuity.AngSphere.geoSphereIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.AngSphere.geoSphereIsometry

#check TopComb.Discontinuity.modDisc_comp_isometry
/--
info: 'TopComb.Discontinuity.modDisc_comp_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.modDisc_comp_isometry

#check TopComb.Discontinuity.zero_notMem_convexHull_of_inner_finrank
/--
info: 'TopComb.Discontinuity.zero_notMem_convexHull_of_inner_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.zero_notMem_convexHull_of_inner_finrank

#check TopComb.Discontinuity.zero_notMem_convexHull_of_dist_lt
/--
info: 'TopComb.Discontinuity.zero_notMem_convexHull_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.zero_notMem_convexHull_of_dist_lt

#check TopComb.Discontinuity.zero_notMem_convexHull_of_dist_le
/--
info: 'TopComb.Discontinuity.zero_notMem_convexHull_of_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.zero_notMem_convexHull_of_dist_le

#check TopComb.Discontinuity.exists_continuous_equivariant_mem_convexHull_goodBall
/--
info: 'TopComb.Discontinuity.exists_continuous_equivariant_mem_convexHull_goodBall' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_continuous_equivariant_mem_convexHull_goodBall

#check TopComb.Discontinuity.exists_continuous_equivariant_sphereMap
/--
info: 'TopComb.Discontinuity.exists_continuous_equivariant_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_continuous_equivariant_sphereMap

#check TopComb.Discontinuity.exists_continuous_odd_sphereMap
/--
info: 'TopComb.Discontinuity.exists_continuous_odd_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.exists_continuous_odd_sphereMap

#check TopComb.Discontinuity.norm_sub_normalize_mul_min_le
/--
info: 'TopComb.Discontinuity.norm_sub_normalize_mul_min_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.norm_sub_normalize_mul_min_le

#check TopComb.Discontinuity.two_mul_sin_dist_normalize_mul_le
/--
info: 'TopComb.Discontinuity.two_mul_sin_dist_normalize_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.two_mul_sin_dist_normalize_mul_le

#check TopComb.Discontinuity.modDisc_angSphere_le_pi
/--
info: 'TopComb.Discontinuity.modDisc_angSphere_le_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.modDisc_angSphere_le_pi

#check TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le_of_forall_le
/--
info: 'TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le_of_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le_of_forall_le

#check TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le
/--
info: 'TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discontinuity.two_mul_sin_modDisc_normalize_mul_le

#check TopComb.not_exists_srMap_PiSet_Wne_of_isPrimePow
/--
info: 'TopComb.not_exists_srMap_PiSet_Wne_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_srMap_PiSet_Wne_of_isPrimePow

#check TopComb.not_exists_srMap_X_Wne_of_isPrimePow
/--
info: 'TopComb.not_exists_srMap_X_Wne_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_srMap_X_Wne_of_isPrimePow

#check TopComb.not_exists_continuousMap_X_Wne_of_isPrimePow
/--
info: 'TopComb.not_exists_continuousMap_X_Wne_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_continuousMap_X_Wne_of_isPrimePow

#check TopComb.not_exists_srMap_PiSet_Wne_vanKampenFlores
/--
info: 'TopComb.not_exists_srMap_PiSet_Wne_vanKampenFlores' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_srMap_PiSet_Wne_vanKampenFlores

#check TopComb.not_exists_srMap_X_Wne_vanKampenFlores
/--
info: 'TopComb.not_exists_srMap_X_Wne_vanKampenFlores' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_srMap_X_Wne_vanKampenFlores

#check TopComb.not_exists_continuousMap_X_Wne_vanKampenFlores
/--
info: 'TopComb.not_exists_continuousMap_X_Wne_vanKampenFlores' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_continuousMap_X_Wne_vanKampenFlores

#check TopComb.MetricThickening.linearExtVec_mem_convexHull
/--
info: 'TopComb.MetricThickening.linearExtVec_mem_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.linearExtVec_mem_convexHull

#check TopComb.MetricThickening.continuous_linearExtVec
/--
info: 'TopComb.MetricThickening.continuous_linearExtVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_linearExtVec

#check TopComb.MetricThickening.barycenter_mem_convexHull
/--
info: 'TopComb.MetricThickening.barycenter_mem_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.barycenter_mem_convexHull

#check TopComb.MetricThickening.continuous_barycenter
/--
info: 'TopComb.MetricThickening.continuous_barycenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_barycenter

#check TopComb.MetricThickening.barycenter_ne_zero
/--
info: 'TopComb.MetricThickening.barycenter_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.barycenter_ne_zero

#check TopComb.MetricThickening.normalizedBarycenter
/--
info: 'TopComb.MetricThickening.normalizedBarycenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.normalizedBarycenter

#check TopComb.MetricThickening.normalizedBarycenter_dirac
/--
info: 'TopComb.MetricThickening.normalizedBarycenter_dirac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.normalizedBarycenter_dirac

#check TopComb.MetricThickening.normalizedBarycenter_map
/--
info: 'TopComb.MetricThickening.normalizedBarycenter_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.normalizedBarycenter_map
