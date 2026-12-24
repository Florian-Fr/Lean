module

import TopComb.TransformationGroups.ExercisesIVCircle
import TopComb.TransformationGroups.ExercisesIVTorusExtensions
import TopComb.TransformationGroups.ExercisesIVComponents

/-! # Axiom audit of the library: Chapter IV exercises

Prints the library statements behind Exercises IV.3 and IV.6 of Bredon's *Introduction to Compact
Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/ExercisesChapterIV.lean`. -/

#check TopComb.eq_of_continuous_of_forall_int
/--
info: 'TopComb.eq_of_continuous_of_forall_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_continuous_of_forall_int

#check TopComb.exists_int_eq_add_of_coe_eq
/--
info: 'TopComb.exists_int_eq_add_of_coe_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_int_eq_add_of_coe_eq

#check TopComb.exists_addCircleLift
/--
info: 'TopComb.exists_addCircleLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_addCircleLift

#check TopComb.exists_circleLift_add_one
/--
info: 'TopComb.exists_circleLift_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleLift_add_one

#check TopComb.exists_circleLift_eq_add
/--
info: 'TopComb.exists_circleLift_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleLift_eq_add

#check TopComb.circleLift_add_int
/--
info: 'TopComb.circleLift_add_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleLift_add_int

#check TopComb.exists_circleLift_comp
/--
info: 'TopComb.exists_circleLift_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleLift_comp

#check TopComb.circleLift_deg_mul
/--
info: 'TopComb.circleLift_deg_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleLift_deg_mul

#check TopComb.circleLift_deg_one
/--
info: 'TopComb.circleLift_deg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleLift_deg_one

#check TopComb.circleLift_deg_mul_self
/--
info: 'TopComb.circleLift_deg_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleLift_deg_mul_self

#check TopComb.circleLift_injective
/--
info: 'TopComb.circleLift_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleLift_injective

#check TopComb.strictMono_deg_mul_circleLift
/--
info: 'TopComb.strictMono_deg_mul_circleLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictMono_deg_mul_circleLift

#check TopComb.circleAverage
/--
info: 'TopComb.circleAverage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleAverage

#check TopComb.continuous_circleAverage
/--
info: 'TopComb.continuous_circleAverage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleAverage

#check TopComb.strictMono_circleAverage
/--
info: 'TopComb.strictMono_circleAverage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictMono_circleAverage

#check TopComb.circleAverage_add_int
/--
info: 'TopComb.circleAverage_add_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleAverage_add_int

#check TopComb.exists_circleAverage_comp
/--
info: 'TopComb.exists_circleAverage_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleAverage_comp

#check TopComb.coe_add_int_eq
/--
info: 'TopComb.coe_add_int_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_add_int_eq

#check TopComb.exists_homeomorph_circle_conj_affine
/--
info: 'TopComb.exists_homeomorph_circle_conj_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_circle_conj_affine

#check TopComb.circleSphereMap
/--
info: 'TopComb.circleSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSphereMap

#check TopComb.toCircle_coe_re
/--
info: 'TopComb.toCircle_coe_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toCircle_coe_re

#check TopComb.toCircle_coe_im
/--
info: 'TopComb.toCircle_coe_im' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toCircle_coe_im

#check TopComb.ofLp_circleSphereMap
/--
info: 'TopComb.ofLp_circleSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofLp_circleSphereMap

#check TopComb.continuous_circleSphereMap
/--
info: 'TopComb.continuous_circleSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleSphereMap

#check TopComb.bijective_circleSphereMap
/--
info: 'TopComb.bijective_circleSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_circleSphereMap

#check TopComb.circleSphereHomeomorph
/--
info: 'TopComb.circleSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSphereHomeomorph

#check TopComb.circleSphereHomeomorph_apply
/--
info: 'TopComb.circleSphereHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSphereHomeomorph_apply

#check TopComb.rotRefl
/--
info: 'TopComb.rotRefl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotRefl

#check TopComb.rotRefl_mem_orthogonalGroup
/--
info: 'TopComb.rotRefl_mem_orthogonalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotRefl_mem_orthogonalGroup

#check TopComb.rotRefl_mulVec_circle
/--
info: 'TopComb.rotRefl_mulVec_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotRefl_mulVec_circle

#check TopComb.matrix_eq_of_mulVec_circle
/--
info: 'TopComb.matrix_eq_of_mulVec_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrix_eq_of_mulVec_circle

#check TopComb.exists_circle_conj_affine
/--
info: 'TopComb.exists_circle_conj_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_conj_affine

#check TopComb.circle_affine_mul
/--
info: 'TopComb.circle_affine_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_affine_mul

#check TopComb.ofLp_circleSphereMap_affine
/--
info: 'TopComb.ofLp_circleSphereMap_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofLp_circleSphereMap_affine

#check TopComb.exists_orthogonal_circle
/--
info: 'TopComb.exists_orthogonal_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_circle

#check TopComb.isCyclic_of_circle_translations
/--
info: 'TopComb.isCyclic_of_circle_translations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclic_of_circle_translations

#check TopComb.isCyclic_or_dihedral_of_affine
/--
info: 'TopComb.isCyclic_or_dihedral_of_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclic_or_dihedral_of_affine

#check TopComb.isCyclic_or_dihedral_of_circle
/--
info: 'TopComb.isCyclic_or_dihedral_of_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclic_or_dihedral_of_circle

#check TopComb.commute_of_mem_of_isMulCommutative
/--
info: 'TopComb.commute_of_mem_of_isMulCommutative' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_of_mem_of_isMulCommutative

#check TopComb.exists_finite_sup_eq_top_of_divisible
/--
info: 'TopComb.exists_finite_sup_eq_top_of_divisible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_sup_eq_top_of_divisible

#check TopComb.torusTorsion
/--
info: 'TopComb.torusTorsion' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTorsion

#check TopComb.mem_torusTorsion
/--
info: 'TopComb.mem_torusTorsion' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_torusTorsion

#check TopComb.torusTorsion_le
/--
info: 'TopComb.torusTorsion_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTorsion_le

#check TopComb.torusTorsion_mono
/--
info: 'TopComb.torusTorsion_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTorsion_mono

#check TopComb.le_normalizer_torusTorsion
/--
info: 'TopComb.le_normalizer_torusTorsion' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_normalizer_torusTorsion

#check TopComb.isPGroup_torusTorsion
/--
info: 'TopComb.isPGroup_torusTorsion' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPGroup_torusTorsion

#check TopComb.exists_mulEquiv_pi_circle_of_isTorus
/--
info: 'TopComb.exists_mulEquiv_pi_circle_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulEquiv_pi_circle_of_isTorus

#check TopComb.finite_torusTorsion
/--
info: 'TopComb.finite_torusTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torusTorsion

#check TopComb.exists_pow_eq_of_isTorus
/--
info: 'TopComb.exists_pow_eq_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_eq_of_isTorus

#check TopComb.le_of_forall_torusTorsion_le
/--
info: 'TopComb.le_of_forall_torusTorsion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_forall_torusTorsion_le

#check TopComb.IsTorusByPGroup.exists_finite_isPGroup
/--
info: 'TopComb.IsTorusByPGroup.exists_finite_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.exists_finite_isPGroup

#check TopComb.IsTorusByPGroup.inter_connectedComponentIn_fixedPoints_nonempty
/--
info: 'TopComb.IsTorusByPGroup.inter_connectedComponentIn_fixedPoints_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.inter_connectedComponentIn_fixedPoints_nonempty

#check TopComb.exists_isTorusByPGroup_of_mem_principalFixedComponents
/--
info: 'TopComb.exists_isTorusByPGroup_of_mem_principalFixedComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusByPGroup_of_mem_principalFixedComponents

#check TopComb.le_stabilizer_inv_smul_of_map_conj_le
/--
info: 'TopComb.le_stabilizer_inv_smul_of_map_conj_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_stabilizer_inv_smul_of_map_conj_le

#check TopComb.exists_isTorusByPGroup_le_stabilizer_of_preconnected
/--
info: 'TopComb.exists_isTorusByPGroup_le_stabilizer_of_preconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusByPGroup_le_stabilizer_of_preconnected

#check TopComb.setOf_isSingularOrbit_or_isExceptionalOrbit_eq
/--
info: 'TopComb.setOf_isSingularOrbit_or_isExceptionalOrbit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_isSingularOrbit_or_isExceptionalOrbit_eq

#check TopComb.exists_isOpen_inter_nonprincipal_subset_connectedComponentIn
/--
info: 'TopComb.exists_isOpen_inter_nonprincipal_subset_connectedComponentIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_inter_nonprincipal_subset_connectedComponentIn

#check TopComb.exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty
/--
info: 'TopComb.exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty

#check TopComb.finite_image_connectedComponentIn_nonprincipal
/--
info: 'TopComb.finite_image_connectedComponentIn_nonprincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_connectedComponentIn_nonprincipal
