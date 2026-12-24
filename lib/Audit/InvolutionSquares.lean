module

import TopComb.CechBorel.InvolutionSquaresPairs
import TopComb.CechBorel.InvolutionSquaresProducts
import TopComb.CechBorel.InvolutionSquaresMaps

/-! # Axiom audit of the library: involutions and Steenrod squares

Checks that the statements of `TopComb/CechBorel/InvolutionSquares*.lean` on involutions, Steenrod
squares and equivariant maps between spheres, used for Theorems VII.8.2 and VII.11.1–11.4 of
Bredon's *Introduction to Compact Transformation Groups*, depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionSquares.lean`. -/

#check TopComb.CechBorel.exists_one_add_X_pow
/--
info: 'TopComb.CechBorel.exists_one_add_X_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_one_add_X_pow

#check TopComb.CechBorel.choose_add_two_pow
/--
info: 'TopComb.CechBorel.choose_add_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.choose_add_two_pow

#check TopComb.CechBorel.first_binomial_sum
/--
info: 'TopComb.CechBorel.first_binomial_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.first_binomial_sum

#check TopComb.CechBorel.degrees_of_binomial_sum
/--
info: 'TopComb.CechBorel.degrees_of_binomial_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.degrees_of_binomial_sum

#check TopComb.CechBorel.single_pull
/--
info: 'TopComb.CechBorel.single_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.single_pull

#check TopComb.CechBorel.sq_classifying
/--
info: 'TopComb.CechBorel.sq_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_classifying

#check TopComb.CechBorel.trivialCoord
/--
info: 'TopComb.CechBorel.trivialCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord

#check TopComb.CechBorel.trivialCoord_act
/--
info: 'TopComb.CechBorel.trivialCoord_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_act

#check TopComb.CechBorel.ext_trivialCoord
/--
info: 'TopComb.CechBorel.ext_trivialCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ext_trivialCoord

#check TopComb.CechBorel.trivialCoord_of_lt
/--
info: 'TopComb.CechBorel.trivialCoord_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_of_lt

#check TopComb.CechBorel.trivialCoord_wAct
/--
info: 'TopComb.CechBorel.trivialCoord_wAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_wAct

#check TopComb.CechBorel.trivialCoord_sq_act
/--
info: 'TopComb.CechBorel.trivialCoord_sq_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_sq_act

#check TopComb.CechBorel.trivialCoord_sq
/--
info: 'TopComb.CechBorel.trivialCoord_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_sq

#check TopComb.CechBorel.trivialCoord_eq_dehomogenize
/--
info: 'TopComb.CechBorel.trivialCoord_eq_dehomogenize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoord_eq_dehomogenize

#check TopComb.CechBorel.restrictFixed
/--
info: 'TopComb.CechBorel.restrictFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrictFixed

#check TopComb.CechBorel.fixedCoord
/--
info: 'TopComb.CechBorel.fixedCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord

#check TopComb.CechBorel.fixedCoord_of_lt
/--
info: 'TopComb.CechBorel.fixedCoord_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_of_lt

#check TopComb.CechBorel.fixedCoord_wAct
/--
info: 'TopComb.CechBorel.fixedCoord_wAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_wAct

#check TopComb.CechBorel.fixedCoord_sq
/--
info: 'TopComb.CechBorel.fixedCoord_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_sq

#check TopComb.CechBorel.fixedCoord_sq_of_two
/--
info: 'TopComb.CechBorel.fixedCoord_sq_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_sq_of_two

#check TopComb.CechBorel.fixedCoord_eq_fixedEval
/--
info: 'TopComb.CechBorel.fixedCoord_eq_fixedEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_eq_fixedEval

#check TopComb.CechBorel.ext_fixedCoord
/--
info: 'TopComb.CechBorel.ext_fixedCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ext_fixedCoord

#check TopComb.CechBorel.exists_fixedCoord_eq
/--
info: 'TopComb.CechBorel.exists_fixedCoord_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixedCoord_eq

#check TopComb.CechBorel.exists_smul_of_rank_one
/--
info: 'TopComb.CechBorel.exists_smul_of_rank_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_of_rank_one

#check TopComb.CechBorel.exists_eq_smul_wAct
/--
info: 'TopComb.CechBorel.exists_eq_smul_wAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_eq_smul_wAct

#check TopComb.CechBorel.exists_square_lift
/--
info: 'TopComb.CechBorel.exists_square_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_square_lift

#check TopComb.CechBorel.not_involution_square_single
/--
info: 'TopComb.CechBorel.not_involution_square_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.not_involution_square_single

#check TopComb.CechBorel.involution_square_pair
/--
info: 'TopComb.CechBorel.involution_square_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_square_pair

#check TopComb.CechBorel.projectiveSum_mul
/--
info: 'TopComb.CechBorel.projectiveSum_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projectiveSum_mul

#check TopComb.CechBorel.det_eq_one_of_span
/--
info: 'TopComb.CechBorel.det_eq_one_of_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.det_eq_one_of_span

#check TopComb.CechBorel.eq_zero_of_det_eq_one
/--
info: 'TopComb.CechBorel.eq_zero_of_det_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_zero_of_det_eq_one

#check TopComb.CechBorel.coeff_of_det_eq_one
/--
info: 'TopComb.CechBorel.coeff_of_det_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeff_of_det_eq_one

#check TopComb.CechBorel.evalOf
/--
info: 'TopComb.CechBorel.evalOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalOf

#check TopComb.CechBorel.exists_evalOf_eq
/--
info: 'TopComb.CechBorel.exists_evalOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_evalOf_eq

#check TopComb.CechBorel.projectiveSumClass
/--
info: 'TopComb.CechBorel.projectiveSumClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projectiveSumClass

#check TopComb.CechBorel.exists_eq_projectiveSumClass
/--
info: 'TopComb.CechBorel.exists_eq_projectiveSumClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_eq_projectiveSumClass

#check TopComb.CechBorel.projectiveSumClass_inj
/--
info: 'TopComb.CechBorel.projectiveSumClass_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projectiveSumClass_inj

#check TopComb.CechBorel.projectiveSumClass_apply
/--
info: 'TopComb.CechBorel.projectiveSumClass_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projectiveSumClass_apply

#check TopComb.CechBorel.projectiveSum_degree_pos
/--
info: 'TopComb.CechBorel.projectiveSum_degree_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projectiveSum_degree_pos

#check TopComb.CechBorel.totallyNonhomologous_of_projectiveSum
/--
info: 'TopComb.CechBorel.totallyNonhomologous_of_projectiveSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_of_projectiveSum

#check TopComb.CechBorel.involution_projectiveSum
/--
info: 'TopComb.CechBorel.involution_projectiveSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_projectiveSum

#check TopComb.Cech.cylinderBase
/--
info: 'TopComb.Cech.cylinderBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderBase

#check TopComb.Cech.faceHomeomorph
/--
info: 'TopComb.Cech.faceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.faceHomeomorph

#check TopComb.Cech.cylinderConnecting
/--
info: 'TopComb.Cech.cylinderConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderConnecting

#check TopComb.Cech.bijective_faceHomeomorph_symm
/--
info: 'TopComb.Cech.bijective_faceHomeomorph_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_faceHomeomorph_symm

#check TopComb.Cech.bijective_mkBase
/--
info: 'TopComb.Cech.bijective_mkBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_mkBase

#check TopComb.Cech.restriction_face_eq
/--
info: 'TopComb.Cech.restriction_face_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restriction_face_eq

#check TopComb.Cech.exact_cylinder₁
/--
info: 'TopComb.Cech.exact_cylinder₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_cylinder₁

#check TopComb.Cech.exact_cylinder₂
/--
info: 'TopComb.Cech.exact_cylinder₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_cylinder₂

#check TopComb.Cech.exact_cylinder₃
/--
info: 'TopComb.Cech.exact_cylinder₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_cylinder₃

#check TopComb.Cech.injective_cylinderBase_zero
/--
info: 'TopComb.Cech.injective_cylinderBase_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_cylinderBase_zero

#check TopComb.Cech.sq_eq_zero_of_subsingleton
/--
info: 'TopComb.Cech.sq_eq_zero_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_eq_zero_of_subsingleton

#check TopComb.Cech.sphereRank
/--
info: 'TopComb.Cech.sphereRank' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sphereRank

#check TopComb.Cech.finrank_sphere
/--
info: 'TopComb.Cech.finrank_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_sphere

#check TopComb.Cech.finrank_cylinder_le
/--
info: 'TopComb.Cech.finrank_cylinder_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_cylinder_le

#check TopComb.CechBorel.cylMap_injective
/--
info: 'TopComb.CechBorel.cylMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylMap_injective

#check TopComb.CechBorel.range_cylMap
/--
info: 'TopComb.CechBorel.range_cylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.range_cylMap

#check TopComb.CechBorel.fixedCylinderHomeomorph
/--
info: 'TopComb.CechBorel.fixedCylinderHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCylinderHomeomorph

#check TopComb.CechBorel.fixedCylinderHomeomorph_preimage
/--
info: 'TopComb.CechBorel.fixedCylinderHomeomorph_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCylinderHomeomorph_preimage

#check TopComb.CechBorel.sq_cylinder_source_eq_zero
/--
info: 'TopComb.CechBorel.sq_cylinder_source_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_cylinder_source_eq_zero

#check TopComb.CechBorel.involution_cylinder_pair
/--
info: 'TopComb.CechBorel.involution_cylinder_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_cylinder_pair

#check TopComb.Cech.mapConeSetoid
/--
info: 'TopComb.Cech.mapConeSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapConeSetoid

#check TopComb.Cech.MapCone
/--
info: 'TopComb.Cech.MapCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.MapCone

#check TopComb.Cech.toMapCone
/--
info: 'TopComb.Cech.toMapCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone

#check TopComb.Cech.toMapCone_eq_iff
/--
info: 'TopComb.Cech.toMapCone_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone_eq_iff

#check TopComb.Cech.surjective_toMapCone
/--
info: 'TopComb.Cech.surjective_toMapCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toMapCone

#check TopComb.Cech.isQuotientMap_toMapCone
/--
info: 'TopComb.Cech.isQuotientMap_toMapCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isQuotientMap_toMapCone

#check TopComb.Cech.mapConeVertex
/--
info: 'TopComb.Cech.mapConeVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapConeVertex

#check TopComb.Cech.toMapCone_preimage_vertex
/--
info: 'TopComb.Cech.toMapCone_preimage_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone_preimage_vertex

#check TopComb.Cech.mem_range_incl_iff_height
/--
info: 'TopComb.Cech.mem_range_incl_iff_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_range_incl_iff_height

#check TopComb.Cech.mapConeHeight
/--
info: 'TopComb.Cech.mapConeHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapConeHeight

#check TopComb.Cech.isOpen_image_toMapCone
/--
info: 'TopComb.Cech.isOpen_image_toMapCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_image_toMapCone

#check TopComb.Cech.sq_ne_zero_iff_of_bijective
/--
info: 'TopComb.Cech.sq_ne_zero_iff_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_ne_zero_iff_of_bijective

#check TopComb.Cech.sq_mapCone_ne_zero_iff
/--
info: 'TopComb.Cech.sq_mapCone_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_mapCone_ne_zero_iff

#check TopComb.CechBorel.halfCochain
/--
info: 'TopComb.CechBorel.halfCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.halfCochain

#check TopComb.CechBorel.sqClass_one_eq_zero_of_four
/--
info: 'TopComb.CechBorel.sqClass_one_eq_zero_of_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sqClass_one_eq_zero_of_four

#check TopComb.CechBorel.exists_reduction_cocycle
/--
info: 'TopComb.CechBorel.exists_reduction_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_reduction_cocycle

#check TopComb.Cech.fourReduceHom
/--
info: 'TopComb.Cech.fourReduceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourReduceHom

#check TopComb.Cech.fourReduceHom_cocycleClass
/--
info: 'TopComb.Cech.fourReduceHom_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourReduceHom_cocycleClass

#check TopComb.Cech.sq_one_fourReduceHom
/--
info: 'TopComb.Cech.sq_one_fourReduceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_one_fourReduceHom

#check TopComb.Cech.intToFour
/--
info: 'TopComb.Cech.intToFour' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intToFour

#check TopComb.Cech.intFourShortComplex
/--
info: 'TopComb.Cech.intFourShortComplex' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intFourShortComplex

#check TopComb.Cech.intFourShortComplex_shortExact
/--
info: 'TopComb.Cech.intFourShortComplex_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intFourShortComplex_shortExact

#check TopComb.Cech.fourReduceHom_cohomologyMap
/--
info: 'TopComb.Cech.fourReduceHom_cohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourReduceHom_cohomologyMap

#check TopComb.Cech.surjective_fourReduceHom
/--
info: 'TopComb.Cech.surjective_fourReduceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_fourReduceHom

#check TopComb.Cech.surjective_intToFour
/--
info: 'TopComb.Cech.surjective_intToFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_intToFour

#check TopComb.Cech.fourReduceHom_cylinderBase
/--
info: 'TopComb.Cech.fourReduceHom_cylinderBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourReduceHom_cylinderBase

#check TopComb.Cech.four_smul_eq_zero
/--
info: 'TopComb.Cech.four_smul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.four_smul_eq_zero

#check TopComb.Cech.nonempty_sphere_top_equiv
/--
info: 'TopComb.Cech.nonempty_sphere_top_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_sphere_top_equiv

#check TopComb.Cech.subsingleton_sphere
/--
info: 'TopComb.Cech.subsingleton_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_sphere

#check TopComb.Cech.exists_degree
/--
info: 'TopComb.Cech.exists_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_degree

#check TopComb.Cech.exists_degree_of_sq_one_ne_zero
/--
info: 'TopComb.Cech.exists_degree_of_sq_one_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_degree_of_sq_one_ne_zero

#check TopComb.CechBorel.UnitSphere
/--
info: 'TopComb.CechBorel.UnitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.UnitSphere

#check TopComb.CechBorel.flipVector
/--
info: 'TopComb.CechBorel.flipVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.flipVector

#check TopComb.CechBorel.flipVector_apply
/--
info: 'TopComb.CechBorel.flipVector_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.flipVector_apply

#check TopComb.CechBorel.norm_flipVector
/--
info: 'TopComb.CechBorel.norm_flipVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_flipVector

#check TopComb.CechBorel.flipSphere
/--
info: 'TopComb.CechBorel.flipSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.flipSphere

#check TopComb.CechBorel.flipSphere_involutive
/--
info: 'TopComb.CechBorel.flipSphere_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.flipSphere_involutive

#check TopComb.CechBorel.continuous_flipSphere
/--
info: 'TopComb.CechBorel.continuous_flipSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.continuous_flipSphere

#check TopComb.CechBorel.padVector
/--
info: 'TopComb.CechBorel.padVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.padVector

#check TopComb.CechBorel.padVector_apply_of_lt
/--
info: 'TopComb.CechBorel.padVector_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.padVector_apply_of_lt

#check TopComb.CechBorel.padVector_apply
/--
info: 'TopComb.CechBorel.padVector_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.padVector_apply

#check TopComb.CechBorel.norm_padVector
/--
info: 'TopComb.CechBorel.norm_padVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_padVector

#check TopComb.CechBorel.fixedInclusion
/--
info: 'TopComb.CechBorel.fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedInclusion

#check TopComb.CechBorel.fixedInclusion_injective
/--
info: 'TopComb.CechBorel.fixedInclusion_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedInclusion_injective

#check TopComb.CechBorel.mem_range_fixedInclusion
/--
info: 'TopComb.CechBorel.mem_range_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_range_fixedInclusion

#check TopComb.CechBorel.exists_fixed_restriction
/--
info: 'TopComb.CechBorel.exists_fixed_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixed_restriction

#check TopComb.CechBorel.involution_sphereMap
/--
info: 'TopComb.CechBorel.involution_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap

#check TopComb.CechBorel.involution_sphereMap_half
/--
info: 'TopComb.CechBorel.involution_sphereMap_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap_half

#check TopComb.CechBorel.involution_sphereMap_two
/--
info: 'TopComb.CechBorel.involution_sphereMap_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap_two

#check TopComb.CechBorel.involution_sphereMap_four
/--
info: 'TopComb.CechBorel.involution_sphereMap_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap_four

#check TopComb.CechBorel.involution_sphereMap_eight
/--
info: 'TopComb.CechBorel.involution_sphereMap_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap_eight
