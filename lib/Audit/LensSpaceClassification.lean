module

import TopComb.LensSpace.JoinDegree
import TopComb.LensSpace.PowerMap
import TopComb.LensSpace.Sphere
import TopComb.LensSpace.FreeCell
import TopComb.LensSpace.Cells
import TopComb.LensSpace.MapDegree
import TopComb.LensSpace.Hopf
import TopComb.LensSpace.Circle
import TopComb.LensSpace.Equivalence
import TopComb.LensSpace.Lifting
import TopComb.LensSpace.HomotopyClassification

/-! Axiom audit for spheres of free representations of cyclic groups and the homotopy classification
of lens spaces: every `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.sphereRestrict
/--
info: 'TopComb.sphereRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereRestrict

#check @TopComb.coe_sphereRestrict
/--
info: 'TopComb.coe_sphereRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereRestrict

#check @TopComb.nonempty_sphere_orientation
/--
info: 'TopComb.nonempty_sphere_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sphere_orientation

#check @TopComb.sphereDegree_eq_degree
/--
info: 'TopComb.sphereDegree_eq_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_eq_degree

#check @TopComb.euclideanIsometry
/--
info: 'TopComb.euclideanIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanIsometry

#check @TopComb.isometrySphere
/--
info: 'TopComb.isometrySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometrySphere

#check @TopComb.sphereDegree_of_isometry
/--
info: 'TopComb.sphereDegree_of_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_of_isometry

#check @TopComb.sphereDegree_sphereRestrict_prod
/--
info: 'TopComb.sphereDegree_sphereRestrict_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_sphereRestrict_prod

#check @TopComb.radialPow
/--
info: 'TopComb.radialPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPow

#check @TopComb.radialPow_zero
/--
info: 'TopComb.radialPow_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPow_zero

#check @TopComb.norm_radialPow
/--
info: 'TopComb.norm_radialPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialPow

#check @TopComb.continuous_radialPow
/--
info: 'TopComb.continuous_radialPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialPow

#check @TopComb.radialPow_smul
/--
info: 'TopComb.radialPow_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPow_smul

#check @TopComb.radialPow_mul
/--
info: 'TopComb.radialPow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPow_mul

#check @TopComb.radialPow_of_norm_eq_one
/--
info: 'TopComb.radialPow_of_norm_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPow_of_norm_eq_one

#check @TopComb.coordPow
/--
info: 'TopComb.coordPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordPow

#check @TopComb.coordPow_apply
/--
info: 'TopComb.coordPow_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordPow_apply

#check @TopComb.norm_coordPow
/--
info: 'TopComb.norm_coordPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_coordPow

#check @TopComb.coordPow_smul
/--
info: 'TopComb.coordPow_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordPow_smul

#check @TopComb.spherePow
/--
info: 'TopComb.spherePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePow

#check @TopComb.spherePow_apply
/--
info: 'TopComb.spherePow_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePow_apply

#check @TopComb.sphereDegree_radialPow
/--
info: 'TopComb.sphereDegree_radialPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_radialPow

#check @TopComb.consIsometry
/--
info: 'TopComb.consIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consIsometry

#check @TopComb.oneIsometry
/--
info: 'TopComb.oneIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneIsometry

#check @TopComb.finrank_real_euclideanSpace_complex
/--
info: 'TopComb.finrank_real_euclideanSpace_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_real_euclideanSpace_complex

#check @TopComb.sphereDegree_spherePow
/--
info: 'TopComb.sphereDegree_spherePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_spherePow

#check @TopComb.LensSphere
/--
info: 'TopComb.LensSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere

#check @TopComb.LensSphere.instCompactSpace
/--
info: 'TopComb.LensSphere.instCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instCompactSpace

#check @TopComb.LensSphere.instContinuousConstSMulMultiplicativeZMod
/--
info: 'TopComb.LensSphere.instContinuousConstSMulMultiplicativeZMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instContinuousConstSMulMultiplicativeZMod

#check @TopComb.LensSphere.instContinuousSMulMultiplicativeZMod
/--
info: 'TopComb.LensSphere.instContinuousSMulMultiplicativeZMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instContinuousSMulMultiplicativeZMod

#check @TopComb.LensSphere.instMulActionMultiplicativeZMod
/--
info: 'TopComb.LensSphere.instMulActionMultiplicativeZMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instMulActionMultiplicativeZMod

#check @TopComb.LensSphere.instT2Space
/--
info: 'TopComb.LensSphere.instT2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instT2Space

#check @TopComb.LensSphere.instTopologicalSpace
/--
info: 'TopComb.LensSphere.instTopologicalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.instTopologicalSpace

#check @TopComb.LensSphere.toSphere
/--
info: 'TopComb.LensSphere.toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.toSphere

#check @TopComb.LensSphere.coord
/--
info: 'TopComb.LensSphere.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord

#check @TopComb.LensSphere.continuous_coord
/--
info: 'TopComb.LensSphere.continuous_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.continuous_coord

#check @TopComb.LensSphere.norm_coord
/--
info: 'TopComb.LensSphere.norm_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.norm_coord

#check @TopComb.LensSphere.ext_coord
/--
info: 'TopComb.LensSphere.ext_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.ext_coord

#check @TopComb.LensSphere.sum_norm_coord_sq
/--
info: 'TopComb.LensSphere.sum_norm_coord_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.sum_norm_coord_sq

#check @TopComb.LensSphere.exists_coord_ne_zero
/--
info: 'TopComb.LensSphere.exists_coord_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_coord_ne_zero

#check @TopComb.LensSphere.ofCoord
/--
info: 'TopComb.LensSphere.ofCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.ofCoord

#check @TopComb.LensSphere.coord_ofCoord
/--
info: 'TopComb.LensSphere.coord_ofCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_ofCoord

#check @TopComb.LensSphere.toSphere_smul
/--
info: 'TopComb.LensSphere.toSphere_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.toSphere_smul

#check @TopComb.LensSphere.coord_smul
/--
info: 'TopComb.LensSphere.coord_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_smul

#check @TopComb.LensSphere.eq_one_of_smul_eq
/--
info: 'TopComb.LensSphere.eq_one_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.eq_one_of_smul_eq

#check @TopComb.LensSphere.stabilizer_eq_bot
/--
info: 'TopComb.LensSphere.stabilizer_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.stabilizer_eq_bot

#check @TopComb.LensSphere.degree
/--
info: 'TopComb.LensSphere.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree

#check @TopComb.LensSphere.degree_id
/--
info: 'TopComb.LensSphere.degree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_id

#check @TopComb.LensSphere.degree_comp
/--
info: 'TopComb.LensSphere.degree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_comp

#check @TopComb.LensSphere.degree_eq_of_homotopic
/--
info: 'TopComb.LensSphere.degree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_eq_of_homotopic

#check @TopComb.LensSphere.powGMap
/--
info: 'TopComb.LensSphere.powGMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.powGMap

#check @TopComb.LensSphere.coord_powGMap
/--
info: 'TopComb.LensSphere.coord_powGMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_powGMap

#check @TopComb.LensSphere.degree_powGMap
/--
info: 'TopComb.LensSphere.degree_powGMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_powGMap

#check @TopComb.LensSphere.rotation_homotopic_id
/--
info: 'TopComb.LensSphere.rotation_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.rotation_homotopic_id

#check @TopComb.LensSphere.smul_homotopic_id
/--
info: 'TopComb.LensSphere.smul_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.smul_homotopic_id

#check @TopComb.isGCellAttachment_of_freeCell
/--
info: 'TopComb.isGCellAttachment_of_freeCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCellAttachment_of_freeCell

#check @TopComb.exists_radial_bijection
/--
info: 'TopComb.exists_radial_bijection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radial_bijection

#check @TopComb.rootAngle
/--
info: 'TopComb.rootAngle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootAngle

#check @TopComb.continuous_rootAngle
/--
info: 'TopComb.continuous_rootAngle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rootAngle

#check @TopComb.rootAngle_zero
/--
info: 'TopComb.rootAngle_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootAngle_zero

#check @TopComb.rootAngle_add
/--
info: 'TopComb.rootAngle_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootAngle_add

#check @TopComb.rootAngle_intCast
/--
info: 'TopComb.rootAngle_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootAngle_intCast

#check @TopComb.exists_eq_toCircle_mul_rootAngle
/--
info: 'TopComb.exists_eq_toCircle_mul_rootAngle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_toCircle_mul_rootAngle

#check @TopComb.eq_zero_of_toCircle_mul_rootAngle
/--
info: 'TopComb.eq_zero_of_toCircle_mul_rootAngle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_toCircle_mul_rootAngle

#check @TopComb.LensSphere.cellVector
/--
info: 'TopComb.LensSphere.cellVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellVector

#check @TopComb.LensSphere.cellVector_apply_of_lt
/--
info: 'TopComb.LensSphere.cellVector_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellVector_apply_of_lt

#check @TopComb.LensSphere.cellVector_apply_self
/--
info: 'TopComb.LensSphere.cellVector_apply_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellVector_apply_self

#check @TopComb.LensSphere.cellVector_apply_of_gt
/--
info: 'TopComb.LensSphere.cellVector_apply_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellVector_apply_of_gt

#check @TopComb.LensSphere.norm_cellVector_sq
/--
info: 'TopComb.LensSphere.norm_cellVector_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.norm_cellVector_sq

#check @TopComb.LensSphere.continuous_cellVector
/--
info: 'TopComb.LensSphere.continuous_cellVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.continuous_cellVector

#check @TopComb.LensSphere.cellPoint
/--
info: 'TopComb.LensSphere.cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellPoint

#check @TopComb.LensSphere.coord_cellPoint_of_lt
/--
info: 'TopComb.LensSphere.coord_cellPoint_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_cellPoint_of_lt

#check @TopComb.LensSphere.coord_cellPoint_self
/--
info: 'TopComb.LensSphere.coord_cellPoint_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_cellPoint_self

#check @TopComb.LensSphere.coord_cellPoint_of_gt
/--
info: 'TopComb.LensSphere.coord_cellPoint_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_cellPoint_of_gt

#check @TopComb.LensSphere.continuous_cellPoint
/--
info: 'TopComb.LensSphere.continuous_cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.continuous_cellPoint

#check @TopComb.LensSphere.coord_cellPoint_self_ne_zero
/--
info: 'TopComb.LensSphere.coord_cellPoint_self_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_cellPoint_self_ne_zero

#check @TopComb.LensSphere.oddSkeleton
/--
info: 'TopComb.LensSphere.oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddSkeleton

#check @TopComb.LensSphere.evenSkeleton
/--
info: 'TopComb.LensSphere.evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenSkeleton

#check @TopComb.LensSphere.smul_mem_oddSkeleton
/--
info: 'TopComb.LensSphere.smul_mem_oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.smul_mem_oddSkeleton

#check @TopComb.LensSphere.smul_mem_evenSkeleton
/--
info: 'TopComb.LensSphere.smul_mem_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.smul_mem_evenSkeleton

#check @TopComb.LensSphere.oddSkeleton_subset_evenSkeleton
/--
info: 'TopComb.LensSphere.oddSkeleton_subset_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddSkeleton_subset_evenSkeleton

#check @TopComb.LensSphere.evenSkeleton_subset_oddSkeleton
/--
info: 'TopComb.LensSphere.evenSkeleton_subset_oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenSkeleton_subset_oddSkeleton

#check @TopComb.LensSphere.oddSkeleton_zero
/--
info: 'TopComb.LensSphere.oddSkeleton_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddSkeleton_zero

#check @TopComb.LensSphere.oddSkeleton_eq_univ
/--
info: 'TopComb.LensSphere.oddSkeleton_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddSkeleton_eq_univ

#check @TopComb.LensSphere.cellPoint_injective
/--
info: 'TopComb.LensSphere.cellPoint_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.cellPoint_injective

#check @TopComb.LensSphere.exists_smul_cellPoint
/--
info: 'TopComb.LensSphere.exists_smul_cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_smul_cellPoint

#check @TopComb.LensSphere.evenCell
/--
info: 'TopComb.LensSphere.evenCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenCell

#check @TopComb.LensSphere.evenCell_apply
/--
info: 'TopComb.LensSphere.evenCell_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenCell_apply

#check @TopComb.LensSphere.evenCell_mem
/--
info: 'TopComb.LensSphere.evenCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenCell_mem

#check @TopComb.LensSphere.evenCell_mem_iff
/--
info: 'TopComb.LensSphere.evenCell_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.evenCell_mem_iff

#check @TopComb.LensSphere.exists_smul_evenCell
/--
info: 'TopComb.LensSphere.exists_smul_evenCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_smul_evenCell

#check @TopComb.LensSphere.isGCellAttachment_even
/--
info: 'TopComb.LensSphere.isGCellAttachment_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isGCellAttachment_even

#check @TopComb.LensSphere.norm_half_add_lt
/--
info: 'TopComb.LensSphere.norm_half_add_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.norm_half_add_lt

#check @TopComb.LensSphere.fst_mem_closedBall
/--
info: 'TopComb.LensSphere.fst_mem_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.fst_mem_closedBall

#check @TopComb.LensSphere.oddCell
/--
info: 'TopComb.LensSphere.oddCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell

#check @TopComb.LensSphere.oddCell_apply
/--
info: 'TopComb.LensSphere.oddCell_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell_apply

#check @TopComb.LensSphere.coord_oddCell_self
/--
info: 'TopComb.LensSphere.coord_oddCell_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_oddCell_self

#check @TopComb.LensSphere.oddCell_mem
/--
info: 'TopComb.LensSphere.oddCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell_mem

#check @TopComb.LensSphere.oddCell_mem_evenSkeleton
/--
info: 'TopComb.LensSphere.oddCell_mem_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell_mem_evenSkeleton

#check @TopComb.LensSphere.oddCell_notMem_evenSkeleton
/--
info: 'TopComb.LensSphere.oddCell_notMem_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell_notMem_evenSkeleton

#check @TopComb.LensSphere.oddCell_injective
/--
info: 'TopComb.LensSphere.oddCell_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.oddCell_injective

#check @TopComb.LensSphere.exists_smul_oddCell
/--
info: 'TopComb.LensSphere.exists_smul_oddCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_smul_oddCell

#check @TopComb.LensSphere.isGCellAttachment_odd
/--
info: 'TopComb.LensSphere.isGCellAttachment_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isGCellAttachment_odd

#check @TopComb.LensSphere.skeletonLT
/--
info: 'TopComb.LensSphere.skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.skeletonLT

#check @TopComb.LensSphere.skeletonLT_two_mul
/--
info: 'TopComb.LensSphere.skeletonLT_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.skeletonLT_two_mul

#check @TopComb.LensSphere.skeletonLT_two_mul_add_one
/--
info: 'TopComb.LensSphere.skeletonLT_two_mul_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.skeletonLT_two_mul_add_one

#check @TopComb.LensSphere.skeletonLT_eq_univ
/--
info: 'TopComb.LensSphere.skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.skeletonLT_eq_univ

#check @TopComb.LensSphere.gcwComplex
/--
info: 'TopComb.LensSphere.gcwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.gcwComplex

#check @TopComb.LensSphere.gcwComplex_skeletonLT_eq_univ
/--
info: 'TopComb.LensSphere.gcwComplex_skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.gcwComplex_skeletonLT_eq_univ

#check @TopComb.nonempty_sphere_homotopyGroup_mulEquiv
/--
info: 'TopComb.nonempty_sphere_homotopyGroup_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sphere_homotopyGroup_mulEquiv

#check @TopComb.nonempty_sphere_cohomologyOrientation
/--
info: 'TopComb.nonempty_sphere_cohomologyOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sphere_cohomologyOrientation

#check @TopComb.integralPullback_eq_sphereDegree_smul
/--
info: 'TopComb.integralPullback_eq_sphereDegree_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_eq_sphereDegree_smul

#check @TopComb.mapDegree_eq_sphereDegree
/--
info: 'TopComb.mapDegree_eq_sphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_eq_sphereDegree

#check @TopComb.LensSphere.fixedHomeomorph
/--
info: 'TopComb.LensSphere.fixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.fixedHomeomorph

#check @TopComb.LensSphere.mem_isotropyTypes_iff
/--
info: 'TopComb.LensSphere.mem_isotropyTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.mem_isotropyTypes_iff

#check @TopComb.LensSphere.fixedAbove_bot
/--
info: 'TopComb.LensSphere.fixedAbove_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.fixedAbove_bot

#check @TopComb.LensSphere.finrank_eq
/--
info: 'TopComb.LensSphere.finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.finrank_eq

#check @TopComb.LensSphere.mem_hopfSupport_iff
/--
info: 'TopComb.LensSphere.mem_hopfSupport_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.mem_hopfSupport_iff

#check @TopComb.LensSphere.hopfAssumptions
/--
info: 'TopComb.LensSphere.hopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.hopfAssumptions

#check @TopComb.LensSphere.hopfOrientation
/--
info: 'TopComb.LensSphere.hopfOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.hopfOrientation

#check @TopComb.LensSphere.hopfOrientation_degree
/--
info: 'TopComb.LensSphere.hopfOrientation_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.hopfOrientation_degree

#check @TopComb.LensSphere.card_group
/--
info: 'TopComb.LensSphere.card_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.card_group

#check @TopComb.LensSphere.degree_modEq_of_one_le
/--
info: 'TopComb.LensSphere.degree_modEq_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_modEq_of_one_le

#check @TopComb.LensSphere.exists_degree_eq_of_one_le
/--
info: 'TopComb.LensSphere.exists_degree_eq_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_degree_eq_of_one_le

#check @TopComb.LensSphere.isGHomotopic_of_one_le
/--
info: 'TopComb.LensSphere.isGHomotopic_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isGHomotopic_of_one_le

#check @TopComb.exists_circle_eq_zpow_mul_exp
/--
info: 'TopComb.exists_circle_eq_zpow_mul_exp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_eq_zpow_mul_exp

#check @TopComb.circle_twisted_equivariant
/--
info: 'TopComb.circle_twisted_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_twisted_equivariant

#check @TopComb.LensSphere.circleHomeomorph
/--
info: 'TopComb.LensSphere.circleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.circleHomeomorph

#check @TopComb.LensSphere.coe_circleHomeomorph
/--
info: 'TopComb.LensSphere.coe_circleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coe_circleHomeomorph

#check @TopComb.LensSphere.twist
/--
info: 'TopComb.LensSphere.twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.twist

#check @TopComb.LensSphere.circleHomeomorph_twist
/--
info: 'TopComb.LensSphere.circleHomeomorph_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.circleHomeomorph_twist

#check @TopComb.LensSphere.twistHomotopy
/--
info: 'TopComb.LensSphere.twistHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.twistHomotopy

#check @TopComb.LensSphere.twistHomotopy_zero
/--
info: 'TopComb.LensSphere.twistHomotopy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.twistHomotopy_zero

#check @TopComb.LensSphere.twistHomotopy_one
/--
info: 'TopComb.LensSphere.twistHomotopy_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.twistHomotopy_one

#check @TopComb.LensSphere.degree_twist
/--
info: 'TopComb.LensSphere.degree_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_twist

#check @TopComb.LensSphere.circleHomeomorph_smul
/--
info: 'TopComb.LensSphere.circleHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.circleHomeomorph_smul

#check @TopComb.LensSphere.exists_circle_form
/--
info: 'TopComb.LensSphere.exists_circle_form' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_circle_form

#check @TopComb.LensSphere.circle_weight_eq
/--
info: 'TopComb.LensSphere.circle_weight_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.circle_weight_eq

#check @TopComb.LensSphere.isGHomotopic_of_circle
/--
info: 'TopComb.LensSphere.isGHomotopic_of_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isGHomotopic_of_circle

#check @TopComb.LensSphere.exists_exponents
/--
info: 'TopComb.LensSphere.exists_exponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_exponents

#check @TopComb.LensSphere.nonempty_gMap
/--
info: 'TopComb.LensSphere.nonempty_gMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.nonempty_gMap

#check @TopComb.LensSphere.prod_exponents
/--
info: 'TopComb.LensSphere.prod_exponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.prod_exponents

#check @TopComb.LensSphere.isUnit_prod
/--
info: 'TopComb.LensSphere.isUnit_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isUnit_prod

#check @TopComb.LensSphere.degree_mul_prod
/--
info: 'TopComb.LensSphere.degree_mul_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_mul_prod

#check @TopComb.LensSphere.degree_modEq
/--
info: 'TopComb.LensSphere.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_modEq

#check @TopComb.LensSphere.exists_degree_eq
/--
info: 'TopComb.LensSphere.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_degree_eq

#check @TopComb.LensSphere.homotopic_of_isGHomotopic
/--
info: 'TopComb.LensSphere.homotopic_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.homotopic_of_isGHomotopic

#check @TopComb.LensSphere.isGHomotopic_iff
/--
info: 'TopComb.LensSphere.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isGHomotopic_iff

#check @TopComb.LensSphere.degree_eq_one_or_neg_one
/--
info: 'TopComb.LensSphere.degree_eq_one_or_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.degree_eq_one_or_neg_one

#check @TopComb.LensSphere.exists_gHomotopyInverse
/--
info: 'TopComb.LensSphere.exists_gHomotopyInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_gHomotopyInverse

#check @TopComb.LensSphere.exists_gHomotopyInverse_iff
/--
info: 'TopComb.LensSphere.exists_gHomotopyInverse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_gHomotopyInverse_iff

#check @TopComb.LensSphere.exists_homotopyInverse_iff
/--
info: 'TopComb.LensSphere.exists_homotopyInverse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_homotopyInverse_iff

#check @TopComb.LensSphere.exists_degree_one_equivalence_iff
/--
info: 'TopComb.LensSphere.exists_degree_one_equivalence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_degree_one_equivalence_iff

#check @TopComb.LensSphere.proj
/--
info: 'TopComb.LensSphere.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.proj

#check @TopComb.LensSphere.proj_surjective
/--
info: 'TopComb.LensSphere.proj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.proj_surjective

#check @TopComb.LensSphere.proj_eq_iff
/--
info: 'TopComb.LensSphere.proj_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.proj_eq_iff

#check @TopComb.LensSphere.proj_smul
/--
info: 'TopComb.LensSphere.proj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.proj_smul

#check @TopComb.LensSphere.isCoveringMap_proj
/--
info: 'TopComb.LensSphere.isCoveringMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isCoveringMap_proj

#check @TopComb.LensSphere.isOpenQuotientMap_proj
/--
info: 'TopComb.LensSphere.isOpenQuotientMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.isOpenQuotientMap_proj

#check @TopComb.LensSphere.factorsThrough_proj
/--
info: 'TopComb.LensSphere.factorsThrough_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.factorsThrough_proj

#check @TopComb.LensSphere.descend
/--
info: 'TopComb.LensSphere.descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.descend

#check @TopComb.LensSphere.descend_proj
/--
info: 'TopComb.LensSphere.descend_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.descend_proj

#check @TopComb.LensSphere.homotopic_descend
/--
info: 'TopComb.LensSphere.homotopic_descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.homotopic_descend

#check @TopComb.LensSphere.pathConnectedSpace
/--
info: 'TopComb.LensSphere.pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.pathConnectedSpace

#check @TopComb.LensSphere.exists_smul_eq_of_proj_eq
/--
info: 'TopComb.LensSphere.exists_smul_eq_of_proj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_smul_eq_of_proj_eq

#check @TopComb.LensSphere.exists_twist
/--
info: 'TopComb.LensSphere.exists_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_twist

#check @TopComb.LensSphere.exists_lift
/--
info: 'TopComb.LensSphere.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_lift

#check @TopComb.LensSphere.lift_homotopy
/--
info: 'TopComb.LensSphere.lift_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.lift_homotopy

#check @TopComb.LensSphere.rescale
/--
info: 'TopComb.LensSphere.rescale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.rescale

#check @TopComb.LensSphere.coord_rescale
/--
info: 'TopComb.LensSphere.coord_rescale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_rescale

#check @TopComb.LensSphere.rescale_smul
/--
info: 'TopComb.LensSphere.rescale_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.rescale_smul

#check @TopComb.LensSphere.rescale_symm_smul
/--
info: 'TopComb.LensSphere.rescale_symm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.rescale_symm_smul

#check @TopComb.LensSphere.prod_rescale
/--
info: 'TopComb.LensSphere.prod_rescale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.prod_rescale

#check @TopComb.LensSphere.nonempty_homotopyEquiv_of_gHomotopyInverse
/--
info: 'TopComb.LensSphere.nonempty_homotopyEquiv_of_gHomotopyInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.nonempty_homotopyEquiv_of_gHomotopyInverse

#check @TopComb.LensSphere.exists_gMap_of_homotopyEquiv
/--
info: 'TopComb.LensSphere.exists_gMap_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.exists_gMap_of_homotopyEquiv

#check @TopComb.lensSpace_homotopyEquiv_iff
/--
info: 'TopComb.lensSpace_homotopyEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensSpace_homotopyEquiv_iff
