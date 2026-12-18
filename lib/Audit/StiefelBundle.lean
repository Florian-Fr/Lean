module

import TopComb.TransformationGroups.HomogeneousRetract
import TopComb.TransformationGroups.StiefelBundle

/-! # Axiom audit of the library: Stiefel spaces and homogeneous retracts

Prints the results of `TopComb.TransformationGroups.HomogeneousRetract` (compact homogeneous spaces
of compact Lie groups are orthogonal neighborhood retracts) and
`TopComb.TransformationGroups.StiefelBundle` (`N(H)/H` in an orthogonal group, the Stiefel spaces
`P` and the spaces `Y = (G/H) ×_K P` of p. 107 of Bredon's *Introduction to Compact Transformation
Groups*), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/StiefelBundle.lean`. -/

#check TopComb.IsOrthogonalNeighborhoodRetract.isEuclideanNeighborhoodRetract
/-- info: 'TopComb.IsOrthogonalNeighborhoodRetract.isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalNeighborhoodRetract.isEuclideanNeighborhoodRetract

#check TopComb.IsOrthogonalNeighborhoodRetract.of_monoidHom
/-- info: 'TopComb.IsOrthogonalNeighborhoodRetract.of_monoidHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalNeighborhoodRetract.of_monoidHom

#check TopComb.isFiniteDimRealLieGroup_prod
/-- info: 'TopComb.isFiniteDimRealLieGroup_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_prod

#check TopComb.isFiniteDimRealLieGroup_orthogonalGroup
/-- info: 'TopComb.isFiniteDimRealLieGroup_orthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_orthogonalGroup

#check TopComb.exists_retraction_orbit_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.exists_retraction_orbit_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retraction_orbit_of_isFiniteDimRealLieGroup

#check TopComb.isOrthogonalNeighborhoodRetract_of_isPretransitive
/-- info: 'TopComb.isOrthogonalNeighborhoodRetract_of_isPretransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrthogonalNeighborhoodRetract_of_isPretransitive

#check TopComb.orthogonalFixedSubspace
/-- info: 'TopComb.orthogonalFixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedSubspace

#check TopComb.mem_orthogonalFixedSubspace
/-- info: 'TopComb.mem_orthogonalFixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthogonalFixedSubspace

#check TopComb.orthogonalOp_mem_orthogonalFixedSubspace
/-- info: 'TopComb.orthogonalOp_mem_orthogonalFixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mem_orthogonalFixedSubspace

#check TopComb.fixedDim
/-- info: 'TopComb.fixedDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedDim

#check TopComb.fixedBasis
/-- info: 'TopComb.fixedBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBasis

#check TopComb.fixedMatrix
/-- info: 'TopComb.fixedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix

#check TopComb.fixedMatrix_apply
/-- info: 'TopComb.fixedMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix_apply

#check TopComb.sum_inner_smul_fixedBasis
/-- info: 'TopComb.sum_inner_smul_fixedBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_inner_smul_fixedBasis

#check TopComb.fixedMatrix_mul
/-- info: 'TopComb.fixedMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix_mul

#check TopComb.fixedMatrix_of_mem
/-- info: 'TopComb.fixedMatrix_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix_of_mem

#check TopComb.fixedMatrix_one
/-- info: 'TopComb.fixedMatrix_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix_one

#check TopComb.transpose_fixedMatrix
/-- info: 'TopComb.transpose_fixedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_fixedMatrix

#check TopComb.fixedMatrix_mem_orthogonalGroup
/-- info: 'TopComb.fixedMatrix_mem_orthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMatrix_mem_orthogonalGroup

#check TopComb.normalizerFixedHom
/-- info: 'TopComb.normalizerFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFixedHom

#check TopComb.normalizerQuotientFixedHom
/-- info: 'TopComb.normalizerQuotientFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientFixedHom

#check TopComb.normalizerQuotientFixedHom_mk
/-- info: 'TopComb.normalizerQuotientFixedHom_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientFixedHom_mk

#check TopComb.injective_normalizerQuotientFixedHom
/-- info: 'TopComb.injective_normalizerQuotientFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_normalizerQuotientFixedHom

#check TopComb.continuous_normalizerQuotientFixedHom
/-- info: 'TopComb.continuous_normalizerQuotientFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerQuotientFixedHom

#check TopComb.exists_normalizerQuotient_orthogonalHom
/-- info: 'TopComb.exists_normalizerQuotient_orthogonalHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizerQuotient_orthogonalHom

#check TopComb.StiefelSpace
/-- info: 'TopComb.StiefelSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace

#check TopComb.StiefelSpace.frame
/-- info: 'TopComb.StiefelSpace.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.frame

#check TopComb.StiefelSpace.frame_smul
/-- info: 'TopComb.StiefelSpace.frame_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.frame_smul

#check TopComb.StiefelSpace.continuous_frame
/-- info: 'TopComb.StiefelSpace.continuous_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.continuous_frame

#check TopComb.StiefelSpace.instContinuousSMul
/-- info: 'TopComb.StiefelSpace.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.instContinuousSMul

#check TopComb.StiefelSpace.eq_one_of_smul_eq
/-- info: 'TopComb.StiefelSpace.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.eq_one_of_smul_eq

#check TopComb.StiefelSpace.isConnBelow
/-- info: 'TopComb.StiefelSpace.isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.isConnBelow

#check TopComb.StiefelSpace.orthogonalMulAction
/-- info: 'TopComb.StiefelSpace.orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.orthogonalMulAction

#check TopComb.StiefelSpace.continuousSMul_orthogonalMulAction
/-- info: 'TopComb.StiefelSpace.continuousSMul_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.continuousSMul_orthogonalMulAction

#check TopComb.StiefelSpace.orthogonal_smul_smul
/-- info: 'TopComb.StiefelSpace.orthogonal_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.orthogonal_smul_smul

#check TopComb.StiefelSpace.exists_unitaryMap_standard_eq
/-- info: 'TopComb.StiefelSpace.exists_unitaryMap_standard_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.exists_unitaryMap_standard_eq

#check TopComb.StiefelSpace.isPretransitive_orthogonalMulAction
/-- info: 'TopComb.StiefelSpace.isPretransitive_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.isPretransitive_orthogonalMulAction

#check TopComb.StiefelSpace.isEuclideanNeighborhoodRetract
/-- info: 'TopComb.StiefelSpace.isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StiefelSpace.isEuclideanNeighborhoodRetract

#check TopComb.stiefelBundleMulAction
/-- info: 'TopComb.stiefelBundleMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stiefelBundleMulAction

#check TopComb.stiefelBundle_smul_mk
/-- info: 'TopComb.stiefelBundle_smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stiefelBundle_smul_mk

#check TopComb.isPretransitive_stiefelBundle
/-- info: 'TopComb.isPretransitive_stiefelBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_stiefelBundle

#check TopComb.continuousSMul_stiefelBundle
/-- info: 'TopComb.continuousSMul_stiefelBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_stiefelBundle

#check TopComb.isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace
/-- info: 'TopComb.isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace

#check TopComb.exists_stiefelSpace
/-- info: 'TopComb.exists_stiefelSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stiefelSpace

#check TopComb.exists_stiefelSpace_of_lieGroup
/-- info: 'TopComb.exists_stiefelSpace_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stiefelSpace_of_lieGroup
