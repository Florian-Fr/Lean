module

import TopComb.TransformationGroups.FamilyExercises.ComplexModels
import TopComb.TransformationGroups.FamilyExercises.FiniteSubcomplex
import TopComb.TransformationGroups.FamilyExercises.FixedPointExtension
import TopComb.TransformationGroups.FamilyExercises.JoinAssociative
import TopComb.TransformationGroups.FamilyExercises.JoinCone
import TopComb.TransformationGroups.FamilyExercises.RestrictedFamily
import TopComb.TransformationGroups.FamilyExercises.SubgroupContraction

/-! # Axiom audit of `TransformationGroups/FamilyExercises/`

Checks for the associativity of the join with the Milnor topology, the join inside the product of
the cones, the restriction of families to a subgroup and the `G`-complexes which are classifying
spaces of families that they depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/FamilyExercises.lean`.
-/

/-! ## `ComplexModels.lean` -/

#check @TopComb.SubgroupContractible.contractibleSpace_fixedPoints
/--
info: 'TopComb.SubgroupContractible.contractibleSpace_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.contractibleSpace_fixedPoints

#check @TopComb.RelGCWComplex.isFamilyNumerable
/--
info: 'TopComb.RelGCWComplex.isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFamilyNumerable

#check @TopComb.RelGCWComplex.isFamilyClassifying_iff_of_inter
/--
info: 'TopComb.RelGCWComplex.isFamilyClassifying_iff_of_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFamilyClassifying_iff_of_inter

#check @TopComb.RelGCWComplex.isFamilyClassifying_iff_of_le
/--
info: 'TopComb.RelGCWComplex.isFamilyClassifying_iff_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFamilyClassifying_iff_of_le

/-! ## `FiniteSubcomplex.lean` -/

#check @TopComb.RelGCWComplex.isCompact_closedCell
/--
info: 'TopComb.RelGCWComplex.isCompact_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isCompact_closedCell

#check @TopComb.RelGCWComplex.exists_isSubcomplex_closedCell
/--
info: 'TopComb.RelGCWComplex.exists_isSubcomplex_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_isSubcomplex_closedCell

#check @TopComb.RelGCWComplex.exists_isSubcomplex_of_isCompact
/--
info: 'TopComb.RelGCWComplex.exists_isSubcomplex_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_isSubcomplex_of_isCompact

#check @TopComb.RelGCWComplex.IsSubcomplex.isGENR
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.isGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.isGENR

#check @TopComb.RelGCWComplex.exists_isENR_fixedSubMulAction
/--
info: 'TopComb.RelGCWComplex.exists_isENR_fixedSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_isENR_fixedSubMulAction

/-! ## `FixedPointExtension.lean` -/

#check @TopComb.extendsOnSections_univ_of_contractibleSpace
/--
info: 'TopComb.extendsOnSections_univ_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendsOnSections_univ_of_contractibleSpace

#check @TopComb.exists_equivariant_extension_of_contractibleSpace
/--
info: 'TopComb.exists_equivariant_extension_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_contractibleSpace

#check @TopComb.isENR_cubeDisk
/--
info: 'TopComb.isENR_cubeDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_cubeDisk

#check @TopComb.exists_extension_prod_cubeDisk
/--
info: 'TopComb.exists_extension_prod_cubeDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_prod_cubeDisk

/-! ## `JoinAssociative.lean` -/

#check @TopComb.continuous_tsum_of_hasSum_one
/--
info: 'TopComb.continuous_tsum_of_hasSum_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_tsum_of_hasSum_one

#check @TopComb.IndexedMilnorJoin.sigmaWeight
/--
info: 'TopComb.IndexedMilnorJoin.sigmaWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaWeight

#check @TopComb.IndexedMilnorJoin.sigmaWeight_of_pos
/--
info: 'TopComb.IndexedMilnorJoin.sigmaWeight_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaWeight_of_pos

#check @TopComb.IndexedMilnorJoin.sigmaWeight_of_not_pos
/--
info: 'TopComb.IndexedMilnorJoin.sigmaWeight_of_not_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaWeight_of_not_pos

#check @TopComb.IndexedMilnorJoin.sigmaWeight_nonneg
/--
info: 'TopComb.IndexedMilnorJoin.sigmaWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaWeight_nonneg

#check @TopComb.IndexedMilnorJoin.sigmaWeight_pos_iff
/--
info: 'TopComb.IndexedMilnorJoin.sigmaWeight_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaWeight_pos_iff

#check @TopComb.IndexedMilnorJoin.hasSum_sigmaWeight_fiber
/--
info: 'TopComb.IndexedMilnorJoin.hasSum_sigmaWeight_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.hasSum_sigmaWeight_fiber

#check @TopComb.IndexedMilnorJoin.finite_support_sigmaWeight
/--
info: 'TopComb.IndexedMilnorJoin.finite_support_sigmaWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.finite_support_sigmaWeight

#check @TopComb.IndexedMilnorJoin.toSigma
/--
info: 'TopComb.IndexedMilnorJoin.toSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.toSigma

#check @TopComb.IndexedMilnorJoin.blockWeight
/--
info: 'TopComb.IndexedMilnorJoin.blockWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.blockWeight

#check @TopComb.IndexedMilnorJoin.hasSum_blockWeight
/--
info: 'TopComb.IndexedMilnorJoin.hasSum_blockWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.hasSum_blockWeight

#check @TopComb.IndexedMilnorJoin.blockWeight_nonneg
/--
info: 'TopComb.IndexedMilnorJoin.blockWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.blockWeight_nonneg

#check @TopComb.IndexedMilnorJoin.weight_le_blockWeight
/--
info: 'TopComb.IndexedMilnorJoin.weight_le_blockWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.weight_le_blockWeight

#check @TopComb.IndexedMilnorJoin.ofSigma
/--
info: 'TopComb.IndexedMilnorJoin.ofSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofSigma

#check @TopComb.IndexedMilnorJoin.ofSigma_toSigma
/--
info: 'TopComb.IndexedMilnorJoin.ofSigma_toSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofSigma_toSigma

#check @TopComb.IndexedMilnorJoin.toSigma_ofSigma
/--
info: 'TopComb.IndexedMilnorJoin.toSigma_ofSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.toSigma_ofSigma

#check @TopComb.IndexedMilnorJoin.continuous_toSigma
/--
info: 'TopComb.IndexedMilnorJoin.continuous_toSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_toSigma

#check @TopComb.IndexedMilnorJoin.continuous_blockWeight
/--
info: 'TopComb.IndexedMilnorJoin.continuous_blockWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_blockWeight

#check @TopComb.IndexedMilnorJoin.continuous_ofSigma
/--
info: 'TopComb.IndexedMilnorJoin.continuous_ofSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_ofSigma

#check @TopComb.IndexedMilnorJoin.sigmaEquiv
/--
info: 'TopComb.IndexedMilnorJoin.sigmaEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaEquiv

#check @TopComb.IndexedMilnorJoin.sigmaEquiv_weight
/--
info: 'TopComb.IndexedMilnorJoin.sigmaEquiv_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaEquiv_weight

#check @TopComb.IndexedMilnorJoin.sigmaEquiv_label
/--
info: 'TopComb.IndexedMilnorJoin.sigmaEquiv_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.sigmaEquiv_label

#check @TopComb.MilnorJoinPair.outerWeight
/--
info: 'TopComb.MilnorJoinPair.outerWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.outerWeight

#check @TopComb.MilnorJoinPair.outerWeight_of_pos
/--
info: 'TopComb.MilnorJoinPair.outerWeight_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.outerWeight_of_pos

#check @TopComb.MilnorJoinPair.outerWeight_of_not_pos
/--
info: 'TopComb.MilnorJoinPair.outerWeight_of_not_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.outerWeight_of_not_pos

#check @TopComb.MilnorJoinPair.outerWeight_nonneg
/--
info: 'TopComb.MilnorJoinPair.outerWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.outerWeight_nonneg

#check @TopComb.MilnorJoinPair.outerWeight_le
/--
info: 'TopComb.MilnorJoinPair.outerWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.outerWeight_le

#check @TopComb.MilnorJoinPair.of_outerWeight_pos
/--
info: 'TopComb.MilnorJoinPair.of_outerWeight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.of_outerWeight_pos

#check @TopComb.MilnorJoinPair.of_innerWeight_lt
/--
info: 'TopComb.MilnorJoinPair.of_innerWeight_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.of_innerWeight_lt

#check @TopComb.MilnorJoinPair.assocFun
/--
info: 'TopComb.MilnorJoinPair.assocFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocFun

#check @TopComb.MilnorJoinPair.innerWeight
/--
info: 'TopComb.MilnorJoinPair.innerWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.innerWeight

#check @TopComb.MilnorJoinPair.innerWeight_of_pos
/--
info: 'TopComb.MilnorJoinPair.innerWeight_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.innerWeight_of_pos

#check @TopComb.MilnorJoinPair.innerWeight_of_not_pos
/--
info: 'TopComb.MilnorJoinPair.innerWeight_of_not_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.innerWeight_of_not_pos

#check @TopComb.MilnorJoinPair.innerWeight_nonneg
/--
info: 'TopComb.MilnorJoinPair.innerWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.innerWeight_nonneg

#check @TopComb.MilnorJoinPair.innerWeight_le
/--
info: 'TopComb.MilnorJoinPair.innerWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.innerWeight_le

#check @TopComb.MilnorJoinPair.of_innerWeight_pos
/--
info: 'TopComb.MilnorJoinPair.of_innerWeight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.of_innerWeight_pos

#check @TopComb.MilnorJoinPair.of_quotient_lt
/--
info: 'TopComb.MilnorJoinPair.of_quotient_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.of_quotient_lt

#check @TopComb.MilnorJoinPair.of_quotient_pos
/--
info: 'TopComb.MilnorJoinPair.of_quotient_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.of_quotient_pos

#check @TopComb.MilnorJoinPair.assocInv
/--
info: 'TopComb.MilnorJoinPair.assocInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocInv

#check @TopComb.MilnorJoinPair.assocInv_assocFun
/--
info: 'TopComb.MilnorJoinPair.assocInv_assocFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocInv_assocFun

#check @TopComb.MilnorJoinPair.assocFun_assocInv
/--
info: 'TopComb.MilnorJoinPair.assocFun_assocInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocFun_assocInv

#check @TopComb.MilnorJoinPair.continuous_outerWeight
/--
info: 'TopComb.MilnorJoinPair.continuous_outerWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_outerWeight

#check @TopComb.MilnorJoinPair.continuous_innerWeight
/--
info: 'TopComb.MilnorJoinPair.continuous_innerWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_innerWeight

#check @TopComb.MilnorJoinPair.continuous_assocFun
/--
info: 'TopComb.MilnorJoinPair.continuous_assocFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_assocFun

#check @TopComb.MilnorJoinPair.continuous_assocInv
/--
info: 'TopComb.MilnorJoinPair.continuous_assocInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_assocInv

#check @TopComb.MilnorJoinPair.assocEquiv
/--
info: 'TopComb.MilnorJoinPair.assocEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocEquiv

#check @TopComb.MilnorJoinPair.assocEquiv_pair
/--
info: 'TopComb.MilnorJoinPair.assocEquiv_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.assocEquiv_pair

#check @TopComb.MilnorJoinPair.swapFun
/--
info: 'TopComb.MilnorJoinPair.swapFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.swapFun

#check @TopComb.MilnorJoinPair.swapFun_swapFun
/--
info: 'TopComb.MilnorJoinPair.swapFun_swapFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.swapFun_swapFun

#check @TopComb.MilnorJoinPair.continuous_swapFun
/--
info: 'TopComb.MilnorJoinPair.continuous_swapFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_swapFun

#check @TopComb.MilnorJoinPair.commEquiv
/--
info: 'TopComb.MilnorJoinPair.commEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.commEquiv

/-! ## `JoinCone.lean` -/

#check @TopComb.MilnorJoinPair.fstWeight
/--
info: 'TopComb.MilnorJoinPair.fstWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fstWeight

#check @TopComb.MilnorJoinPair.sndWeight
/--
info: 'TopComb.MilnorJoinPair.sndWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.sndWeight

#check @TopComb.MilnorJoinPair.fstWeight_ne_zero_iff
/--
info: 'TopComb.MilnorJoinPair.fstWeight_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fstWeight_ne_zero_iff

#check @TopComb.MilnorJoinPair.sndWeight_ne_zero_iff
/--
info: 'TopComb.MilnorJoinPair.sndWeight_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.sndWeight_ne_zero_iff

#check @TopComb.MilnorJoinPair.fstTotal
/--
info: 'TopComb.MilnorJoinPair.fstTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fstTotal

#check @TopComb.MilnorJoinPair.sndTotal
/--
info: 'TopComb.MilnorJoinPair.sndTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.sndTotal

#check @TopComb.MilnorJoinPair.fstTotal_eq
/--
info: 'TopComb.MilnorJoinPair.fstTotal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fstTotal_eq

#check @TopComb.MilnorJoinPair.sndTotal_eq
/--
info: 'TopComb.MilnorJoinPair.sndTotal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.sndTotal_eq

#check @TopComb.MilnorJoinPair.toCones
/--
info: 'TopComb.MilnorJoinPair.toCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.toCones

#check @TopComb.MilnorJoinPair.toCones_pair
/--
info: 'TopComb.MilnorJoinPair.toCones_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.toCones_pair

#check @TopComb.MilnorJoinPair.injective_toCones
/--
info: 'TopComb.MilnorJoinPair.injective_toCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.injective_toCones

#check @TopComb.MilnorJoinPair.range_toCones
/--
info: 'TopComb.MilnorJoinPair.range_toCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.range_toCones

#check @TopComb.MilnorJoinPair.continuous_fstWeight
/--
info: 'TopComb.MilnorJoinPair.continuous_fstWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_fstWeight

#check @TopComb.MilnorJoinPair.continuous_sndWeight
/--
info: 'TopComb.MilnorJoinPair.continuous_sndWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_sndWeight

#check @TopComb.MilnorJoinPair.continuousOn_fstTotal
/--
info: 'TopComb.MilnorJoinPair.continuousOn_fstTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuousOn_fstTotal

#check @TopComb.MilnorJoinPair.continuousOn_sndTotal
/--
info: 'TopComb.MilnorJoinPair.continuousOn_sndTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuousOn_sndTotal

#check @TopComb.MilnorJoinPair.continuous_toCones
/--
info: 'TopComb.MilnorJoinPair.continuous_toCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_toCones

#check @TopComb.MilnorJoinPair.ofCones
/--
info: 'TopComb.MilnorJoinPair.ofCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.ofCones

#check @TopComb.MilnorJoinPair.continuous_ofCones
/--
info: 'TopComb.MilnorJoinPair.continuous_ofCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_ofCones

#check @TopComb.MilnorJoinPair.isEmbedding_toCones
/--
info: 'TopComb.MilnorJoinPair.isEmbedding_toCones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.isEmbedding_toCones

#check @TopComb.MilnorJoinPair.toCones_smul
/--
info: 'TopComb.MilnorJoinPair.toCones_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.toCones_smul

/-! ## `RestrictedFamily.lean` -/

#check @TopComb.subgroupTraceFamily
/--
info: 'TopComb.subgroupTraceFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupTraceFamily

#check @TopComb.subgroupOf_mem_subgroupTraceFamily
/--
info: 'TopComb.subgroupOf_mem_subgroupTraceFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupOf_mem_subgroupTraceFamily

#check @TopComb.subgroupTraceFamily_conj
/--
info: 'TopComb.subgroupTraceFamily_conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupTraceFamily_conj

#check @TopComb.subgroupTraceFamily_of_le
/--
info: 'TopComb.subgroupTraceFamily_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupTraceFamily_of_le

#check @TopComb.subgroupTraceFamily_inf
/--
info: 'TopComb.subgroupTraceFamily_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupTraceFamily_inf

#check @TopComb.isClosed_of_mem_subgroupTraceFamily
/--
info: 'TopComb.isClosed_of_mem_subgroupTraceFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_mem_subgroupTraceFamily

#check @TopComb.isFamilyNumerable_quotient_subgroupTraceFamily
/--
info: 'TopComb.isFamilyNumerable_quotient_subgroupTraceFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_quotient_subgroupTraceFamily

#check @TopComb.IsFamilyNumerable.restrictTrace
/--
info: 'TopComb.IsFamilyNumerable.restrictTrace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.restrictTrace

#check @TopComb.subgroupOfQuotientMap
/--
info: 'TopComb.subgroupOfQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupOfQuotientMap

#check @TopComb.restrictClassifyingEquiv
/--
info: 'TopComb.restrictClassifyingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictClassifyingEquiv

#check @TopComb.SymmetricFour.klein
/--
info: 'TopComb.SymmetricFour.klein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.klein

#check @TopComb.SymmetricFour.mem_klein
/--
info: 'TopComb.SymmetricFour.mem_klein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.mem_klein

#check @TopComb.SymmetricFour.involutions
/--
info: 'TopComb.SymmetricFour.involutions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.involutions

#check @TopComb.SymmetricFour.threeCycles
/--
info: 'TopComb.SymmetricFour.threeCycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.threeCycles

#check @TopComb.SymmetricFour.eq_of_mem_involutions
/--
info: 'TopComb.SymmetricFour.eq_of_mem_involutions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.eq_of_mem_involutions

#check @TopComb.SymmetricFour.inf_eq_of_three_dvd_card
/--
info: 'TopComb.SymmetricFour.inf_eq_of_three_dvd_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.inf_eq_of_three_dvd_card

#check @TopComb.SymmetricFour.exists_between
/--
info: 'TopComb.SymmetricFour.exists_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.exists_between

#check @TopComb.SymmetricFour.exists_mem_subgroupTraceFamily_le_notMem
/--
info: 'TopComb.SymmetricFour.exists_mem_subgroupTraceFamily_le_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFour.exists_mem_subgroupTraceFamily_le_notMem

/-! ## `SubgroupContraction.lean` -/

#check @TopComb.RelGCWComplex.exists_extend_of_stabilizer
/--
info: 'TopComb.RelGCWComplex.exists_extend_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_of_stabilizer

#check @TopComb.RelGCWComplex.exists_homotopy_of_stabilizer
/--
info: 'TopComb.RelGCWComplex.exists_homotopy_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_of_stabilizer

#check @TopComb.CoinducedMaps
/--
info: 'TopComb.CoinducedMaps' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoinducedMaps

#check @TopComb.CoinducedMaps.smul_apply
/--
info: 'TopComb.CoinducedMaps.smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoinducedMaps.smul_apply

#check @TopComb.CoinducedMaps.continuous_of_uncurry
/--
info: 'TopComb.CoinducedMaps.continuous_of_uncurry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoinducedMaps.continuous_of_uncurry

#check @TopComb.CoinducedMaps.continuous_eval
/--
info: 'TopComb.CoinducedMaps.continuous_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoinducedMaps.continuous_eval

#check @TopComb.RelGCWComplex.exists_extend_coinducedMaps
/--
info: 'TopComb.RelGCWComplex.exists_extend_coinducedMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_coinducedMaps

#check @TopComb.RelGCWComplex.subgroupContractible
/--
info: 'TopComb.RelGCWComplex.subgroupContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subgroupContractible
