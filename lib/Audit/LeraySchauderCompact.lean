module

import TopComb.LeraySchauder.PrimeOrderGroups
import TopComb.LeraySchauder.FixedSpaceLimit
import TopComb.LeraySchauder.RelatedFields
import TopComb.LeraySchauder.FixedSpaceExcess
import TopComb.LeraySchauder.TorusFields
import TopComb.LeraySchauder.FixedRowFormula
import TopComb.LeraySchauder.CompactIsotropy
import TopComb.LeraySchauder.CompactFieldFormula

/-! # Winding numbers for compact Lie groups. Statements and transitive axioms -/

-- TopComb.LeraySchauder.PrimeOrderGroups

#check TopComb.LeraySchauder.IsApproximatedBy
/--
info: 'TopComb.LeraySchauder.IsApproximatedBy' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsApproximatedBy

#check TopComb.LeraySchauder.isApproximatedBy_zpowers
/--
info: 'TopComb.LeraySchauder.isApproximatedBy_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isApproximatedBy_zpowers

#check TopComb.LeraySchauder.exists_primeOrder_approximation
/--
info: 'TopComb.LeraySchauder.exists_primeOrder_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_primeOrder_approximation

-- TopComb.LeraySchauder.FixedSpaceLimit

#check TopComb.LeraySchauder.IsSubmoduleLimit
/--
info: 'TopComb.LeraySchauder.IsSubmoduleLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsSubmoduleLimit

#check TopComb.LeraySchauder.IsSubmoduleLimit.exists_mem
/--
info: 'TopComb.LeraySchauder.IsSubmoduleLimit.exists_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsSubmoduleLimit.exists_mem

#check TopComb.LeraySchauder.IsSubmoduleLimit.eventually_eq
/--
info: 'TopComb.LeraySchauder.IsSubmoduleLimit.eventually_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsSubmoduleLimit.eventually_eq

#check TopComb.LeraySchauder.IsApproximatedBy.isSubmoduleLimit_fixedVec
/--
info: 'TopComb.LeraySchauder.IsApproximatedBy.isSubmoduleLimit_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsApproximatedBy.isSubmoduleLimit_fixedVec

#check TopComb.LeraySchauder.IsCompactField.toSubmodule
/--
info: 'TopComb.LeraySchauder.IsCompactField.toSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.toSubmodule

#check TopComb.LeraySchauder.IsSubmoduleLimit.eventually_windingNumber_eq
/--
info: 'TopComb.LeraySchauder.IsSubmoduleLimit.eventually_windingNumber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsSubmoduleLimit.eventually_windingNumber_eq

#check TopComb.LeraySchauder.subspaceWinding
/--
info: 'TopComb.LeraySchauder.subspaceWinding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.subspaceWinding

#check TopComb.LeraySchauder.rowWinding_eq_subspaceWinding
/--
info: 'TopComb.LeraySchauder.rowWinding_eq_subspaceWinding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowWinding_eq_subspaceWinding

#check TopComb.LeraySchauder.IsSubmoduleLimit.eventually_subspaceWinding_eq
/--
info: 'TopComb.LeraySchauder.IsSubmoduleLimit.eventually_subspaceWinding_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsSubmoduleLimit.eventually_subspaceWinding_eq

-- TopComb.LeraySchauder.RelatedFields

#check TopComb.LeraySchauder.RelatedFields
/--
info: 'TopComb.LeraySchauder.RelatedFields' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields

#check TopComb.LeraySchauder.fixedMap
/--
info: 'TopComb.LeraySchauder.fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedMap

#check TopComb.LeraySchauder.fixedPart
/--
info: 'TopComb.LeraySchauder.fixedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedPart

#check TopComb.LeraySchauder.RelatedFields.symm
/--
info: 'TopComb.LeraySchauder.RelatedFields.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.symm

#check TopComb.LeraySchauder.RelatedFields.comp
/--
info: 'TopComb.LeraySchauder.RelatedFields.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.comp

#check TopComb.LeraySchauder.RelatedFields.map_mem
/--
info: 'TopComb.LeraySchauder.RelatedFields.map_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.map_mem

#check TopComb.LeraySchauder.RelatedFields.fixed
/--
info: 'TopComb.LeraySchauder.RelatedFields.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.fixed

#check TopComb.LeraySchauder.RelatedFields.rowWinding_fixed
/--
info: 'TopComb.LeraySchauder.RelatedFields.rowWinding_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.rowWinding_fixed

#check TopComb.LeraySchauder.RelatedFields.rowWinding_botEquiv
/--
info: 'TopComb.LeraySchauder.RelatedFields.rowWinding_botEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.rowWinding_botEquiv

#check TopComb.LeraySchauder.RelatedFields.exists_sub_eq_sum
/--
info: 'TopComb.LeraySchauder.RelatedFields.exists_sub_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.exists_sub_eq_sum

#check TopComb.LeraySchauder.RelatedFields.rowWinding_eq_of_subset
/--
info: 'TopComb.LeraySchauder.RelatedFields.rowWinding_eq_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.rowWinding_eq_of_subset

#check TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero
/--
info: 'TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero

#check TopComb.LeraySchauder.RelatedFields.rowWinding_eq_zero
/--
info: 'TopComb.LeraySchauder.RelatedFields.rowWinding_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.rowWinding_eq_zero

#check TopComb.LeraySchauder.RelatedFields.const
/--
info: 'TopComb.LeraySchauder.RelatedFields.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.const

-- TopComb.LeraySchauder.FixedSpaceExcess

#check TopComb.LeraySchauder.RelatedFields.exists_pos_le_norm
/--
info: 'TopComb.LeraySchauder.RelatedFields.exists_pos_le_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.exists_pos_le_norm

#check TopComb.LeraySchauder.RelatedFields.of_near
/--
info: 'TopComb.LeraySchauder.RelatedFields.of_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.of_near

#check TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_of_finrank_gt
/--
info: 'TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_of_finrank_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_of_finrank_gt

-- TopComb.LeraySchauder.TorusFields

#check TopComb.LeraySchauder.rowDegree_botEquiv
/--
info: 'TopComb.LeraySchauder.rowDegree_botEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_botEquiv

#check TopComb.LeraySchauder.IsotropyModel.orbitCoeff_top
/--
info: 'TopComb.LeraySchauder.IsotropyModel.orbitCoeff_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.orbitCoeff_top

#check TopComb.LeraySchauder.IsotropyModel.orbitCoeff_eq_zero_of_ne_top
/--
info: 'TopComb.LeraySchauder.IsotropyModel.orbitCoeff_eq_zero_of_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.orbitCoeff_eq_zero_of_ne_top

#check TopComb.LeraySchauder.IsotropyModel.isUnit_rowDegree
/--
info: 'TopComb.LeraySchauder.IsotropyModel.isUnit_rowDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.isUnit_rowDegree

#check TopComb.LeraySchauder.IsotropyModel.nonempty_of_eq_bot
/--
info: 'TopComb.LeraySchauder.IsotropyModel.nonempty_of_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.nonempty_of_eq_bot

#check TopComb.LeraySchauder.IsotropyModel.exists_restrict
/--
info: 'TopComb.LeraySchauder.IsotropyModel.exists_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.exists_restrict

#check TopComb.LeraySchauder.RelatedFields.windingNumber_sub_eq_of_isTorus
/--
info: 'TopComb.LeraySchauder.RelatedFields.windingNumber_sub_eq_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.windingNumber_sub_eq_of_isTorus

#check TopComb.LeraySchauder.RelatedFields.windingNumber_eq_mul_of_isTorus
/--
info: 'TopComb.LeraySchauder.RelatedFields.windingNumber_eq_mul_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.windingNumber_eq_mul_of_isTorus

#check TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero_of_isTorus
/--
info: 'TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero_of_isTorus

#check TopComb.LeraySchauder.RelatedFields.windingNumber_eq_of_isTorus
/--
info: 'TopComb.LeraySchauder.RelatedFields.windingNumber_eq_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.windingNumber_eq_of_isTorus

-- TopComb.LeraySchauder.FixedRowFormula

#check TopComb.LeraySchauder.fixedVec_anti
/--
info: 'TopComb.LeraySchauder.fixedVec_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedVec_anti

#check TopComb.LeraySchauder.exists_isotropyGroup_fixedVec_eq
/--
info: 'TopComb.LeraySchauder.exists_isotropyGroup_fixedVec_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isotropyGroup_fixedVec_eq

#check TopComb.LeraySchauder.RelatedFields.exists_rowWinding_sub_eq_finsum
/--
info: 'TopComb.LeraySchauder.RelatedFields.exists_rowWinding_sub_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.exists_rowWinding_sub_eq_finsum

-- TopComb.LeraySchauder.CompactIsotropy

#check TopComb.LeraySchauder.continuous_apply_isometry
/--
info: 'TopComb.LeraySchauder.continuous_apply_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuous_apply_isometry

#check TopComb.LeraySchauder.exists_isotropyModel_of_isClosed
/--
info: 'TopComb.LeraySchauder.exists_isotropyModel_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isotropyModel_of_isClosed

#check TopComb.LeraySchauder.finite_isotropyGroups
/--
info: 'TopComb.LeraySchauder.finite_isotropyGroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.finite_isotropyGroups

-- TopComb.LeraySchauder.CompactFieldFormula

#check TopComb.LeraySchauder.RelatedFields.exists_windingNumber_sub_eq_mul_finsum
/--
info: 'TopComb.LeraySchauder.RelatedFields.exists_windingNumber_sub_eq_mul_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.exists_windingNumber_sub_eq_mul_finsum

#check TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_sub_of_isMaximalTorus
/--
info: 'TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_sub_of_isMaximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_sub_of_isMaximalTorus
