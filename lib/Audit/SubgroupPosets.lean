module

import TopComb.Connectivity.WeakEquivalenceCompact
import TopComb.Nerve.LowerFiniteFiber
import TopComb.Examples.SubgroupPosets

/-!
# Axiom audit: posets of `p`-subgroups and the fiber lemma for posets with finite lower sets

The statements of the results on posets of `p`-subgroups and the fiber lemma for posets with finite lower sets,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.exists_comp_eq_of_range_subset
/--
info: 'TopComb.exists_comp_eq_of_range_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_comp_eq_of_range_subset

#check TopComb.exists_genLoop_map_eq
/--
info: 'TopComb.exists_genLoop_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_genLoop_map_eq

#check TopComb.isWeakHomotopyEquivalence_of_isCompact
/--
info: 'TopComb.isWeakHomotopyEquivalence_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeakHomotopyEquivalence_of_isCompact

#check TopComb.Nerve.isClosedEmbedding_orderComplexMap_subtype
/--
info: 'TopComb.Nerve.isClosedEmbedding_orderComplexMap_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isClosedEmbedding_orderComplexMap_subtype

#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic

#check TopComb.PSubgroupPoset
/--
info: 'TopComb.PSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PSubgroupPoset

#check TopComb.IsElementaryAbelianSubgroup
/--
info: 'TopComb.IsElementaryAbelianSubgroup' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsElementaryAbelianSubgroup

#check TopComb.ElementaryPSubgroupPoset
/--
info: 'TopComb.ElementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ElementaryPSubgroupPoset

#check TopComb.elementaryPSubgroupInclusion
/--
info: 'TopComb.elementaryPSubgroupInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.elementaryPSubgroupInclusion

#check TopComb.natCard_eq_pow_iff_isPGroup
/--
info: 'TopComb.natCard_eq_pow_iff_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_eq_pow_iff_isPGroup

#check TopComb.omegaCenter
/--
info: 'TopComb.omegaCenter' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omegaCenter

#check TopComb.isElementaryAbelianSubgroup_omegaCenter
/--
info: 'TopComb.isElementaryAbelianSubgroup_omegaCenter' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isElementaryAbelianSubgroup_omegaCenter

#check TopComb.omegaCenter_ne_bot
/--
info: 'TopComb.omegaCenter_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omegaCenter_ne_bot

#check TopComb.IsElementaryAbelianSubgroup.sup_omegaCenter
/--
info: 'TopComb.IsElementaryAbelianSubgroup.sup_omegaCenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsElementaryAbelianSubgroup.sup_omegaCenter

#check TopComb.exists_natCard_eq_pow_of_le
/--
info: 'TopComb.exists_natCard_eq_pow_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_natCard_eq_pow_of_le

#check TopComb.contractibleSpace_elementarySubgroups_le
/--
info: 'TopComb.contractibleSpace_elementarySubgroups_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_elementarySubgroups_le

#check TopComb.finite_Iic_pSubgroupPoset
/--
info: 'TopComb.finite_Iic_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_Iic_pSubgroupPoset

#check TopComb.exists_homotopyEquiv_elementaryPSubgroupPoset
/--
info: 'TopComb.exists_homotopyEquiv_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_elementaryPSubgroupPoset
