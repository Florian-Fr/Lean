module

import TopComb.TransformationGroups.OneOrbitType
import TopComb.TransformationGroups.OrbitTypeBundle

/-! # Axiom audit of the library: `G`-spaces with one orbit type

Prints the results on `G`-spaces all of whose orbits have type `G/H` (Bredon, *Introduction to
Compact Transformation Groups*, Theorems II.5.8, II.5.9, II.5.13 and Corollaries II.5.10–II.5.12)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OneOrbitType.lean`. -/

#check TopComb.orbitQuotientCongr
/-- info: 'TopComb.orbitQuotientCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientCongr

#check TopComb.orbitQuotientCongr_mk
/-- info: 'TopComb.orbitQuotientCongr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientCongr_mk

#check TopComb.fixedSubMulAction
/-- info: 'TopComb.fixedSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubMulAction

#check TopComb.mem_fixedSubMulAction
/-- info: 'TopComb.mem_fixedSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSubMulAction

#check TopComb.coe_smul_fixedSubMulAction
/-- info: 'TopComb.coe_smul_fixedSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smul_fixedSubMulAction

#check TopComb.cosetSMul
/-- info: 'TopComb.cosetSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSMul

#check TopComb.cosetSMul_mk
/-- info: 'TopComb.cosetSMul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSMul_mk

#check TopComb.cosetSMul_smul
/-- info: 'TopComb.cosetSMul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSMul_smul

#check TopComb.rightTranslate
/-- info: 'TopComb.rightTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightTranslate

#check TopComb.rightTranslate_mk
/-- info: 'TopComb.rightTranslate_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightTranslate_mk

#check TopComb.normalizerQuotient_smul_mk
/-- info: 'TopComb.normalizerQuotient_smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotient_smul_mk

#check TopComb.smul_eq_rightTranslate
/-- info: 'TopComb.smul_eq_rightTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_rightTranslate

#check TopComb.normalizerQuotient_smul_fixed
/-- info: 'TopComb.normalizerQuotient_smul_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotient_smul_fixed

#check TopComb.coe_normalizerQuotient_smul_fixed
/-- info: 'TopComb.coe_normalizerQuotient_smul_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_normalizerQuotient_smul_fixed

#check TopComb.cosetSMul_smul_smul
/-- info: 'TopComb.cosetSMul_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSMul_smul_smul

#check TopComb.isOpenQuotientMap_prodMap_mk_mk
/-- info: 'TopComb.isOpenQuotientMap_prodMap_mk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_prodMap_mk_mk

#check TopComb.continuous_cosetSMul
/-- info: 'TopComb.continuous_cosetSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cosetSMul

#check TopComb.isClosed_fixedSubMulAction
/-- info: 'TopComb.isClosed_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedSubMulAction

#check TopComb.mem_map_conj_iff
/-- info: 'TopComb.mem_map_conj_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_map_conj_iff

#check TopComb.exists_mem_stabilizer_iff
/-- info: 'TopComb.exists_mem_stabilizer_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_stabilizer_iff

#check TopComb.exists_smul_mem_fixedSubMulAction
/-- info: 'TopComb.exists_smul_mem_fixedSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_mem_fixedSubMulAction

#check TopComb.isClosed_of_isOrbitOfType
/-- info: 'TopComb.isClosed_of_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_isOrbitOfType

#check TopComb.stabilizer_eq_of_mem_fixedSubMulAction
/-- info: 'TopComb.stabilizer_eq_of_mem_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_mem_fixedSubMulAction

#check TopComb.mem_normalizer_of_smul_mem
/-- info: 'TopComb.mem_normalizer_of_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_smul_mem

#check TopComb.isHomeomorph_twistedSMul_fixedSubMulAction
/-- info: 'TopComb.isHomeomorph_twistedSMul_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_twistedSMul_fixedSubMulAction

#check TopComb.fixedTwistedHomeomorph
/-- info: 'TopComb.fixedTwistedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwistedHomeomorph

#check TopComb.fixedTwistedHomeomorph_mk
/-- info: 'TopComb.fixedTwistedHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwistedHomeomorph_mk

#check TopComb.fixedTwistedHomeomorph_smul
/-- info: 'TopComb.fixedTwistedHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwistedHomeomorph_smul

#check TopComb.fixedTwistedHomeomorph_symm_smul
/-- info: 'TopComb.fixedTwistedHomeomorph_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwistedHomeomorph_symm_smul

#check TopComb.fixedTwistedHomeomorph_symm_coe
/-- info: 'TopComb.fixedTwistedHomeomorph_symm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwistedHomeomorph_symm_coe

#check TopComb.fixedOrbitQuotientHomeomorph
/-- info: 'TopComb.fixedOrbitQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitQuotientHomeomorph

#check TopComb.fixedOrbitQuotientHomeomorph_mk
/-- info: 'TopComb.fixedOrbitQuotientHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitQuotientHomeomorph_mk

#check TopComb.balancedCosetSMul
/-- info: 'TopComb.balancedCosetSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCosetSMul

#check TopComb.balancedCosetSMul_mk
/-- info: 'TopComb.balancedCosetSMul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCosetSMul_mk

#check TopComb.twistedToBalanced
/-- info: 'TopComb.twistedToBalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedToBalanced

#check TopComb.twistedToBalanced_mk
/-- info: 'TopComb.twistedToBalanced_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedToBalanced_mk

#check TopComb.fixedBalancedHomeomorph
/-- info: 'TopComb.fixedBalancedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBalancedHomeomorph

#check TopComb.fixedBalancedHomeomorph_mk
/-- info: 'TopComb.fixedBalancedHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBalancedHomeomorph_mk

#check TopComb.fixedBalancedHomeomorph_smul
/-- info: 'TopComb.fixedBalancedHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBalancedHomeomorph_smul

#check TopComb.fixedRestrictEquiv
/-- info: 'TopComb.fixedRestrictEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRestrictEquiv

#check TopComb.fixedRestrictEquiv_apply_coe
/-- info: 'TopComb.fixedRestrictEquiv_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRestrictEquiv_apply_coe

#check TopComb.exists_continuous_lift_of_isEmbedding
/-- info: 'TopComb.exists_continuous_lift_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_lift_of_isEmbedding

#check TopComb.normalizerQuotientToCoset
/-- info: 'TopComb.normalizerQuotientToCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientToCoset

#check TopComb.normalizerQuotientToCoset_mk
/-- info: 'TopComb.normalizerQuotientToCoset_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientToCoset_mk

#check TopComb.normalizerQuotientToCoset_mk_mul
/-- info: 'TopComb.normalizerQuotientToCoset_mk_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientToCoset_mk_mul

#check TopComb.rightTranslate_eq_smul
/-- info: 'TopComb.rightTranslate_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightTranslate_eq_smul

#check TopComb.isClosedEmbedding_normalizerQuotientToCoset
/-- info: 'TopComb.isClosedEmbedding_normalizerQuotientToCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_normalizerQuotientToCoset

#check TopComb.isClosedEmbedding_cosetSMul
/-- info: 'TopComb.isClosedEmbedding_cosetSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_cosetSMul

#check TopComb.isOpen_univ_smul_of_isSlice
/-- info: 'TopComb.isOpen_univ_smul_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_univ_smul_of_isSlice

#check TopComb.IsSlice.subset_fixedSubMulAction
/-- info: 'TopComb.IsSlice.subset_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.subset_fixedSubMulAction

#check TopComb.IsSlice.exists_cosetRetraction
/-- info: 'TopComb.IsSlice.exists_cosetRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_cosetRetraction

#check TopComb.IsSlice.isOpenEmbedding_orbitRel_mk
/-- info: 'TopComb.IsSlice.isOpenEmbedding_orbitRel_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpenEmbedding_orbitRel_mk

#check TopComb.exists_localTrivialization_of_isSlice
/-- info: 'TopComb.exists_localTrivialization_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localTrivialization_of_isSlice

#check TopComb.exists_transition
/-- info: 'TopComb.exists_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transition

#check TopComb.exists_transition_of_isOrbitOfType
/-- info: 'TopComb.exists_transition_of_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transition_of_isOrbitOfType

#check TopComb.balancedFixedProj
/-- info: 'TopComb.balancedFixedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedFixedProj

#check TopComb.balancedFixedProj_mk
/-- info: 'TopComb.balancedFixedProj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedFixedProj_mk

#check TopComb.eq_one_of_smul_eq
/-- info: 'TopComb.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_eq

#check TopComb.eq_of_balancedProduct_mk_eq
/-- info: 'TopComb.eq_of_balancedProduct_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_balancedProduct_mk_eq

#check TopComb.sectionOfFixedMap
/-- info: 'TopComb.sectionOfFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionOfFixedMap

#check TopComb.sectionOfFixedMap_mk
/-- info: 'TopComb.sectionOfFixedMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionOfFixedMap_mk

#check TopComb.exists_fixedMap_of_section
/-- info: 'TopComb.exists_fixedMap_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedMap_of_section

#check TopComb.fixedSectionEquiv
/-- info: 'TopComb.fixedSectionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSectionEquiv

#check TopComb.fixedSectionEquiv_apply_mk
/-- info: 'TopComb.fixedSectionEquiv_apply_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSectionEquiv_apply_mk

#check TopComb.exists_equivariantMap_equiv_section
/-- info: 'TopComb.exists_equivariantMap_equiv_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_equiv_section
