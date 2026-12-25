module

import TopComb.WreathSquare.PermutationKernel
import TopComb.WreathSquare.PermutationTowerClass
import TopComb.WreathSquare.WeylGroupRestriction

/-! # Axiom audit of the library: Stiefel–Whitney classes of permutation representations

Prints the statements on the Stiefel–Whitney classes of orthogonal representations and of the
permutation representation of `𝔖_{2^m}`, on their restrictions to the iterated wreath product `𝒮_m`
and to `E_m = (ℤ/2)^m`, on the kernel of the restriction to `𝔖_{2^m} × 𝔖_{2^m}`, and on the
restriction to subgroups for general coefficients. Checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/PermutationBundleClasses.lean`. -/

/-! ### Classes of a projective fibration -/

#check @TopComb.ProjectiveFibration.pull_sw
/-- info: 'TopComb.ProjectiveFibration.pull_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveFibration.pull_sw

#check @TopComb.ProjectiveFibration.sw_ofHasRank
/-- info: 'TopComb.ProjectiveFibration.sw_ofHasRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveFibration.sw_ofHasRank

#check @TopComb.ProjectiveFibration.sw_eq_zero_of_section
/-- info: 'TopComb.ProjectiveFibration.sw_eq_zero_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveFibration.sw_eq_zero_of_section

/-! ### The bundle of an orthogonal representation -/

#check @TopComb.RepresentationBundle.fibration
/-- info: 'TopComb.RepresentationBundle.fibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.fibration

#check @TopComb.RepresentationBundle.pull_sw
/-- info: 'TopComb.RepresentationBundle.pull_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.pull_sw

#check @TopComb.RepresentationBundle.sw_eq_of_frame
/-- info: 'TopComb.RepresentationBundle.sw_eq_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.sw_eq_of_frame

#check @TopComb.RepresentationBundle.sw_eq_zero_of_fixed
/-- info: 'TopComb.RepresentationBundle.sw_eq_zero_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.sw_eq_zero_of_fixed

/-! ### Stiefel–Whitney classes of representations -/

#check @TopComb.GroupCohomologyTwo.repClass_eq_zero_of_linearIndependent
/-- info: 'TopComb.GroupCohomologyTwo.repClass_eq_zero_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.repClass_eq_zero_of_linearIndependent

#check @TopComb.GroupCohomologyTwo.groupRes_repClass
/-- info: 'TopComb.GroupCohomologyTwo.groupRes_repClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.groupRes_repClass

#check @TopComb.GroupCohomologyTwo.repClass_congr
/-- info: 'TopComb.GroupCohomologyTwo.repClass_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.repClass_congr

#check @TopComb.GroupCohomologyTwo.freeModelEquiv_repClass
/-- info: 'TopComb.GroupCohomologyTwo.freeModelEquiv_repClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.freeModelEquiv_repClass

/-! ### The permutation representation of the symmetric group -/

#check @TopComb.GroupCohomologyTwo.permClass_eq_zero
/-- info: 'TopComb.GroupCohomologyTwo.permClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.permClass_eq_zero

#check @TopComb.GroupCohomologyTwo.freeModelEquiv_permClass
/-- info: 'TopComb.GroupCohomologyTwo.freeModelEquiv_permClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.freeModelEquiv_permClass

#check @TopComb.WreathTower.sw_permRep_orbitProj
/-- info: 'TopComb.WreathTower.sw_permRep_orbitProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sw_permRep_orbitProj

#check @TopComb.WreathTower.groupRes_permPair_permClass
/-- info: 'TopComb.WreathTower.groupRes_permPair_permClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.groupRes_permPair_permClass

#check @TopComb.WreathTower.torusEquiv_symmetricRestriction
/-- info: 'TopComb.WreathTower.torusEquiv_symmetricRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.torusEquiv_symmetricRestriction

#check @TopComb.WreathTower.symmetricRestriction_permClass
/-- info: 'TopComb.WreathTower.symmetricRestriction_permClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.symmetricRestriction_permClass

#check @TopComb.WreathTower.symmetricRestriction_permClass_eq_zero
/-- info: 'TopComb.WreathTower.symmetricRestriction_permClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.symmetricRestriction_permClass_eq_zero

/-! ### Lemma 3.13 -/

#check @TopComb.WreathTower.cls_sw_bundle_pred
/-- info: 'TopComb.WreathTower.cls_sw_bundle_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_sw_bundle_pred

#check @TopComb.WreathTower.towerRestriction_injective
/-- info: 'TopComb.WreathTower.towerRestriction_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerRestriction_injective

#check @TopComb.WreathTower.elementaryRestriction_towerRestriction
/-- info: 'TopComb.WreathTower.elementaryRestriction_towerRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.elementaryRestriction_towerRestriction

#check @TopComb.WreathTower.towerRestriction_permClass
/-- info: 'TopComb.WreathTower.towerRestriction_permClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerRestriction_permClass

#check @TopComb.WreathTower.towerRestriction_mul_eq_zero
/-- info: 'TopComb.WreathTower.towerRestriction_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerRestriction_mul_eq_zero

#check @TopComb.WreathTower.towerRestriction_mem_adjoin
/-- info: 'TopComb.WreathTower.towerRestriction_mem_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerRestriction_mem_adjoin

/-! ### Lemma 3.12 -/

#check @TopComb.GroupCohomologyTwo.signsRingEquiv_groupResRing_matrixHom
/-- info: 'TopComb.GroupCohomologyTwo.signsRingEquiv_groupResRing_matrixHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.signsRingEquiv_groupResRing_matrixHom

#check @TopComb.WreathTower.linSubst_symmetricRestriction
/-- info: 'TopComb.WreathTower.linSubst_symmetricRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.linSubst_symmetricRestriction

#check @TopComb.WreathTower.range_symmetricRestriction
/-- info: 'TopComb.WreathTower.range_symmetricRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.range_symmetricRestriction

#check @TopComb.WreathTower.range_symmetricRestriction_eq_adjoin
/-- info: 'TopComb.WreathTower.range_symmetricRestriction_eq_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.range_symmetricRestriction_eq_adjoin

#check @TopComb.WreathTower.symmetricRestriction_dicksonClass
/-- info: 'TopComb.WreathTower.symmetricRestriction_dicksonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.symmetricRestriction_dicksonClass

#check @TopComb.WreathTower.algebraicIndependent_dicksonClass
/-- info: 'TopComb.WreathTower.algebraicIndependent_dicksonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.algebraicIndependent_dicksonClass

#check @TopComb.WreathTower.isCompl_ker_symmetricRestriction
/-- info: 'TopComb.WreathTower.isCompl_ker_symmetricRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isCompl_ker_symmetricRestriction

/-! ### Lemma 3.14 -/

#check @TopComb.WreathTower.exists_symmetricRestriction_eq_mul
/-- info: 'TopComb.WreathTower.exists_symmetricRestriction_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_symmetricRestriction_eq_mul

#check @TopComb.WreathTower.ker_groupResRing_permPair
/-- info: 'TopComb.WreathTower.ker_groupResRing_permPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.ker_groupResRing_permPair

/-! ### General coefficients and Sylow subgroups -/

#check @TopComb.equivariantHomotopic_universalGSpace
/-- info: 'TopComb.equivariantHomotopic_universalGSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_universalGSpace

#check @TopComb.GroupRestriction.homotopic_classifyingSpaceMap_conj
/-- info: 'TopComb.GroupRestriction.homotopic_classifyingSpaceMap_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.homotopic_classifyingSpaceMap_conj

#check @TopComb.GroupRestriction.range_coeffRes_subtype_le
/-- info: 'TopComb.GroupRestriction.range_coeffRes_subtype_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.range_coeffRes_subtype_le

#check @TopComb.GroupRestriction.coeffRes_injective_of_index_ne_zero
/-- info: 'TopComb.GroupRestriction.coeffRes_injective_of_index_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.coeffRes_injective_of_index_ne_zero

#check @TopComb.GroupRestriction.coeffRes_sylow_injective
/-- info: 'TopComb.GroupRestriction.coeffRes_sylow_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.coeffRes_sylow_injective

#check @TopComb.GroupRestriction.coeffRes_translations_injective
/-- info: 'TopComb.GroupRestriction.coeffRes_translations_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.coeffRes_translations_injective

#check @TopComb.GroupRestriction.eq_zero_of_coeffRes_perm
/-- info: 'TopComb.GroupRestriction.eq_zero_of_coeffRes_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupRestriction.eq_zero_of_coeffRes_perm
