module

import TopComb.Cech.TopDegreeComponents
import TopComb.Cech.SphereHalves
import TopComb.TransformationGroups.SpecialExceptionalAbsent
import TopComb.TransformationGroups.ReflectionFixed

/-! # Axiom audit of the library: top-degree Čech cohomology, Theorems IV.2.6 and IV.3.12

Prints the results on top-degree Čech cohomology and disconnected complements, on halves of
integral Čech cohomology spheres, and Theorems IV.2.6 and IV.3.12 of Bredon's *Introduction to
Compact Transformation Groups*, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TopDegreeComponents.lean`. -/

#check TopComb.Cech.linearMap_eq_zero_of_linearEquiv_zmod_two
/-- info: 'TopComb.Cech.linearMap_eq_zero_of_linearEquiv_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.linearMap_eq_zero_of_linearEquiv_zmod_two

#check TopComb.Cech.onePointMap_val_injective
/-- info: 'TopComb.Cech.onePointMap_val_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointMap_val_injective

#check TopComb.Cech.onePointMap_val_preimage_infty
/-- info: 'TopComb.Cech.onePointMap_val_preimage_infty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointMap_val_preimage_infty

#check TopComb.Cech.range_onePointMap_val
/-- info: 'TopComb.Cech.range_onePointMap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_onePointMap_val

#check TopComb.Cech.continuous_onePointMap_val
/-- info: 'TopComb.Cech.continuous_onePointMap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_onePointMap_val

#check TopComb.Cech.isClosedEmbedding_onePointMap_val
/-- info: 'TopComb.Cech.isClosedEmbedding_onePointMap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_onePointMap_val

#check TopComb.Cech.onePointRestriction
/-- info: 'TopComb.Cech.onePointRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointRestriction

#check TopComb.Cech.not_isPreconnected_compl_of_not_surjective
/-- info: 'TopComb.Cech.not_isPreconnected_compl_of_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_isPreconnected_compl_of_not_surjective

#check TopComb.Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace
/-- info: 'TopComb.Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace

#check TopComb.Cech.cohomologyRestriction_eq_zero_of_ne_univ
/-- info: 'TopComb.Cech.cohomologyRestriction_eq_zero_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRestriction_eq_zero_of_ne_univ

#check TopComb.Cech.isIso_pointCohomologyMap_zero
/-- info: 'TopComb.Cech.isIso_pointCohomologyMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_zero

#check TopComb.Cech.IsAcyclic.surjective_pointCohomologyMap
/-- info: 'TopComb.Cech.IsAcyclic.surjective_pointCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.surjective_pointCohomologyMap

#check TopComb.Cech.IsAcyclic.subsingleton
/-- info: 'TopComb.Cech.IsAcyclic.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.subsingleton

#check TopComb.Cech.IsIntCohomologySphere.of_homeomorph
/-- info: 'TopComb.Cech.IsIntCohomologySphere.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.of_homeomorph

#check TopComb.Cech.IsIntCohomologySphere.preconnectedSpace
/-- info: 'TopComb.Cech.IsIntCohomologySphere.preconnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.preconnectedSpace

#check TopComb.Cech.IsIntCohomologySphere.zeroEquiv
/-- info: 'TopComb.Cech.IsIntCohomologySphere.zeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.zeroEquiv

#check TopComb.Cech.IsIntCohomologySphere.subsingleton
/-- info: 'TopComb.Cech.IsIntCohomologySphere.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.subsingleton

#check TopComb.Cech.isAcyclic_of_section
/-- info: 'TopComb.Cech.isAcyclic_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_section

#check TopComb.Cech.isIntCohomologySphere_inter
/-- info: 'TopComb.Cech.isIntCohomologySphere_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_inter

#check TopComb.isPreconnected_of_isOpenMap
/-- info: 'TopComb.isPreconnected_of_isOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_of_isOpenMap

#check TopComb.preimage_quotient_mk_singleton
/-- info: 'TopComb.preimage_quotient_mk_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_quotient_mk_singleton

#check TopComb.isPreconnected_orbit_of_isPrincipalOrbit
/-- info: 'TopComb.isPreconnected_orbit_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_orbit_of_isPrincipalOrbit

#check TopComb.preconnectedSpace_of_isPreconnected_orbit
/-- info: 'TopComb.preconnectedSpace_of_isPreconnected_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preconnectedSpace_of_isPreconnected_orbit

#check TopComb.add_eq_of_isSlice
/-- info: 'TopComb.add_eq_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_eq_of_isSlice

#check TopComb.not_isSpecialExceptionalOrbit
/-- info: 'TopComb.not_isSpecialExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isSpecialExceptionalOrbit

#check TopComb.coveringDim_exceptionalSet_add_two_le
/-- info: 'TopComb.coveringDim_exceptionalSet_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_exceptionalSet_add_two_le

#check TopComb.exists_two_sides_of_involution
/-- info: 'TopComb.exists_two_sides_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_two_sides_of_involution

#check TopComb.mem_fixedPoints_iff_mem_orthogonalFixed
/-- info: 'TopComb.mem_fixedPoints_iff_mem_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_iff_mem_orthogonalFixed

#check TopComb.exists_halfSpace_of_isLocallySmooth
/-- info: 'TopComb.exists_halfSpace_of_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfSpace_of_isLocallySmooth

#check TopComb.isIntCohomologySphere_fixedPoints_of_card_eq_two
/-- info: 'TopComb.isIntCohomologySphere_fixedPoints_of_card_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_fixedPoints_of_card_eq_two
