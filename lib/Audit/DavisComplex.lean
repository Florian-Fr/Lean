module

import TopComb.DavisComplex.Overview

/-! # Axiom audit of the library: the Davis complex of a Coxeter group

Prints the main results of the folder `TopComb.DavisComplex` (the poset of spherical cosets, the
contractibility of the Davis complex and of its fixed point sets, finite and torsion-free subgroups,
growth series, Euler characteristics, rational homology, links and manifolds), and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/DavisComplex.lean`.
-/

#check TopComb.DavisComplex.isSpherical_descentSet
/-- info: 'TopComb.DavisComplex.isSpherical_descentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isSpherical_descentSet

#check TopComb.DavisComplex.IsSpherical.exists_longest
/-- info: 'TopComb.DavisComplex.IsSpherical.exists_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.IsSpherical.exists_longest

#check TopComb.DavisComplex.mem_nerve_iff
/-- info: 'TopComb.DavisComplex.mem_nerve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.mem_nerve_iff

#check TopComb.DavisComplex.exists_finite_descentClosed
/-- info: 'TopComb.DavisComplex.exists_finite_descentClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_finite_descentClosed

#check TopComb.DavisComplex.SphericalCoset.mk_le_mk_iff
/-- info: 'TopComb.DavisComplex.SphericalCoset.mk_le_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.SphericalCoset.mk_le_mk_iff

#check TopComb.DavisComplex.SphericalCoset.mem_stabilizer_mk_iff
/-- info: 'TopComb.DavisComplex.SphericalCoset.mem_stabilizer_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.SphericalCoset.mem_stabilizer_mk_iff

#check TopComb.DavisComplex.SphericalCoset.exists_smul_eq_iff
/-- info: 'TopComb.DavisComplex.SphericalCoset.exists_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.SphericalCoset.exists_smul_eq_iff

#check TopComb.DavisComplex.iUnion_chamber
/-- info: 'TopComb.DavisComplex.iUnion_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.iUnion_chamber

#check TopComb.DavisComplex.SphericalCoset.finite_Iic
/-- info: 'TopComb.DavisComplex.SphericalCoset.finite_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.SphericalCoset.finite_Iic

#check TopComb.DavisComplex.SphericalCoset.finite_Ici
/-- info: 'TopComb.DavisComplex.SphericalCoset.finite_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.SphericalCoset.finite_Ici

#check TopComb.DavisComplex.contractibleSpace_chamber
/-- info: 'TopComb.DavisComplex.contractibleSpace_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_chamber

#check TopComb.DavisComplex.contractibleSpace_davisComplex
/-- info: 'TopComb.DavisComplex.contractibleSpace_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_davisComplex

#check TopComb.DavisComplex.exists_conj_mem_parabolic
/-- info: 'TopComb.DavisComplex.exists_conj_mem_parabolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_conj_mem_parabolic

#check TopComb.DavisComplex.exists_forall_smul_eq
/-- info: 'TopComb.DavisComplex.exists_forall_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_forall_smul_eq

#check TopComb.DavisComplex.finite_subgroup_iff
/-- info: 'TopComb.DavisComplex.finite_subgroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finite_subgroup_iff

#check TopComb.DavisComplex.isOfFinOrder_iff
/-- info: 'TopComb.DavisComplex.isOfFinOrder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isOfFinOrder_iff

#check TopComb.DavisComplex.residuallyFinite
/-- info: 'TopComb.DavisComplex.residuallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.residuallyFinite

#check TopComb.DavisComplex.exists_torsionFree_finiteIndex
/-- info: 'TopComb.DavisComplex.exists_torsionFree_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_torsionFree_finiteIndex

#check TopComb.DavisComplex.eq_one_of_smul_eq
/-- info: 'TopComb.DavisComplex.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eq_one_of_smul_eq

#check TopComb.DavisComplex.sum_mul_growthSeries
/-- info: 'TopComb.DavisComplex.sum_mul_growthSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.sum_mul_growthSeries

#check TopComb.DavisComplex.eval_inv_eq_sum_mul
/-- info: 'TopComb.DavisComplex.eval_inv_eq_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eval_inv_eq_sum_mul

#check TopComb.DavisComplex.eval_one_eq_eulerCharacteristic_mul
/-- info: 'TopComb.DavisComplex.eval_one_eq_eulerCharacteristic_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eval_one_eq_eulerCharacteristic_mul

#check TopComb.DavisComplex.eulerCharacteristic_of_finite
/-- info: 'TopComb.DavisComplex.eulerCharacteristic_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eulerCharacteristic_of_finite

#check TopComb.DavisComplex.card_le_of_mem_davisComplex
/-- info: 'TopComb.DavisComplex.card_le_of_mem_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.card_le_of_mem_davisComplex

#check TopComb.DavisComplex.finite_faces_of_mem
/-- info: 'TopComb.DavisComplex.finite_faces_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finite_faces_of_mem

#check TopComb.DavisComplex.exists_smul_mem_chamber_one
/-- info: 'TopComb.DavisComplex.exists_smul_mem_chamber_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_smul_mem_chamber_one

#check TopComb.DavisComplex.isQuotientCoveringMap_orbitMap
/-- info: 'TopComb.DavisComplex.isQuotientCoveringMap_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isQuotientCoveringMap_orbitMap

#check TopComb.DavisComplex.isEilenbergMacLaneSpaceOne_orbitPoset
/-- info: 'TopComb.DavisComplex.isEilenbergMacLaneSpaceOne_orbitPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isEilenbergMacLaneSpaceOne_orbitPoset

#check TopComb.DavisComplex.exists_finiteIndex_isEilenbergMacLaneSpaceOne
/-- info: 'TopComb.DavisComplex.exists_finiteIndex_isEilenbergMacLaneSpaceOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_finiteIndex_isEilenbergMacLaneSpaceOne

#check TopComb.DavisComplex.isZero_groupHomology
/-- info: 'TopComb.DavisComplex.isZero_groupHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupHomology

#check TopComb.DavisComplex.eulerChar_orbitPoset
/-- info: 'TopComb.DavisComplex.eulerChar_orbitPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eulerChar_orbitPoset

#check TopComb.DavisComplex.exists_int_eq_index_mul
/-- info: 'TopComb.DavisComplex.exists_int_eq_index_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_int_eq_index_mul

#check TopComb.DavisComplex.isCombinatorialSphere_link
/-- info: 'TopComb.DavisComplex.isCombinatorialSphere_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isCombinatorialSphere_link

#check TopComb.DavisComplex.isCombinatorialManifold_davisComplex
/-- info: 'TopComb.DavisComplex.isCombinatorialManifold_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isCombinatorialManifold_davisComplex

#check TopComb.DavisComplex.nonempty_chartedSpace_davisComplex
/-- info: 'TopComb.DavisComplex.nonempty_chartedSpace_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_chartedSpace_davisComplex

#check TopComb.DavisComplex.nonempty_chartedSpace_orbitPoset
/-- info: 'TopComb.DavisComplex.nonempty_chartedSpace_orbitPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_chartedSpace_orbitPoset

#check TopComb.DavisComplex.exists_aspherical_manifold
/-- info: 'TopComb.DavisComplex.exists_aspherical_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_aspherical_manifold

#check TopComb.DavisComplex.nerve_comparabilityMatrix
/-- info: 'TopComb.DavisComplex.nerve_comparabilityMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nerve_comparabilityMatrix

#check TopComb.DavisComplex.exists_aspherical_manifold_of_isCombinatorialSphere
/-- info: 'TopComb.DavisComplex.exists_aspherical_manifold_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_aspherical_manifold_of_isCombinatorialSphere

#check TopComb.DavisComplex.exists_eq_mul_shortest
/-- info: 'TopComb.DavisComplex.exists_eq_mul_shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_eq_mul_shortest

#check TopComb.DavisComplex.isSpherical_nearDirections
/-- info: 'TopComb.DavisComplex.isSpherical_nearDirections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isSpherical_nearDirections

#check TopComb.DavisComplex.parabolicDistance_mul
/-- info: 'TopComb.DavisComplex.parabolicDistance_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.parabolicDistance_mul

#check TopComb.DavisComplex.finite_parabolicDistance_le
/-- info: 'TopComb.DavisComplex.finite_parabolicDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finite_parabolicDistance_le

#check TopComb.DavisComplex.contractibleSpace_fixedCosets
/-- info: 'TopComb.DavisComplex.contractibleSpace_fixedCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_fixedCosets

#check TopComb.DavisComplex.isRegularAction_davisComplex
/-- info: 'TopComb.DavisComplex.isRegularAction_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isRegularAction_davisComplex

#check TopComb.DavisComplex.quotient_davisComplex
/-- info: 'TopComb.DavisComplex.quotient_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.quotient_davisComplex

#check TopComb.DavisComplex.orbitSpaceHomeomorph
/-- info: 'TopComb.DavisComplex.orbitSpaceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.orbitSpaceHomeomorph

#check TopComb.DavisComplex.contractibleSpace_orbitSpace_top
/-- info: 'TopComb.DavisComplex.contractibleSpace_orbitSpace_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_orbitSpace_top

#check TopComb.DavisComplex.contractibleSpace_fixedPoints
/-- info: 'TopComb.DavisComplex.contractibleSpace_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_fixedPoints

#check TopComb.DavisComplex.nonempty_fixedPoints_iff
/-- info: 'TopComb.DavisComplex.nonempty_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_fixedPoints_iff

#check TopComb.DavisComplex.finite_stabilizer_point
/-- info: 'TopComb.DavisComplex.finite_stabilizer_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finite_stabilizer_point

#check TopComb.DavisComplex.isAcyclic_of_contractibleSpace
/-- info: 'TopComb.DavisComplex.isAcyclic_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isAcyclic_of_contractibleSpace

#check TopComb.DavisComplex.projective_of_permutation
/-- info: 'TopComb.DavisComplex.projective_of_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.projective_of_permutation

#check TopComb.DavisComplex.chainResolution
/-- info: 'TopComb.DavisComplex.chainResolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.chainResolution

#check TopComb.DavisComplex.groupHomologyIsoQuotient
/-- info: 'TopComb.DavisComplex.groupHomologyIsoQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.groupHomologyIsoQuotient

#check TopComb.DavisComplex.nonempty_groupHomologyIsoOrbitSpace
/-- info: 'TopComb.DavisComplex.nonempty_groupHomologyIsoOrbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupHomologyIsoOrbitSpace

#check TopComb.DavisComplex.nonempty_groupHomologyIso
/-- info: 'TopComb.DavisComplex.nonempty_groupHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupHomologyIso

#check TopComb.DavisComplex.isZero_groupHomology_coxeterGroup
/-- info: 'TopComb.DavisComplex.isZero_groupHomology_coxeterGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupHomology_coxeterGroup

#check TopComb.DavisComplex.isZero_groupHomology_coxeterGroup_of_charZero
/-- info: 'TopComb.DavisComplex.isZero_groupHomology_coxeterGroup_of_charZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupHomology_coxeterGroup_of_charZero

#check TopComb.DavisComplex.natCard_parabolic_pair
/-- info: 'TopComb.DavisComplex.natCard_parabolic_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.natCard_parabolic_pair

#check TopComb.DavisComplex.isSpherical_pair_iff
/-- info: 'TopComb.DavisComplex.isSpherical_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isSpherical_pair_iff

#check TopComb.DavisComplex.eulerCharacteristic_infiniteDihedral
/-- info: 'TopComb.DavisComplex.eulerCharacteristic_infiniteDihedral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eulerCharacteristic_infiniteDihedral

#check TopComb.DavisComplex.eulerCharacteristic_triangle
/-- info: 'TopComb.DavisComplex.eulerCharacteristic_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eulerCharacteristic_triangle

#check TopComb.DavisComplex.natCard_mul_triangle
/-- info: 'TopComb.DavisComplex.natCard_mul_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.natCard_mul_triangle

#check TopComb.DavisComplex.infinite_triangle
/-- info: 'TopComb.DavisComplex.infinite_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.infinite_triangle

#check TopComb.DavisComplex.nerve_triangle
/-- info: 'TopComb.DavisComplex.nerve_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nerve_triangle

#check TopComb.DavisComplex.exists_aspherical_surface
/-- info: 'TopComb.DavisComplex.exists_aspherical_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_aspherical_surface

#check TopComb.DavisComplex.isZero_groupHomology_of_card_le
/-- info: 'TopComb.DavisComplex.isZero_groupHomology_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupHomology_of_card_le

#check TopComb.DavisComplex.isZero_groupCohomology_of_card_le
/-- info: 'TopComb.DavisComplex.isZero_groupCohomology_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupCohomology_of_card_le

#check TopComb.DavisComplex.isZero_groupCohomology_of_isUnit
/-- info: 'TopComb.DavisComplex.isZero_groupCohomology_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupCohomology_of_isUnit

#check TopComb.DavisComplex.isZero_groupCohomology_of_torsionFree
/-- info: 'TopComb.DavisComplex.isZero_groupCohomology_of_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupCohomology_of_torsionFree

#check TopComb.DavisComplex.isHomologyManifold_of_forall_link
/-- info: 'TopComb.DavisComplex.isHomologyManifold_of_forall_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isHomologyManifold_of_forall_link

#check TopComb.DavisComplex.exists_map_eq_link
/-- info: 'TopComb.DavisComplex.exists_map_eq_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_map_eq_link

#check TopComb.DavisComplex.isHomologyManifold_davisComplex
/-- info: 'TopComb.DavisComplex.isHomologyManifold_davisComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isHomologyManifold_davisComplex

#check TopComb.DavisComplex.link_orbitPoset
/-- info: 'TopComb.DavisComplex.link_orbitPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.link_orbitPoset

#check TopComb.DavisComplex.isHomologyManifold_orbitPoset
/-- info: 'TopComb.DavisComplex.isHomologyManifold_orbitPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isHomologyManifold_orbitPoset

#check TopComb.DavisComplex.exists_aspherical_homologyManifold
/-- info: 'TopComb.DavisComplex.exists_aspherical_homologyManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_aspherical_homologyManifold

#check TopComb.DavisComplex.exists_aspherical_homologyManifold_of_isGorensteinStar
/-- info: 'TopComb.DavisComplex.exists_aspherical_homologyManifold_of_isGorensteinStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_aspherical_homologyManifold_of_isGorensteinStar

#check TopComb.DavisComplex.eulerCharacteristic_eq_zero
/-- info: 'TopComb.DavisComplex.eulerCharacteristic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.eulerCharacteristic_eq_zero

#check TopComb.DavisComplex.finsuppEquivHom
/-- info: 'TopComb.DavisComplex.finsuppEquivHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finsuppEquivHom

#check TopComb.DavisComplex.nonempty_homologyIso_directSum
/-- info: 'TopComb.DavisComplex.nonempty_homologyIso_directSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_homologyIso_directSum

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_directSum
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_directSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_directSum

#check TopComb.DavisComplex.bijective_toModule_of_triangular
/-- info: 'TopComb.DavisComplex.bijective_toModule_of_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.bijective_toModule_of_triangular

#check TopComb.DavisComplex.localChainMap
/-- info: 'TopComb.DavisComplex.localChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.localChainMap

#check TopComb.DavisComplex.length_mul_add_of_subset_descentSet
/-- info: 'TopComb.DavisComplex.length_mul_add_of_subset_descentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.length_mul_add_of_subset_descentSet

#check TopComb.DavisComplex.nonempty_groupCohomologyIso
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_of_torsionFree
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_of_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_of_torsionFree

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isUnit
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isUnit

#check TopComb.DavisComplex.subsingleton_relCohomology_of_isAcyclic
/-- info: 'TopComb.DavisComplex.subsingleton_relCohomology_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.subsingleton_relCohomology_of_isAcyclic

#check TopComb.DavisComplex.nonempty_relCohomologyIso
/-- info: 'TopComb.DavisComplex.nonempty_relCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_relCohomologyIso

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_outComplex
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_outComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_outComplex

#check TopComb.DavisComplex.nonempty_homotopyEquiv_mirrors
/-- info: 'TopComb.DavisComplex.nonempty_homotopyEquiv_mirrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_homotopyEquiv_mirrors

#check TopComb.DavisComplex.nonempty_homologyIso_restrict
/-- info: 'TopComb.DavisComplex.nonempty_homologyIso_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_homologyIso_restrict

#check TopComb.DavisComplex.nonempty_mirrorHomologyIso
/-- info: 'TopComb.DavisComplex.nonempty_mirrorHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_mirrorHomologyIso

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_nerve
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_nerve

#check TopComb.DavisComplex.exists_descentSet_eq
/-- info: 'TopComb.DavisComplex.exists_descentSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.exists_descentSet_eq

#check TopComb.DavisComplex.nontrivial_groupCohomology_iff
/-- info: 'TopComb.DavisComplex.nontrivial_groupCohomology_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nontrivial_groupCohomology_iff

#check TopComb.DavisComplex.nontrivial_and_forall_isZero_groupCohomology
/-- info: 'TopComb.DavisComplex.nontrivial_and_forall_isZero_groupCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nontrivial_and_forall_isZero_groupCohomology

#check TopComb.DavisComplex.contractibleSpace_poly_fullSub_compl
/-- info: 'TopComb.DavisComplex.contractibleSpace_poly_fullSub_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.contractibleSpace_poly_fullSub_compl

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isCombinatorialSphere
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isCombinatorialSphere

#check TopComb.DavisComplex.finrank_groupCohomology_of_isCombinatorialSphere
/-- info: 'TopComb.DavisComplex.finrank_groupCohomology_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finrank_groupCohomology_of_isCombinatorialSphere

#check TopComb.DavisComplex.isZero_groupCohomology_of_isCombinatorialSphere
/-- info: 'TopComb.DavisComplex.isZero_groupCohomology_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.isZero_groupCohomology_of_isCombinatorialSphere

#check TopComb.DavisComplex.natCard_stabilizer_ne_zero
/-- info: 'TopComb.DavisComplex.natCard_stabilizer_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.natCard_stabilizer_ne_zero

#check TopComb.DavisComplex.finrank_relHomology_one_add_one
/-- info: 'TopComb.DavisComplex.finrank_relHomology_one_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finrank_relHomology_one_add_one

#check TopComb.DavisComplex.subsingleton_relHomology_one_iff
/-- info: 'TopComb.DavisComplex.subsingleton_relHomology_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.subsingleton_relHomology_one_iff

#check TopComb.DavisComplex.nonempty_groupCohomologyIso_dual
/-- info: 'TopComb.DavisComplex.nonempty_groupCohomologyIso_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.nonempty_groupCohomologyIso_dual

#check TopComb.DavisComplex.subsingleton_groupCohomology_zero
/-- info: 'TopComb.DavisComplex.subsingleton_groupCohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.subsingleton_groupCohomology_zero

#check TopComb.DavisComplex.subsingleton_groupCohomology_one_iff
/-- info: 'TopComb.DavisComplex.subsingleton_groupCohomology_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.subsingleton_groupCohomology_one_iff

#check TopComb.DavisComplex.infinite_of_isCombinatorialSphere
/-- info: 'TopComb.DavisComplex.infinite_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.infinite_of_isCombinatorialSphere

#check TopComb.DavisComplex.finrank_groupCohomology_eq_ite
/-- info: 'TopComb.DavisComplex.finrank_groupCohomology_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finrank_groupCohomology_eq_ite

#check TopComb.DavisComplex.subsingleton_groupCohomology_of_ne
/-- info: 'TopComb.DavisComplex.subsingleton_groupCohomology_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.subsingleton_groupCohomology_of_ne

#check TopComb.DavisComplex.finrank_groupCohomology_triangle
/-- info: 'TopComb.DavisComplex.finrank_groupCohomology_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DavisComplex.finrank_groupCohomology_triangle
