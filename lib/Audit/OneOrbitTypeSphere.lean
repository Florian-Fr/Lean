module

import TopComb.Cech.HomeomorphVanishing
import TopComb.Cech.ProjectiveRingGysin
import TopComb.Cech.ProjectiveRingThom
import TopComb.CompactLie.RankOneConnected
import TopComb.TransformationGroups.OneOrbitTypeSphere
import TopComb.TransformationGroups.OneOrbitTypeSphereCompact
import TopComb.TransformationGroups.OneOrbitTypeSphereCompactness
import TopComb.TransformationGroups.OneOrbitTypeSphereComponents
import TopComb.TransformationGroups.OneOrbitTypeSphereEffective
import TopComb.TransformationGroups.OneOrbitTypeSphereGroups
import TopComb.TransformationGroups.OneOrbitTypeSphereLocal
import TopComb.TransformationGroups.OneOrbitTypeSphereRank
import TopComb.TransformationGroups.OneOrbitTypeSphereRound
import TopComb.TransformationGroups.OneOrbitTypeSphereSection
import TopComb.TransformationGroups.OneOrbitTypeSphereSingular
import TopComb.TransformationGroups.OneOrbitTypeSphereStationary
import TopComb.TransformationGroups.OneOrbitTypeSphereTori
import TopComb.TransformationGroups.OneOrbitTypeSphereTorus
import TopComb.TransformationGroups.OneOrbitTypeSphereTwoTypes

/-! # Axiom audit of the library: actions with one orbit type on spheres

Prints the statements behind Theorems IV.6.1, IV.6.2 and IV.7.3 and Corollary IV.6.3 of Bredon's
*Introduction to Compact Transformation Groups* and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OneOrbitTypeSphere.lean`.
-/

#check TopComb.Cech.exists_generator_cohomology_zero
/-- info: 'TopComb.Cech.exists_generator_cohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_generator_cohomology_zero

#check TopComb.Cech.nontrivial_cohomology_zero
/-- info: 'TopComb.Cech.nontrivial_cohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nontrivial_cohomology_zero

#check TopComb.Cech.EvenThom.orbitPullback
/-- info: 'TopComb.Cech.EvenThom.orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.orbitPullback

#check TopComb.Cech.EvenThom.exists_cylinder_equiv
/-- info: 'TopComb.Cech.EvenThom.exists_cylinder_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_cylinder_equiv

#check TopComb.Cech.EvenThom.isThom_bottom
/-- info: 'TopComb.Cech.EvenThom.isThom_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isThom_bottom

#check TopComb.Cech.EvenThom.exists_gysin
/-- info: 'TopComb.Cech.EvenThom.exists_gysin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_gysin

#check TopComb.Cech.EvenThom.injective_orbitPullback
/-- info: 'TopComb.Cech.EvenThom.injective_orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.injective_orbitPullback

#check TopComb.Cech.EvenThom.surjective_orbitPullback
/-- info: 'TopComb.Cech.EvenThom.surjective_orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.surjective_orbitPullback

#check TopComb.Cech.EvenThom.exists_degree_of_free
/-- info: 'TopComb.Cech.EvenThom.exists_degree_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_degree_of_free

#check TopComb.Cech.EvenThom.cohomologyMap_const_eq_zero
/-- info: 'TopComb.Cech.EvenThom.cohomologyMap_const_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyMap_const_eq_zero

#check TopComb.Cech.EvenThom.not_exists_generator_cohomology_prod
/-- info: 'TopComb.Cech.EvenThom.not_exists_generator_cohomology_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.not_exists_generator_cohomology_prod

#check TopComb.Cech.EvenThom.exists_cohomology_orbit_prod_ne_zero
/-- info: 'TopComb.Cech.EvenThom.exists_cohomology_orbit_prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_cohomology_orbit_prod_ne_zero

#check TopComb.Cech.bijective_cohomologyMap_of_quotient
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_quotient

#check TopComb.Cech.EvenThom.IsThomFibre.exists_of_bijective
/-- info: 'TopComb.Cech.EvenThom.IsThomFibre.exists_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomFibre.exists_of_bijective

#check TopComb.Cech.EvenThom.coneQuotient
/-- info: 'TopComb.Cech.EvenThom.coneQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneQuotient

#check TopComb.Cech.EvenThom.coneQuotient_mkCyl
/-- info: 'TopComb.Cech.EvenThom.coneQuotient_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneQuotient_mkCyl

#check TopComb.Cech.EvenThom.coneQuotient_preimage
/-- info: 'TopComb.Cech.EvenThom.coneQuotient_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneQuotient_preimage

#check TopComb.Cech.EvenThom.surjective_coneQuotient
/-- info: 'TopComb.Cech.EvenThom.surjective_coneQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.surjective_coneQuotient

#check TopComb.Cech.EvenThom.coneQuotient_eq_iff
/-- info: 'TopComb.Cech.EvenThom.coneQuotient_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneQuotient_eq_iff

#check TopComb.Cech.EvenThom.exists_isThomGroup_quotient
/-- info: 'TopComb.Cech.EvenThom.exists_isThomGroup_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isThomGroup_quotient

#check TopComb.Cech.EvenThom.exists_isThomGroup_circle
/-- info: 'TopComb.Cech.EvenThom.exists_isThomGroup_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isThomGroup_circle

#check TopComb.subsingleton_of_isModCohomologyDisk_of_compactSpace
/-- info: 'TopComb.subsingleton_of_isModCohomologyDisk_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_isModCohomologyDisk_of_compactSpace

#check TopComb.isOrientable_of_isModCohomologyDisk_two
/-- info: 'TopComb.isOrientable_of_isModCohomologyDisk_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_of_isModCohomologyDisk_two

#check TopComb.IsTorusByPGroup.exists_finite_fixedPoints_eq
/-- info: 'TopComb.IsTorusByPGroup.exists_finite_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.exists_finite_fixedPoints_eq

#check TopComb.IsTorusByPGroup.fixedPoints_eq_singleton
/-- info: 'TopComb.IsTorusByPGroup.fixedPoints_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.fixedPoints_eq_singleton

#check TopComb.IsTorusByPGroup.fixedPoints_eq_singleton_of_mem
/-- info: 'TopComb.IsTorusByPGroup.fixedPoints_eq_singleton_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.fixedPoints_eq_singleton_of_mem

#check TopComb.exists_fixedPoints_eq_singleton
/-- info: 'TopComb.exists_fixedPoints_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_eq_singleton

#check TopComb.exists_isMaximalTorus_le_stabilizer
/-- info: 'TopComb.exists_isMaximalTorus_le_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalTorus_le_stabilizer

#check TopComb.lieRank_stabilizer_eq
/-- info: 'TopComb.lieRank_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_stabilizer_eq

#check TopComb.eq_of_smul_mem_connectedComponentIn
/-- info: 'TopComb.eq_of_smul_mem_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_smul_mem_connectedComponentIn

#check TopComb.connectedComponentIn_nonprincipal_eq
/-- info: 'TopComb.connectedComponentIn_nonprincipal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponentIn_nonprincipal_eq

#check TopComb.connectedComponentIn_nonprincipal_subset_orbit
/-- info: 'TopComb.connectedComponentIn_nonprincipal_subset_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponentIn_nonprincipal_subset_orbit

#check TopComb.RankOne.exists_generator_of_finrank_eq_one
/-- info: 'TopComb.RankOne.exists_generator_of_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_generator_of_finrank_eq_one

#check TopComb.RankOne.exists_nat_weight
/-- info: 'TopComb.RankOne.exists_nat_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_nat_weight

#check TopComb.RankOne.exists_minimal_weight
/-- info: 'TopComb.RankOne.exists_minimal_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_minimal_weight

#check TopComb.RankOne.exists_quaternionTriple
/-- info: 'TopComb.RankOne.exists_quaternionTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_quaternionTriple

#check TopComb.RankOne.exists_unitary_hom_ker
/-- info: 'TopComb.RankOne.exists_unitary_hom_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_unitary_hom_ker

#check TopComb.RankOne.finrank_le_one_of_coveringDim_le_one
/-- info: 'TopComb.RankOne.finrank_le_one_of_coveringDim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.finrank_le_one_of_coveringDim_le_one

#check TopComb.RankOne.nonempty_continuousMulEquiv_circle_of_eq_top
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_circle_of_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_circle_of_eq_top

#check TopComb.RankOne.classification_of_lieRank_le_one
/-- info: 'TopComb.RankOne.classification_of_lieRank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.classification_of_lieRank_le_one

#check TopComb.exists_thomGroup_of_lieRank_le_one
/-- info: 'TopComb.exists_thomGroup_of_lieRank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_thomGroup_of_lieRank_le_one

#check TopComb.exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one
/-- info: 'TopComb.exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one

#check TopComb.isCoveringMap_quotient_normal
/-- info: 'TopComb.isCoveringMap_quotient_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoveringMap_quotient_normal

#check TopComb.exists_connected_reduction
/-- info: 'TopComb.exists_connected_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_connected_reduction

#check TopComb.lieRank_ker_add_coveringDim_le
/-- info: 'TopComb.lieRank_ker_add_coveringDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_ker_add_coveringDim_le

#check TopComb.compactSpace_isFiniteDimRealLieGroup_normalizerQuotient
/-- info: 'TopComb.compactSpace_isFiniteDimRealLieGroup_normalizerQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_isFiniteDimRealLieGroup_normalizerQuotient

#check TopComb.lieRank_add_lieRank_normalizerQuotient_le
/-- info: 'TopComb.lieRank_add_lieRank_normalizerQuotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_add_lieRank_normalizerQuotient_le

#check TopComb.lieRank_normalizerQuotient_le_one
/-- info: 'TopComb.lieRank_normalizerQuotient_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_normalizerQuotient_le_one

#check TopComb.subsingleton_cohomology_of_isClosed_of_ne_univ
/-- info: 'TopComb.subsingleton_cohomology_of_isClosed_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_of_isClosed_of_ne_univ

#check TopComb.subsingleton_cohomology_orbitRel_of_isEmbedding
/-- info: 'TopComb.subsingleton_cohomology_orbitRel_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_orbitRel_of_isEmbedding

#check TopComb.exists_homeomorph_orbit_prod
/-- info: 'TopComb.exists_homeomorph_orbit_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_orbit_prod

#check TopComb.pos_of_isRatCohomologySphere
/-- info: 'TopComb.pos_of_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_of_isRatCohomologySphere

#check TopComb.lieRank_le_one_of_free
/-- info: 'TopComb.lieRank_le_one_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_le_one_of_free

#check TopComb.isTransitive_or_free_of_isConnected_orbit
/-- info: 'TopComb.isTransitive_or_free_of_isConnected_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_of_isConnected_orbit

#check TopComb.exists_mem_forall_mem_stabilizer_iff_of_isOpen
/-- info: 'TopComb.exists_mem_forall_mem_stabilizer_iff_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_forall_mem_stabilizer_iff_of_isOpen

#check TopComb.isTransitive_or_free_of_isOrbitOfType
/-- info: 'TopComb.isTransitive_or_free_of_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_of_isOrbitOfType

#check TopComb.nonempty_quotient_continuousMulEquiv
/-- info: 'TopComb.nonempty_quotient_continuousMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_quotient_continuousMulEquiv

#check TopComb.nonempty_continuousMulEquiv_of_ker_eq
/-- info: 'TopComb.nonempty_continuousMulEquiv_of_ker_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_continuousMulEquiv_of_ker_eq

#check TopComb.exists_unitQuaternion_hom_specialOrthogonalGroup
/-- info: 'TopComb.exists_unitQuaternion_hom_specialOrthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitQuaternion_hom_specialOrthogonalGroup

#check TopComb.nonempty_continuousMulEquiv_of_lieRank_le_one
/-- info: 'TopComb.nonempty_continuousMulEquiv_of_lieRank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_continuousMulEquiv_of_lieRank_le_one

#check TopComb.signVector
/-- info: 'TopComb.signVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signVector

#check TopComb.signVector_mul
/-- info: 'TopComb.signVector_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signVector_mul

#check TopComb.signVector_one
/-- info: 'TopComb.signVector_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signVector_one

#check TopComb.diagonal_signVector_mem
/-- info: 'TopComb.diagonal_signVector_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonal_signVector_mem

#check TopComb.signDiagonal
/-- info: 'TopComb.signDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signDiagonal

#check TopComb.signDiagonal_injective
/-- info: 'TopComb.signDiagonal_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signDiagonal_injective

#check TopComb.not_free_specialOrthogonalGroup
/-- info: 'TopComb.not_free_specialOrthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_free_specialOrthogonalGroup

#check TopComb.isTransitive_or_free_of_connected
/-- info: 'TopComb.isTransitive_or_free_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_of_connected

#check TopComb.eq_one_of_smul_eq_of_finite_orbit
/-- info: 'TopComb.eq_one_of_smul_eq_of_finite_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_eq_of_finite_orbit

#check TopComb.isTransitive_or_free_of_one
/-- info: 'TopComb.isTransitive_or_free_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_of_one

#check TopComb.isTransitive_or_free_sphere_zero
/-- info: 'TopComb.isTransitive_or_free_sphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_sphere_zero

#check TopComb.finite_or_nonempty_continuousMulEquiv_of_free_sphere
/-- info: 'TopComb.finite_or_nonempty_continuousMulEquiv_of_free_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_or_nonempty_continuousMulEquiv_of_free_sphere

#check TopComb.isTransitive_or_free_sphere
/-- info: 'TopComb.isTransitive_or_free_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransitive_or_free_sphere

#check TopComb.mem_ker_iff_forall_orthogonalOp_eq
/-- info: 'TopComb.mem_ker_iff_forall_orthogonalOp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_ker_iff_forall_orthogonalOp_eq

#check TopComb.forall_exists_orthogonalOp_eq_or_free_of_injective
/-- info: 'TopComb.forall_exists_orthogonalOp_eq_or_free_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_exists_orthogonalOp_eq_or_free_of_injective

#check TopComb.forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker
/-- info: 'TopComb.forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker

#check TopComb.exists_homeomorph_euclideanHalfSpace_of_transitive
/-- info: 'TopComb.exists_homeomorph_euclideanHalfSpace_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_euclideanHalfSpace_of_transitive

#check TopComb.orthogonalOp_repr_symm
/-- info: 'TopComb.orthogonalOp_repr_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_repr_symm

#check TopComb.submoduleSphereHomeomorph
/-- info: 'TopComb.submoduleSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submoduleSphereHomeomorph

#check TopComb.HasTwoOrbitTypesNear
/-- info: 'TopComb.HasTwoOrbitTypesNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasTwoOrbitTypesNear

#check TopComb.hasTwoOrbitTypesNear_iff
/-- info: 'TopComb.hasTwoOrbitTypesNear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTwoOrbitTypesNear_iff

#check TopComb.isPrincipalOrbit_iff_notMem_orthogonalFixed
/-- info: 'TopComb.isPrincipalOrbit_iff_notMem_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_iff_notMem_orthogonalFixed

#check TopComb.hasTwoOrbitTypesNear_cases
/-- info: 'TopComb.hasTwoOrbitTypesNear_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTwoOrbitTypesNear_cases

#check TopComb.isOpen_dense_hasTwoOrbitTypesNear
/-- info: 'TopComb.isOpen_dense_hasTwoOrbitTypesNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_dense_hasTwoOrbitTypesNear

#check TopComb.isPrincipalOrbit_coe_symm_of_ne_zero
/-- info: 'TopComb.isPrincipalOrbit_coe_symm_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_coe_symm_of_ne_zero

#check TopComb.hasTwoOrbitTypesNear_of_isCompact
/-- info: 'TopComb.hasTwoOrbitTypesNear_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTwoOrbitTypesNear_of_isCompact

#check TopComb.exists_normal_of_isSingularOrbit
/-- info: 'TopComb.exists_normal_of_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normal_of_isSingularOrbit

#check TopComb.finiteIndex_of_isMaximalTorus_le
/-- info: 'TopComb.finiteIndex_of_isMaximalTorus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_of_isMaximalTorus_le

#check TopComb.exists_mem_forall_orthogonalOp_eq
/-- info: 'TopComb.exists_mem_forall_orthogonalOp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_forall_orthogonalOp_eq

#check TopComb.smul_eq_of_fixedPoints_eq_singleton
/-- info: 'TopComb.smul_eq_of_fixedPoints_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_fixedPoints_eq_singleton

#check TopComb.fixedPoints_eq_singleton_or_exists_map_conj_le
/-- info: 'TopComb.fixedPoints_eq_singleton_or_exists_map_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_singleton_or_exists_map_conj_le

#check TopComb.lieRank_eq_zero_of_normal
/-- info: 'TopComb.lieRank_eq_zero_of_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_eq_zero_of_normal

#check TopComb.mul_self_eq_one_of_conj_eq_inv
/-- info: 'TopComb.mul_self_eq_one_of_conj_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_self_eq_one_of_conj_eq_inv

#check TopComb.isTorus_circleSubgroup
/-- info: 'TopComb.isTorus_circleSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTorus_circleSubgroup

#check TopComb.mem_normalizer_of_isCompact
/-- info: 'TopComb.mem_normalizer_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_isCompact

#check TopComb.isSingularOrbit_smul
/-- info: 'TopComb.isSingularOrbit_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_smul

#check TopComb.isSingularOrbit_of_lieRank_lt
/-- info: 'TopComb.isSingularOrbit_of_lieRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_of_lieRank_lt

#check TopComb.fixedPoints_eq_singleton_of_lieRank_eq_zero
/-- info: 'TopComb.fixedPoints_eq_singleton_of_lieRank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_singleton_of_lieRank_eq_zero

#check TopComb.forall_smul_eq_of_unitQuaternion_hom
/-- info: 'TopComb.forall_smul_eq_of_unitQuaternion_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_unitQuaternion_hom

#check TopComb.forall_smul_eq_of_isSingularOrbit
/-- info: 'TopComb.forall_smul_eq_of_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_isSingularOrbit

#check TopComb.free_of_isSingularOrbit
/-- info: 'TopComb.free_of_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_of_isSingularOrbit

#check TopComb.isLocallySmooth_quotientActionKernel
/-- info: 'TopComb.isLocallySmooth_quotientActionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_quotientActionKernel

#check TopComb.map_conj_stabilizer_quotientActionKernel_le_iff
/-- info: 'TopComb.map_conj_stabilizer_quotientActionKernel_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_stabilizer_quotientActionKernel_le_iff

#check TopComb.isPrincipalOrbit_quotientActionKernel_iff
/-- info: 'TopComb.isPrincipalOrbit_quotientActionKernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_quotientActionKernel_iff

#check TopComb.isSingularOrbit_quotientActionKernel
/-- info: 'TopComb.isSingularOrbit_quotientActionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_quotientActionKernel

#check TopComb.forall_smul_eq_of_isSingularOrbit_of_kernel
/-- info: 'TopComb.forall_smul_eq_of_isSingularOrbit_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_isSingularOrbit_of_kernel

#check TopComb.Smith.RelChain.crossMap
/-- info: 'TopComb.Smith.RelChain.crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.crossMap

#check TopComb.Smith.RelChain.incl_proj_of_forall_notMem
/-- info: 'TopComb.Smith.RelChain.incl_proj_of_forall_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_proj_of_forall_notMem

#check TopComb.Smith.RelChain.crossMap_crossMap
/-- info: 'TopComb.Smith.RelChain.crossMap_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.crossMap_crossMap

#check TopComb.Smith.RelChain.boundary_crossMap
/-- info: 'TopComb.Smith.RelChain.boundary_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_crossMap

#check TopComb.Smith.cohomologyMap_homologyπ_succ_eq_zero_iff
/-- info: 'TopComb.Smith.cohomologyMap_homologyπ_succ_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_homologyπ_succ_eq_zero_iff

#check TopComb.Cech.imageCovering
/-- info: 'TopComb.Cech.imageCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.imageCovering

#check TopComb.Cech.imageCoveringVertex
/-- info: 'TopComb.Cech.imageCoveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.imageCoveringVertex

#check TopComb.Cech.nerveMapAlong
/-- info: 'TopComb.Cech.nerveMapAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveMapAlong

#check TopComb.Cech.subsingleton_cohomology_succ_of_homeomorph
/-- info: 'TopComb.Cech.subsingleton_cohomology_succ_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_succ_of_homeomorph

#check TopComb.subsingleton_cohomology_of_noncompactSpace
/-- info: 'TopComb.subsingleton_cohomology_of_noncompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_of_noncompactSpace

#check TopComb.compactSpace_of_isRatCohomologySphere
/-- info: 'TopComb.compactSpace_of_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_of_isRatCohomologySphere
