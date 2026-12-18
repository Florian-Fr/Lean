module

import TopComb.TransformationGroups.FixedSetComponents
import TopComb.Cech.FixedSetSmith
import TopComb.Cech.FixedSetCells
import TopComb.Cech.FixedSetOrientation
import TopComb.Cech.FixedSetHomologous
import TopComb.Cech.FixedSetCorollaries
import TopComb.TransformationGroups.OddOrderFixed

/-! # Axiom audit of the library: fixed sets of maps of prime period

Prints the statements on fixed sets of locally smooth actions used for Section IV.2 of Bredon's
*Introduction to Compact Transformation Groups* (Theorem IV.2.1 for finite solvable groups of odd
order and for tori, Theorem IV.2.2 and Corollaries IV.2.3–IV.2.5, with the components of fixed
sets, the Smith sequences of the one-point compactification and the orientations of fixed sets)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`); a few elementary statements use fewer of them.
Run with `lake env lean -DwarningAsError=true Audit/FixedSetsPrimePeriod.lean`. -/

#check TopComb.IsSlice.smul_mem_of_mem_fixedPoints
/-- info: 'TopComb.IsSlice.smul_mem_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.smul_mem_of_mem_fixedPoints

#check TopComb.IsSlice.isOpen_of_mem_fixedPoints
/-- info: 'TopComb.IsSlice.isOpen_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpen_of_mem_fixedPoints

#check TopComb.mem_fixedPoints_subgroup_iff_of_slice
/-- info: 'TopComb.mem_fixedPoints_subgroup_iff_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_subgroup_iff_of_slice

#check TopComb.hasLinearFixedCells_of_embedding
/-- info: 'TopComb.hasLinearFixedCells_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLinearFixedCells_of_embedding

#check TopComb.IsLocallySmooth.hasLinearFixedCells
/-- info: 'TopComb.IsLocallySmooth.hasLinearFixedCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.hasLinearFixedCells

#check TopComb.mem_fixedPoints_quotient_iff
/-- info: 'TopComb.mem_fixedPoints_quotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_quotient_iff

#check TopComb.IsLocallySmooth.hasLinearFixedCells_quotient
/-- info: 'TopComb.IsLocallySmooth.hasLinearFixedCells_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.hasLinearFixedCells_quotient

#check TopComb.HasLinearFixedCells.exists_cell
/-- info: 'TopComb.HasLinearFixedCells.exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearFixedCells.exists_cell

#check TopComb.isOpen_connectedComponent_of_forall_exists
/-- info: 'TopComb.isOpen_connectedComponent_of_forall_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_connectedComponent_of_forall_exists

#check TopComb.HasLinearFixedCells.isOpen_connectedComponent
/-- info: 'TopComb.HasLinearFixedCells.isOpen_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearFixedCells.isOpen_connectedComponent

#check TopComb.IsLocallySmooth.isOpen_connectedComponent_fixedPoints
/-- info: 'TopComb.IsLocallySmooth.isOpen_connectedComponent_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isOpen_connectedComponent_fixedPoints

#check TopComb.lowerConverges_torsionByIn
/-- info: 'TopComb.lowerConverges_torsionByIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerConverges_torsionByIn

#check TopComb.finite_torsionByIn
/-- info: 'TopComb.finite_torsionByIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torsionByIn

#check TopComb.exists_connectedComponentIn_fixedPoints_torsionByIn_eq
/-- info: 'TopComb.exists_connectedComponentIn_fixedPoints_torsionByIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_connectedComponentIn_fixedPoints_torsionByIn_eq

#check TopComb.Cech.exists_ι_fixedCohomologyDiagram_eq
/-- info: 'TopComb.Cech.exists_ι_fixedCohomologyDiagram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ι_fixedCohomologyDiagram_eq

#check TopComb.Cech.fixedPoints_preimage_subset
/-- info: 'TopComb.Cech.fixedPoints_preimage_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_preimage_subset

#check TopComb.Cech.smithCohomologyFixedConnecting_zero_ι
/-- info: 'TopComb.Cech.smithCohomologyFixedConnecting_zero_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedConnecting_zero_ι

#check TopComb.Cech.smithCohomologyFixedConnecting_inr_naturality
/-- info: 'TopComb.Cech.smithCohomologyFixedConnecting_inr_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedConnecting_inr_naturality

#check TopComb.Cech.smithChainIndex_mem
/-- info: 'TopComb.Cech.smithChainIndex_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithChainIndex_mem

#check TopComb.Cech.smithChainIndex_eq
/-- info: 'TopComb.Cech.smithChainIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithChainIndex_eq

#check TopComb.Cech.surjective_smithInclusionFst
/-- info: 'TopComb.Cech.surjective_smithInclusionFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_smithInclusionFst

#check TopComb.Cech.injective_smithConnectingInl
/-- info: 'TopComb.Cech.injective_smithConnectingInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithConnectingInl

#check TopComb.Cech.injective_smithConnectingInr
/-- info: 'TopComb.Cech.injective_smithConnectingInr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithConnectingInr

#check TopComb.Cech.injective_smithInclusionFst
/-- info: 'TopComb.Cech.injective_smithInclusionFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithInclusionFst

#check TopComb.Cech.injective_smithChain
/-- info: 'TopComb.Cech.injective_smithChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithChain

#check TopComb.Cech.smithConnectingInl_naturality
/-- info: 'TopComb.Cech.smithConnectingInl_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithConnectingInl_naturality

#check TopComb.Cech.smithConnectingInr_naturality
/-- info: 'TopComb.Cech.smithConnectingInr_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithConnectingInr_naturality

#check TopComb.Cech.smithInclusionFst_naturality
/-- info: 'TopComb.Cech.smithInclusionFst_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithInclusionFst_naturality

#check TopComb.Cech.smithChain_naturality
/-- info: 'TopComb.Cech.smithChain_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithChain_naturality

#check TopComb.Cech.bijective_smithInclusionFst_top
/-- info: 'TopComb.Cech.bijective_smithInclusionFst_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smithInclusionFst_top

#check TopComb.Cech.injective_smithChain_comp_fixedPointsCohomologyMap
/-- info: 'TopComb.Cech.injective_smithChain_comp_fixedPointsCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithChain_comp_fixedPointsCohomologyMap

#check TopComb.Cech.injective_fixedPointsCohomologyMap_of_smith
/-- info: 'TopComb.Cech.injective_fixedPointsCohomologyMap_of_smith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_fixedPointsCohomologyMap_of_smith

#check TopComb.Cech.infty_mem_fixedPoints_onePoint
/-- info: 'TopComb.Cech.infty_mem_fixedPoints_onePoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infty_mem_fixedPoints_onePoint

#check TopComb.Cech.coe_mem_fixedPoints_onePoint
/-- info: 'TopComb.Cech.coe_mem_fixedPoints_onePoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_mem_fixedPoints_onePoint

#check TopComb.Cech.isEmbedding_fixedPointsCoe
/-- info: 'TopComb.Cech.isEmbedding_fixedPointsCoe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isEmbedding_fixedPointsCoe

#check TopComb.Cech.range_fixedPointsCoe
/-- info: 'TopComb.Cech.range_fixedPointsCoe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_fixedPointsCoe

#check TopComb.Cech.fixedPointsOnePointHomeomorph_coe
/-- info: 'TopComb.Cech.fixedPointsOnePointHomeomorph_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsOnePointHomeomorph_coe

#check TopComb.Cech.fixedPointsOnePointHomeomorph_infty
/-- info: 'TopComb.Cech.fixedPointsOnePointHomeomorph_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsOnePointHomeomorph_infty

#check TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_onePointCompl
/-- info: 'TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_onePointCompl

#check TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_infty
/-- info: 'TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_fixedPointsOnePointHomeomorph_infty

#check TopComb.Cech.injective_toInftyMap_subtype
/-- info: 'TopComb.Cech.injective_toInftyMap_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_toInftyMap_subtype

#check TopComb.Cech.smul_onePointCompl_subset
/-- info: 'TopComb.Cech.smul_onePointCompl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_onePointCompl_subset

#check TopComb.Cech.injective_extendMap_fixedPoints
/-- info: 'TopComb.Cech.injective_extendMap_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_extendMap_fixedPoints

#check TopComb.Cech.IsOpenCell.isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsOpenCell.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.isLocallyEuclideanAt

#check TopComb.Cech.IsLocallyEuclidean.of_preconnectedSpace
/-- info: 'TopComb.Cech.IsLocallyEuclidean.of_preconnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.of_preconnectedSpace

#check TopComb.Cech.isLocallyEuclidean_connectedComponent
/-- info: 'TopComb.Cech.isLocallyEuclidean_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_connectedComponent

#check TopComb.Cech.collapse_toInftyMap_apply
/-- info: 'TopComb.Cech.collapse_toInftyMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.collapse_toInftyMap_apply

#check TopComb.Cech.bijective_extendMap_of_bijective_toInftyMap
/-- info: 'TopComb.Cech.bijective_extendMap_of_bijective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_extendMap_of_bijective_toInftyMap

#check TopComb.Cech.image_connectedComponent_homeomorph
/-- info: 'TopComb.Cech.image_connectedComponent_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_connectedComponent_homeomorph

#check TopComb.Cech.smul_mem_of_isClopen
/-- info: 'TopComb.Cech.smul_mem_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_mem_of_isClopen

#check TopComb.Cech.IsOpenCell.subset_and_eq_of_isClopen
/-- info: 'TopComb.Cech.IsOpenCell.subset_and_eq_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.subset_and_eq_of_isClopen

#check TopComb.Cech.range_connectedComponent_fixedPoints
/-- info: 'TopComb.Cech.range_connectedComponent_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_connectedComponent_fixedPoints

#check TopComb.Cech.exists_isOrientable_connectedComponent_fixedPoints
/-- info: 'TopComb.Cech.exists_isOrientable_connectedComponent_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOrientable_connectedComponent_fixedPoints

#check TopComb.Cech.eq_zero_of_cohomologyRestriction_eq_zero
/-- info: 'TopComb.Cech.eq_zero_of_cohomologyRestriction_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_cohomologyRestriction_eq_zero

#check TopComb.Cech.cohomologyRestriction_restrictMap_eq_zero
/-- info: 'TopComb.Cech.cohomologyRestriction_restrictMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRestriction_restrictMap_eq_zero

#check TopComb.Cech.coe_preimage_onePointCompl
/-- info: 'TopComb.Cech.coe_preimage_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_preimage_onePointCompl

#check TopComb.Cech.bijective_cohomologyMap_coe_onePointCompl
/-- info: 'TopComb.Cech.bijective_cohomologyMap_coe_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_coe_onePointCompl

#check TopComb.Cech.injective_restrictMap_compl_of_isOrientable
/-- info: 'TopComb.Cech.injective_restrictMap_compl_of_isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restrictMap_compl_of_isOrientable

#check TopComb.Cech.orbitTripleRestriction_apply
/-- info: 'TopComb.Cech.orbitTripleRestriction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleRestriction_apply

#check TopComb.Cech.exists_lt_isLocallyEuclidean_connectedComponent
/-- info: 'TopComb.Cech.exists_lt_isLocallyEuclidean_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_lt_isLocallyEuclidean_connectedComponent

#check TopComb.Cech.exists_fixedPoints_homologous_zero
/-- info: 'TopComb.Cech.exists_fixedPoints_homologous_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_fixedPoints_homologous_zero

#check TopComb.Cech.isLocallyEuclidean_zero_of_subsingleton
/-- info: 'TopComb.Cech.isLocallyEuclidean_zero_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_zero_of_subsingleton

#check TopComb.Cech.IsLocallyEuclidean.not_isOpen_singleton
/-- info: 'TopComb.Cech.IsLocallyEuclidean.not_isOpen_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.not_isOpen_singleton

#check TopComb.Cech.IsLocallyEuclidean.isOpen_connectedComponent
/-- info: 'TopComb.Cech.IsLocallyEuclidean.isOpen_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.isOpen_connectedComponent

#check TopComb.Cech.cohomologyRestriction_cohomologyRestriction_eq_zero
/-- info: 'TopComb.Cech.cohomologyRestriction_cohomologyRestriction_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRestriction_cohomologyRestriction_eq_zero

#check TopComb.Cech.eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero
/-- info: 'TopComb.Cech.eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero

#check TopComb.Cech.bijective_pointCohomologyMap
/-- info: 'TopComb.Cech.bijective_pointCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_pointCohomologyMap

#check TopComb.Cech.eq_of_ne_zero_zmod_two
/-- info: 'TopComb.Cech.eq_of_ne_zero_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_ne_zero_zmod_two

#check TopComb.Cech.mem_fixedPoints_invariant_iff
/-- info: 'TopComb.Cech.mem_fixedPoints_invariant_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_invariant_iff

#check TopComb.Cech.hasLinearFixedCells_invariant
/-- info: 'TopComb.Cech.hasLinearFixedCells_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasLinearFixedCells_invariant

#check TopComb.Cech.exists_fixedPoints_homologous_zero_connectedComponent
/-- info: 'TopComb.Cech.exists_fixedPoints_homologous_zero_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_fixedPoints_homologous_zero_connectedComponent

#check TopComb.Cech.smul_mem_connectedComponent
/-- info: 'TopComb.Cech.smul_mem_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_mem_connectedComponent

#check TopComb.Cech.fixedPoints_ne_singleton
/-- info: 'TopComb.Cech.fixedPoints_ne_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_ne_singleton

#check TopComb.Cech.not_connectedComponent_subset_fixedPoints
/-- info: 'TopComb.Cech.not_connectedComponent_subset_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_connectedComponent_subset_fixedPoints

#check TopComb.Cech.even_card_fixedPoints
/-- info: 'TopComb.Cech.even_card_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.even_card_fixedPoints

#check TopComb.Cech.subsingleton_cohomology_compl_connectedComponent
/-- info: 'TopComb.Cech.subsingleton_cohomology_compl_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_compl_connectedComponent

#check TopComb.Cech.not_exists_retraction_connectedComponent
/-- info: 'TopComb.Cech.not_exists_retraction_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_exists_retraction_connectedComponent

#check TopComb.exists_normal_index_prime
/-- info: 'TopComb.exists_normal_index_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normal_index_prime

#check TopComb.exists_isOrientable_connectedComponent_fixedPoints_of_odd_aux
/-- info: 'TopComb.exists_isOrientable_connectedComponent_fixedPoints_of_odd_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientable_connectedComponent_fixedPoints_of_odd_aux

#check TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
/-- info: 'TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_of_odd

#check TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_torus
/-- info: 'TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_torus
