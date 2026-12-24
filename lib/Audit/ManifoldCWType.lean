module

import TopComb.Homotopy.ManifoldCWType
import TopComb.TransformationGroups.ComplementaryDimensionSectionAcyclic
import TopComb.TransformationGroups.ComplementaryDimensionSectionBase
import TopComb.TransformationGroups.ComplementaryDimensionSectionBundle
import TopComb.TransformationGroups.ComplementaryDimensionSectionCech
import TopComb.TransformationGroups.ComplementaryDimensionSectionChart
import TopComb.TransformationGroups.ComplementaryDimensionSectionCollar
import TopComb.TransformationGroups.ComplementaryDimensionSectionContractible
import TopComb.TransformationGroups.ComplementaryDimensionSectionCorrespondence
import TopComb.TransformationGroups.ComplementaryDimensionSectionDuality
import TopComb.TransformationGroups.ComplementaryDimensionSectionExistence
import TopComb.TransformationGroups.ComplementaryDimensionSectionFixed
import TopComb.TransformationGroups.ComplementaryDimensionSectionLift
import TopComb.TransformationGroups.ComplementaryDimensionSectionModel
import TopComb.TransformationGroups.ComplementaryDimensionSectionModelSphere
import TopComb.TransformationGroups.ComplementaryDimensionSectionNonfixed
import TopComb.TransformationGroups.ComplementaryDimensionSectionNull
import TopComb.TransformationGroups.ComplementaryDimensionSectionOrbit
import TopComb.TransformationGroups.ComplementaryDimensionSectionOrientation
import TopComb.TransformationGroups.ComplementaryDimensionSectionQuotient
import TopComb.TransformationGroups.ComplementaryDimensionSectionSphere
import TopComb.TransformationGroups.ComplementaryDimensionSectionUniqueness
import TopComb.TransformationGroups.ComplementaryDimensionSectionVanKampen

/-! # Axiom audit of the library: the homotopy type of manifolds and complementary
dimension

Prints the statements for Theorem V.1.6 and Theorem V.2.1(c), (d), with the correspondence between
actions and orbit spaces, of Bredon's *Introduction to
Compact Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ManifoldCWType.lean`. -/

#check TopComb.cwType_of_comp_homotopic_id
/-- info: 'TopComb.cwType_of_comp_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_of_comp_homotopic_id

#check TopComb.cwType_sigma
/-- info: 'TopComb.cwType_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_sigma

#check TopComb.cwType_of_good_cover
/-- info: 'TopComb.cwType_of_good_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_of_good_cover

#check TopComb.cwType_of_isOpen
/-- info: 'TopComb.cwType_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_of_isOpen

#check TopComb.IsEuclideanNeighborhoodRetract.cwType
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.cwType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.cwType

#check TopComb.isEuclideanNeighborhoodRetract_of_chartedSpace
/-- info: 'TopComb.isEuclideanNeighborhoodRetract_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEuclideanNeighborhoodRetract_of_chartedSpace

#check TopComb.cwType_of_chartedSpace
/-- info: 'TopComb.cwType_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_of_chartedSpace

#check TopComb.isZero_singularHomology_restrictScalars
/-- info: 'TopComb.isZero_singularHomology_restrictScalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_restrictScalars

#check TopComb.isZero_singularHomology_int_of_prime_fields
/-- info: 'TopComb.isZero_singularHomology_int_of_prime_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_int_of_prime_fields

#check TopComb.isZero_singularHomology_int_of_fields
/-- info: 'TopComb.isZero_singularHomology_int_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_int_of_fields

#check TopComb.projective_singularChainComplex_X
/-- info: 'TopComb.projective_singularChainComplex_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_singularChainComplex_X

#check TopComb.quasiIso_singularChainComplex_of_isIso_singularHomology
/-- info: 'TopComb.quasiIso_singularChainComplex_of_isIso_singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_singularChainComplex_of_isIso_singularHomology

#check TopComb.isIso_singularMap_of_isIso_singularHomology
/-- info: 'TopComb.isIso_singularMap_of_isIso_singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularMap_of_isIso_singularHomology

#check TopComb.isIso_singularHomology_of_int
/-- info: 'TopComb.isIso_singularHomology_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomology_of_int

#check TopComb.isSingularAcyclic_of_isZero
/-- info: 'TopComb.isSingularAcyclic_of_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularAcyclic_of_isZero

#check TopComb.isSingularAcyclic_of_fields
/-- info: 'TopComb.isSingularAcyclic_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularAcyclic_of_fields

#check TopComb.fieldCohomology
/-- info: 'TopComb.fieldCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldCohomology

#check TopComb.fieldPull
/-- info: 'TopComb.fieldPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldPull

#check TopComb.fieldPull_comp
/-- info: 'TopComb.fieldPull_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldPull_comp

#check TopComb.bijective_fieldPull
/-- info: 'TopComb.bijective_fieldPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_fieldPull

#check TopComb.fieldPull_const
/-- info: 'TopComb.fieldPull_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldPull_const

#check TopComb.exists_restrict_chart_swap
/-- info: 'TopComb.exists_restrict_chart_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_restrict_chart_swap

#check TopComb.bijective_absLerayHirsch_of_fiber
/-- info: 'TopComb.bijective_absLerayHirsch_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_absLerayHirsch_of_fiber

#check TopComb.subsingleton_fieldCohomology_base
/-- info: 'TopComb.subsingleton_fieldCohomology_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_fieldCohomology_base

#check TopComb.isSingularAcyclic_base
/-- info: 'TopComb.isSingularAcyclic_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularAcyclic_base

#check TopComb.bijective_singularHomologyMap_of_restrictScalars
/-- info: 'TopComb.bijective_singularHomologyMap_of_restrictScalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularHomologyMap_of_restrictScalars

#check TopComb.fiberInclusion
/-- info: 'TopComb.fiberInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberInclusion

#check TopComb.chartFiberMap
/-- info: 'TopComb.chartFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFiberMap

#check TopComb.chartFiberMap_apply
/-- info: 'TopComb.chartFiberMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFiberMap_apply

#check TopComb.chartFiberHomeomorph
/-- info: 'TopComb.chartFiberHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFiberHomeomorph

#check TopComb.fiberInclusion_comp_chartFiberHomeomorph
/-- info: 'TopComb.fiberInclusion_comp_chartFiberHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberInclusion_comp_chartFiberHomeomorph

#check TopComb.bijective_fiber_iff_chart
/-- info: 'TopComb.bijective_fiber_iff_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_fiber_iff_chart

#check TopComb.chartFiberMap_homotopic
/-- info: 'TopComb.chartFiberMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFiberMap_homotopic

#check TopComb.bijective_singularHomologyMap_fiber
/-- info: 'TopComb.bijective_singularHomologyMap_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularHomologyMap_fiber

#check TopComb.Cech.isAcyclic_of_cohomology_rel_of_ne_zero
/-- info: 'TopComb.Cech.isAcyclic_of_cohomology_rel_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_cohomology_rel_of_ne_zero

#check TopComb.Cech.isAcyclic_compl_ball_of_ne_zero
/-- info: 'TopComb.Cech.isAcyclic_compl_ball_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_compl_ball_of_ne_zero

#check TopComb.Cech.bijective_cohomologyRestriction_of_isAcyclic
/-- info: 'TopComb.Cech.bijective_cohomologyRestriction_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyRestriction_of_isAcyclic

#check TopComb.Cech.subsingleton_cohomology_of_isAcyclic
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_isAcyclic

#check TopComb.Cech.bijective_restrictMap_union
/-- info: 'TopComb.Cech.bijective_restrictMap_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_union

#check TopComb.SplitChart
/-- info: 'TopComb.SplitChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart

#check TopComb.nonempty_splitChart
/-- info: 'TopComb.nonempty_splitChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_splitChart

#check TopComb.SplitChart.mem_fixedPoints_iff
/-- info: 'TopComb.SplitChart.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.mem_fixedPoints_iff

#check TopComb.SplitChart.norm_op
/-- info: 'TopComb.SplitChart.norm_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.norm_op

#check TopComb.SplitChart.mem_orbit_iff
/-- info: 'TopComb.SplitChart.mem_orbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.mem_orbit_iff

#check TopComb.SplitChart.orbit_eq
/-- info: 'TopComb.SplitChart.orbit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.orbit_eq

#check TopComb.SplitChart.roundBall
/-- info: 'TopComb.SplitChart.roundBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.roundBall

#check TopComb.SplitChart.isOpen_roundBall
/-- info: 'TopComb.SplitChart.isOpen_roundBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isOpen_roundBall

#check TopComb.SplitChart.exists_isOpenEmbedding_ball
/-- info: 'TopComb.SplitChart.exists_isOpenEmbedding_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.exists_isOpenEmbedding_ball

#check TopComb.collarPushOn
/-- info: 'TopComb.collarPushOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPushOn

#check TopComb.continuous_collarPushOn
/-- info: 'TopComb.continuous_collarPushOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarPushOn

#check TopComb.collarPushOn_apply
/-- info: 'TopComb.collarPushOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPushOn_apply

#check TopComb.collarPush
/-- info: 'TopComb.collarPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush

#check TopComb.collarPush_apply
/-- info: 'TopComb.collarPush_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush_apply

#check TopComb.collarPush_of_notMem
/-- info: 'TopComb.collarPush_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush_of_notMem

#check TopComb.collarPush_of_le
/-- info: 'TopComb.collarPush_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush_of_le

#check TopComb.collarPush_zero
/-- info: 'TopComb.collarPush_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush_zero

#check TopComb.collar_mem_iff
/-- info: 'TopComb.collar_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collar_mem_iff

#check TopComb.collarPush_notMem
/-- info: 'TopComb.collarPush_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPush_notMem

#check TopComb.continuous_collarPush
/-- info: 'TopComb.continuous_collarPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarPush

#check TopComb.collarPushEquiv
/-- info: 'TopComb.collarPushEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarPushEquiv

#check TopComb.Cech.isAcyclic_of_isCollar
/-- info: 'TopComb.Cech.isAcyclic_of_isCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_isCollar

#check TopComb.nonempty_chartedSpace_of_isLocallyEuclideanAt
/-- info: 'TopComb.nonempty_chartedSpace_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_chartedSpace_of_isLocallyEuclideanAt

#check TopComb.IsENR.subsingleton_singularHomology_of_cohomology
/-- info: 'TopComb.IsENR.subsingleton_singularHomology_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.subsingleton_singularHomology_of_cohomology

#check TopComb.isZero_intSingularHomology_of_isENR
/-- info: 'TopComb.isZero_intSingularHomology_of_isENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intSingularHomology_of_isENR

#check TopComb.IsManifoldWithBoundaryOfDim.contractibleSpace
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.contractibleSpace

#check TopComb.IsComplementaryAction.isAcyclic_quotient
/-- info: 'TopComb.IsComplementaryAction.isAcyclic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isAcyclic_quotient

#check TopComb.IsComplementaryAction.simplyConnectedSpace_quotient
/-- info: 'TopComb.IsComplementaryAction.simplyConnectedSpace_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.simplyConnectedSpace_quotient

#check TopComb.IsComplementaryAction.contractibleSpace_quotient
/-- info: 'TopComb.IsComplementaryAction.contractibleSpace_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.contractibleSpace_quotient

#check TopComb.isComplementaryAction_of_complementaryDimension
/-- info: 'TopComb.isComplementaryAction_of_complementaryDimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isComplementaryAction_of_complementaryDimension

#check TopComb.nonempty_quotient_homeomorph_of_equivariant
/-- info: 'TopComb.nonempty_quotient_homeomorph_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_quotient_homeomorph_of_equivariant

#check TopComb.IsComplementaryAction.exists_equivariant_homeomorph_iff
/-- info: 'TopComb.IsComplementaryAction.exists_equivariant_homeomorph_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_equivariant_homeomorph_iff

#check TopComb.complementaryDimension_simplyConnected
/-- info: 'TopComb.complementaryDimension_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_simplyConnected

#check TopComb.SplitChart.ball
/-- info: 'TopComb.SplitChart.ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.ball

#check TopComb.SplitChart.isOpen_ball
/-- info: 'TopComb.SplitChart.isOpen_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isOpen_ball

#check TopComb.SplitChart.mem_ball_iff
/-- info: 'TopComb.SplitChart.mem_ball_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.mem_ball_iff

#check TopComb.SplitChart.isAcyclic_compl_ball
/-- info: 'TopComb.SplitChart.isAcyclic_compl_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isAcyclic_compl_ball

#check TopComb.SplitChart.fixedChart
/-- info: 'TopComb.SplitChart.fixedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.fixedChart

#check TopComb.SplitChart.isOpenEmbedding_fixedChart
/-- info: 'TopComb.SplitChart.isOpenEmbedding_fixedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isOpenEmbedding_fixedChart

#check TopComb.SplitChart.isAcyclic_fixedPoints_compl_ball
/-- info: 'TopComb.SplitChart.isAcyclic_fixedPoints_compl_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isAcyclic_fixedPoints_compl_ball

#check TopComb.SplitChart.isIso_singularHomology_ball
/-- info: 'TopComb.SplitChart.isIso_singularHomology_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isIso_singularHomology_ball

#check TopComb.HasEquivariantCharts.exists_section_of_two_elements
/-- info: 'TopComb.HasEquivariantCharts.exists_section_of_two_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_section_of_two_elements

#check TopComb.exists_section_of_nonFixed
/-- info: 'TopComb.exists_section_of_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_nonFixed

#check TopComb.NonfixedSphere.exists_section_nonFixed
/-- info: 'TopComb.NonfixedSphere.exists_section_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.exists_section_nonFixed

#check TopComb.complementaryDimension_section
/-- info: 'TopComb.complementaryDimension_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_section

#check TopComb.exists_normalizerQuotientToCoset_eq_of_smul_eq
/-- info: 'TopComb.exists_normalizerQuotientToCoset_eq_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizerQuotientToCoset_eq_of_smul_eq

#check TopComb.subgroupFixedVectors
/-- info: 'TopComb.subgroupFixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupFixedVectors

#check TopComb.range_normalizerQuotient
/-- info: 'TopComb.range_normalizerQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_normalizerQuotient

#check TopComb.connectedSpace_normalizerQuotient_or
/-- info: 'TopComb.connectedSpace_normalizerQuotient_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_normalizerQuotient_or

#check TopComb.MilnorJoin.stabilizer_eq_bot
/-- info: 'TopComb.MilnorJoin.stabilizer_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.stabilizer_eq_bot

#check TopComb.HasEquivariantCharts.exists_section_of_equivariantMap
/-- info: 'TopComb.HasEquivariantCharts.exists_section_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_section_of_equivariantMap

#check TopComb.HasEquivariantCharts.exists_section_of_isZero_intSingularHomology
/-- info: 'TopComb.HasEquivariantCharts.exists_section_of_isZero_intSingularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_section_of_isZero_intSingularHomology

#check TopComb.normScale
/-- info: 'TopComb.normScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale

#check TopComb.normScale_zero_right
/-- info: 'TopComb.normScale_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale_zero_right

#check TopComb.normScale_zero_left
/-- info: 'TopComb.normScale_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale_zero_left

#check TopComb.normScale_norm
/-- info: 'TopComb.normScale_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale_norm

#check TopComb.norm_normScale
/-- info: 'TopComb.norm_normScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_normScale

#check TopComb.normScale_normScale
/-- info: 'TopComb.normScale_normScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale_normScale

#check TopComb.continuous_normScale
/-- info: 'TopComb.continuous_normScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normScale

#check TopComb.orthogonalOp_normScale
/-- info: 'TopComb.orthogonalOp_normScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_normScale

#check TopComb.orthogonalProdMulAction
/-- info: 'TopComb.orthogonalProdMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalProdMulAction

#check TopComb.isLocallySmooth_orthogonalProdMulAction
/-- info: 'TopComb.isLocallySmooth_orthogonalProdMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_orthogonalProdMulAction

#check TopComb.ComplementaryModel
/-- info: 'TopComb.ComplementaryModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel

#check TopComb.ComplementaryModel.vec
/-- info: 'TopComb.ComplementaryModel.vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec

#check TopComb.ComplementaryModel.base
/-- info: 'TopComb.ComplementaryModel.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.base

#check TopComb.ComplementaryModel.norm_vec
/-- info: 'TopComb.ComplementaryModel.norm_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.norm_vec

#check TopComb.ComplementaryModel.mk
/-- info: 'TopComb.ComplementaryModel.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.mk

#check TopComb.ComplementaryModel.vec_mk
/-- info: 'TopComb.ComplementaryModel.vec_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec_mk

#check TopComb.ComplementaryModel.base_mk
/-- info: 'TopComb.ComplementaryModel.base_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.base_mk

#check TopComb.ComplementaryModel.ext
/-- info: 'TopComb.ComplementaryModel.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.ext

#check TopComb.ComplementaryModel.vec_eq_zero_iff
/-- info: 'TopComb.ComplementaryModel.vec_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec_eq_zero_iff

#check TopComb.ComplementaryModel.vec_smul
/-- info: 'TopComb.ComplementaryModel.vec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec_smul

#check TopComb.ComplementaryModel.base_smul
/-- info: 'TopComb.ComplementaryModel.base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.base_smul

#check TopComb.ComplementaryModel.continuous_vec
/-- info: 'TopComb.ComplementaryModel.continuous_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.continuous_vec

#check TopComb.ComplementaryModel.continuous_base
/-- info: 'TopComb.ComplementaryModel.continuous_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.continuous_base

#check TopComb.ComplementaryModel.continuous_mk
/-- info: 'TopComb.ComplementaryModel.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.continuous_mk

#check TopComb.ComplementaryModel.compactSpace
/-- info: 'TopComb.ComplementaryModel.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.compactSpace

#check TopComb.ComplementaryModel.continuousSMul
/-- info: 'TopComb.ComplementaryModel.continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.continuousSMul

#check TopComb.ComplementaryModel.chartSource
/-- info: 'TopComb.ComplementaryModel.chartSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.chartSource

#check TopComb.ComplementaryModel.chartTarget
/-- info: 'TopComb.ComplementaryModel.chartTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.chartTarget

#check TopComb.ComplementaryModel.isOpen_chartSource
/-- info: 'TopComb.ComplementaryModel.isOpen_chartSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isOpen_chartSource

#check TopComb.ComplementaryModel.isOpen_chartTarget
/-- info: 'TopComb.ComplementaryModel.isOpen_chartTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isOpen_chartTarget

#check TopComb.ComplementaryModel.chartHomeomorph
/-- info: 'TopComb.ComplementaryModel.chartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.chartHomeomorph

#check TopComb.ComplementaryModel.chartHomeomorph_smul
/-- info: 'TopComb.ComplementaryModel.chartHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.chartHomeomorph_smul

#check TopComb.ComplementaryModel.HasBoundaryCharts
/-- info: 'TopComb.ComplementaryModel.HasBoundaryCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.HasBoundaryCharts

#check TopComb.ComplementaryModel.hasBoundaryCharts_of_isManifoldWithBoundaryOfDim
/-- info: 'TopComb.ComplementaryModel.hasBoundaryCharts_of_isManifoldWithBoundaryOfDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.hasBoundaryCharts_of_isManifoldWithBoundaryOfDim

#check TopComb.ComplementaryModel.isLocallySmooth
/-- info: 'TopComb.ComplementaryModel.isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isLocallySmooth

#check TopComb.ComplementaryModel.isLocallyEuclideanAt
/-- info: 'TopComb.ComplementaryModel.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isLocallyEuclideanAt

#check TopComb.ComplementaryModel.exists_smul_eq
/-- info: 'TopComb.ComplementaryModel.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.exists_smul_eq

#check TopComb.ComplementaryModel.mem_fixedPoints_iff
/-- info: 'TopComb.ComplementaryModel.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.mem_fixedPoints_iff

#check TopComb.ComplementaryModel.fixedPointsHomeomorph
/-- info: 'TopComb.ComplementaryModel.fixedPointsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.fixedPointsHomeomorph

#check TopComb.ComplementaryModel.exists_orbit_homeomorph
/-- info: 'TopComb.ComplementaryModel.exists_orbit_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.exists_orbit_homeomorph

#check TopComb.ComplementaryModel.exists_quotientHomeomorph
/-- info: 'TopComb.ComplementaryModel.exists_quotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.exists_quotientHomeomorph

#check TopComb.segment_ne_norm_smul
/-- info: 'TopComb.segment_ne_norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segment_ne_norm_smul

#check TopComb.normScale_ne_norm_smul
/-- info: 'TopComb.normScale_ne_norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normScale_ne_norm_smul

#check TopComb.ComplementaryModel.offRay
/-- info: 'TopComb.ComplementaryModel.offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.offRay

#check TopComb.ComplementaryModel.isOpen_offRay
/-- info: 'TopComb.ComplementaryModel.isOpen_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isOpen_offRay

#check TopComb.ComplementaryModel.mem_offRay
/-- info: 'TopComb.ComplementaryModel.mem_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.mem_offRay

#check TopComb.ComplementaryModel.mk_mem_offRay
/-- info: 'TopComb.ComplementaryModel.mk_mem_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.mk_mem_offRay

#check TopComb.ComplementaryModel.vec_ne_zero_of_mem_offRay
/-- info: 'TopComb.ComplementaryModel.vec_ne_zero_of_mem_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec_ne_zero_of_mem_offRay

#check TopComb.ComplementaryModel.pos_of_mem_offRay
/-- info: 'TopComb.ComplementaryModel.pos_of_mem_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.pos_of_mem_offRay

#check TopComb.ComplementaryModel.continuous_neg_smul
/-- info: 'TopComb.ComplementaryModel.continuous_neg_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.continuous_neg_smul

#check TopComb.ComplementaryModel.neg_smul_ne
/-- info: 'TopComb.ComplementaryModel.neg_smul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.neg_smul_ne

#check TopComb.ComplementaryModel.norm_neg_smul_eq
/-- info: 'TopComb.ComplementaryModel.norm_neg_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.norm_neg_smul_eq

#check TopComb.ComplementaryModel.pos_of_notMem
/-- info: 'TopComb.ComplementaryModel.pos_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.pos_of_notMem

#check TopComb.ComplementaryModel.offRayProj
/-- info: 'TopComb.ComplementaryModel.offRayProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.offRayProj

#check TopComb.ComplementaryModel.offRaySection
/-- info: 'TopComb.ComplementaryModel.offRaySection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.offRaySection

#check TopComb.ComplementaryModel.vec_offRaySection
/-- info: 'TopComb.ComplementaryModel.vec_offRaySection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.vec_offRaySection

#check TopComb.ComplementaryModel.base_offRaySection
/-- info: 'TopComb.ComplementaryModel.base_offRaySection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.base_offRaySection

#check TopComb.ComplementaryModel.homotopic_offRaySection
/-- info: 'TopComb.ComplementaryModel.homotopic_offRaySection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.homotopic_offRaySection

#check TopComb.ComplementaryModel.offRayEquiv
/-- info: 'TopComb.ComplementaryModel.offRayEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.offRayEquiv

#check TopComb.ComplementaryModel.nonempty_homeomorph_compl_offRay
/-- info: 'TopComb.ComplementaryModel.nonempty_homeomorph_compl_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.nonempty_homeomorph_compl_offRay

#check TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryFunction
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryFunction

#check TopComb.IsManifoldWithBoundaryOfDim.exists_isCollar
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_isCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_isCollar

#check TopComb.ComplementaryModel.nonempty_offRay_homotopyEquiv
/-- info: 'TopComb.ComplementaryModel.nonempty_offRay_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.nonempty_offRay_homotopyEquiv

#check TopComb.ComplementaryModel.isIntCohomologySphere
/-- info: 'TopComb.ComplementaryModel.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isIntCohomologySphere

#check TopComb.ComplementaryModel.isLocallyEuclideanAt_fixedPoints
/-- info: 'TopComb.ComplementaryModel.isLocallyEuclideanAt_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isLocallyEuclideanAt_fixedPoints

#check TopComb.ComplementaryModel.isComplementaryAction
/-- info: 'TopComb.ComplementaryModel.isComplementaryAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isComplementaryAction

#check TopComb.exists_isComplementaryAction
/-- info: 'TopComb.exists_isComplementaryAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isComplementaryAction

#check TopComb.isClosed_fixedPoints_of_continuousSMul
/-- info: 'TopComb.isClosed_fixedPoints_of_continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints_of_continuousSMul

#check TopComb.NonfixedSphere
/-- info: 'TopComb.NonfixedSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere

#check TopComb.nonempty_halfRadiusSphere
/-- info: 'TopComb.nonempty_halfRadiusSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_halfRadiusSphere

#check TopComb.nonfixedSphere_of_complementaryDimension
/-- info: 'TopComb.nonfixedSphere_of_complementaryDimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonfixedSphere_of_complementaryDimension

#check TopComb.isOpen_nonFixed
/-- info: 'TopComb.isOpen_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_nonFixed

#check TopComb.locallyPathConnectedSpace_nonFixed_quotient
/-- info: 'TopComb.locallyPathConnectedSpace_nonFixed_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_nonFixed_quotient

#check TopComb.NonfixedSphere.exists_localTrivialization
/-- info: 'TopComb.NonfixedSphere.exists_localTrivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.exists_localTrivialization

#check TopComb.NonfixedSphere.nonempty_nonFixed
/-- info: 'TopComb.NonfixedSphere.nonempty_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.nonempty_nonFixed

#check TopComb.NonfixedSphere.pathConnectedSpace_quotient
/-- info: 'TopComb.NonfixedSphere.pathConnectedSpace_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.pathConnectedSpace_quotient

#check TopComb.NonfixedSphere.isSingularAcyclic_quotient
/-- info: 'TopComb.NonfixedSphere.isSingularAcyclic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.isSingularAcyclic_quotient

#check TopComb.intSingularHomology
/-- info: 'TopComb.intSingularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intSingularHomology

#check TopComb.intSingularHomologyMap
/-- info: 'TopComb.intSingularHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intSingularHomologyMap

#check TopComb.isIso_intSingularHomologyMap_of_isZero
/-- info: 'TopComb.isIso_intSingularHomologyMap_of_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_intSingularHomologyMap_of_isZero

#check TopComb.isZero_intSingularHomology_of_homotopyEquiv
/-- info: 'TopComb.isZero_intSingularHomology_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intSingularHomology_of_homotopyEquiv

#check TopComb.isZero_intSingularHomology_of_contractibleSpace
/-- info: 'TopComb.isZero_intSingularHomology_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intSingularHomology_of_contractibleSpace

#check TopComb.isIso_singularHomology_of_acyclic_cover
/-- info: 'TopComb.isIso_singularHomology_of_acyclic_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomology_of_acyclic_cover

#check TopComb.trivialGSpace
/-- info: 'TopComb.trivialGSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialGSpace

#check TopComb.trivialGMap
/-- info: 'TopComb.trivialGMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialGMap

#check TopComb.exists_homotopyEquiv_of_isGHomotopyEquiv
/-- info: 'TopComb.exists_homotopyEquiv_of_isGHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isGHomotopyEquiv

#check TopComb.mapCone
/-- info: 'TopComb.mapCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapCone

#check TopComb.mapConePart
/-- info: 'TopComb.mapConePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConePart

#check TopComb.isOpen_mapConePart
/-- info: 'TopComb.isOpen_mapConePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_mapConePart

#check TopComb.exists_homotopyEquiv_lower
/-- info: 'TopComb.exists_homotopyEquiv_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_lower

#check TopComb.contractibleSpace_upper
/-- info: 'TopComb.contractibleSpace_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_upper

#check TopComb.nonempty_homotopyEquiv_middle
/-- info: 'TopComb.nonempty_homotopyEquiv_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_middle

#check TopComb.nullhomotopic_of_isZero_singularHomology
/-- info: 'TopComb.nullhomotopic_of_isZero_singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_of_isZero_singularHomology

#check TopComb.PuncturedRoundBall
/-- info: 'TopComb.PuncturedRoundBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedRoundBall

#check TopComb.HalfRadiusSphere
/-- info: 'TopComb.HalfRadiusSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfRadiusSphere

#check TopComb.radialFactor
/-- info: 'TopComb.radialFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialFactor

#check TopComb.radialFactor_pos
/-- info: 'TopComb.radialFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialFactor_pos

#check TopComb.norm_radialFactor_smul
/-- info: 'TopComb.norm_radialFactor_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialFactor_smul

#check TopComb.radial_mem
/-- info: 'TopComb.radial_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radial_mem

#check TopComb.halfRadiusSphereInclusion
/-- info: 'TopComb.halfRadiusSphereInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfRadiusSphereInclusion

#check TopComb.continuous_radialFactor
/-- info: 'TopComb.continuous_radialFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialFactor

#check TopComb.halfRadiusSphereRetraction
/-- info: 'TopComb.halfRadiusSphereRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfRadiusSphereRetraction

#check TopComb.puncturedRoundBallEquiv
/-- info: 'TopComb.puncturedRoundBallEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.puncturedRoundBallEquiv

#check TopComb.nonFixedProj
/-- info: 'TopComb.nonFixedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonFixedProj

#check TopComb.SplitChart.mem_nonFixed_iff
/-- info: 'TopComb.SplitChart.mem_nonFixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.mem_nonFixed_iff

#check TopComb.SplitChart.orbitMap
/-- info: 'TopComb.SplitChart.orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.orbitMap

#check TopComb.SplitChart.puncturedBallHomeomorph
/-- info: 'TopComb.SplitChart.puncturedBallHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.puncturedBallHomeomorph

#check TopComb.SplitChart.puncturedBallHomeomorph_apply
/-- info: 'TopComb.SplitChart.puncturedBallHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.puncturedBallHomeomorph_apply

#check TopComb.SplitChart.complHomeomorph
/-- info: 'TopComb.SplitChart.complHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.complHomeomorph

#check TopComb.SplitChart.complHomeomorph_apply
/-- info: 'TopComb.SplitChart.complHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.complHomeomorph_apply

#check TopComb.SplitChart.exists_fiber_homeomorph
/-- info: 'TopComb.SplitChart.exists_fiber_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.exists_fiber_homeomorph

#check TopComb.SplitChart.isIso_singularHomology_fiber
/-- info: 'TopComb.SplitChart.isIso_singularHomology_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isIso_singularHomology_fiber

#check TopComb.involutionAct
/-- info: 'TopComb.involutionAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAct

#check TopComb.involutionAct_zero
/-- info: 'TopComb.involutionAct_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAct_zero

#check TopComb.involutionAct_one
/-- info: 'TopComb.involutionAct_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAct_one

#check TopComb.involutionAct_add
/-- info: 'TopComb.involutionAct_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAct_add

#check TopComb.involutionAct_injective
/-- info: 'TopComb.involutionAct_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAct_injective

#check TopComb.exists_section_of_trivialDoubleCoversOn
/-- info: 'TopComb.exists_section_of_trivialDoubleCoversOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_trivialDoubleCoversOn

#check TopComb.nonempty_homologicalOrientation_of_cohomology_one
/-- info: 'TopComb.nonempty_homologicalOrientation_of_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologicalOrientation_of_cohomology_one

#check TopComb.nonempty_homologicalOrientation_of_isIntCohomologySphere
/-- info: 'TopComb.nonempty_homologicalOrientation_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologicalOrientation_of_isIntCohomologySphere

#check TopComb.halfLineProdHomeomorph
/-- info: 'TopComb.halfLineProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfLineProdHomeomorph

#check TopComb.halfLineProdHomeomorph_apply_zero
/-- info: 'TopComb.halfLineProdHomeomorph_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfLineProdHomeomorph_apply_zero

#check TopComb.isLocallyEuclideanAt_halfLineProd
/-- info: 'TopComb.isLocallyEuclideanAt_halfLineProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_halfLineProd

#check TopComb.fixedOrbits
/-- info: 'TopComb.fixedOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbits

#check TopComb.mk_mem_fixedOrbits_iff
/-- info: 'TopComb.mk_mem_fixedOrbits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_fixedOrbits_iff

#check TopComb.SplitChart.halfChart
/-- info: 'TopComb.SplitChart.halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.halfChart

#check TopComb.SplitChart.mk_eq_halfChart
/-- info: 'TopComb.SplitChart.mk_eq_halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.mk_eq_halfChart

#check TopComb.SplitChart.halfChart_mem_iff
/-- info: 'TopComb.SplitChart.halfChart_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.halfChart_mem_iff

#check TopComb.SplitChart.injective_halfChart
/-- info: 'TopComb.SplitChart.injective_halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.injective_halfChart

#check TopComb.SplitChart.halfChart_zero
/-- info: 'TopComb.SplitChart.halfChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.halfChart_zero

#check TopComb.SplitChart.isOpenEmbedding_halfChart
/-- info: 'TopComb.SplitChart.isOpenEmbedding_halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplitChart.isOpenEmbedding_halfChart

#check TopComb.mk_mem_compl_fixedOrbits_iff
/-- info: 'TopComb.mk_mem_compl_fixedOrbits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_compl_fixedOrbits_iff

#check TopComb.isClosed_fixedOrbits
/-- info: 'TopComb.isClosed_fixedOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedOrbits

#check TopComb.nonFixedQuotientHomeomorph
/-- info: 'TopComb.nonFixedQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonFixedQuotientHomeomorph

#check TopComb.NonfixedSphere.isLocallyEuclideanAt_mk
/-- info: 'TopComb.NonfixedSphere.isLocallyEuclideanAt_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.isLocallyEuclideanAt_mk

#check TopComb.NonfixedSphere.isManifoldWithBoundaryOfDim_and_boundary
/-- info: 'TopComb.NonfixedSphere.isManifoldWithBoundaryOfDim_and_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.isManifoldWithBoundaryOfDim_and_boundary

#check TopComb.NonfixedSphere.exists_isCollar
/-- info: 'TopComb.NonfixedSphere.exists_isCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.exists_isCollar

#check TopComb.NonfixedSphere.nonempty_chartedSpace_nonFixed_quotient
/-- info: 'TopComb.NonfixedSphere.nonempty_chartedSpace_nonFixed_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.nonempty_chartedSpace_nonFixed_quotient

#check TopComb.NonfixedSphere.isAcyclic_nonFixed_quotient
/-- info: 'TopComb.NonfixedSphere.isAcyclic_nonFixed_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.isAcyclic_nonFixed_quotient

#check TopComb.NonfixedSphere.isAcyclic_orbitSpace
/-- info: 'TopComb.NonfixedSphere.isAcyclic_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonfixedSphere.isAcyclic_orbitSpace

#check TopComb.complementaryDimension_orbitSpace
/-- info: 'TopComb.complementaryDimension_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_orbitSpace

#check TopComb.Cech.IsAcyclic.surjective_cohomologyRestriction
/-- info: 'TopComb.Cech.IsAcyclic.surjective_cohomologyRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.surjective_cohomologyRestriction

#check TopComb.Cech.IsAcyclic.nonempty_zeroEquiv
/-- info: 'TopComb.Cech.IsAcyclic.nonempty_zeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.nonempty_zeroEquiv

#check TopComb.nonempty_homologicalOrientation_of_isAcyclic
/-- info: 'TopComb.nonempty_homologicalOrientation_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologicalOrientation_of_isAcyclic

#check TopComb.isZero_singularHomology_intCoeff
/-- info: 'TopComb.isZero_singularHomology_intCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_intCoeff

#check TopComb.Cech.isIntCohomologySphere_of_isAcyclic_of_compl
/-- info: 'TopComb.Cech.isIntCohomologySphere_of_isAcyclic_of_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_of_isAcyclic_of_compl

#check TopComb.IsManifoldWithBoundaryOfDim.secondCountableTopology
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.secondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.secondCountableTopology

#check TopComb.IsManifoldWithBoundaryOfDim.pathConnectedSpace
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.pathConnectedSpace

#check TopComb.IsManifoldWithBoundaryOfDim.isZero_intSingularHomology
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.isZero_intSingularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.isZero_intSingularHomology

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_manifoldBoundary
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_manifoldBoundary

#check TopComb.exists_equivariant_of_sections
/-- info: 'TopComb.exists_equivariant_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_of_sections

#check TopComb.exists_homeomorph_of_sections
/-- info: 'TopComb.exists_homeomorph_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_sections

#check TopComb.vectorStabilizer
/-- info: 'TopComb.vectorStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vectorStabilizer

#check TopComb.mem_vectorStabilizer
/-- info: 'TopComb.mem_vectorStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_vectorStabilizer

#check TopComb.IsComplementaryAction
/-- info: 'TopComb.IsComplementaryAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction

#check TopComb.IsComplementaryAction.exists_notMem_fixedPoints
/-- info: 'TopComb.IsComplementaryAction.exists_notMem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_notMem_fixedPoints

#check TopComb.IsComplementaryAction.exists_smul_stabilizer_eq
/-- info: 'TopComb.IsComplementaryAction.exists_smul_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_smul_stabilizer_eq

#check TopComb.IsComplementaryAction.isPrincipalIsotropy
/-- info: 'TopComb.IsComplementaryAction.isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isPrincipalIsotropy

#check TopComb.IsComplementaryAction.coveringDim_quotient_vectorStabilizer
/-- info: 'TopComb.IsComplementaryAction.coveringDim_quotient_vectorStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.coveringDim_quotient_vectorStabilizer

#check TopComb.IsComplementaryAction.nonfixedSphere
/-- info: 'TopComb.IsComplementaryAction.nonfixedSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.nonfixedSphere

#check TopComb.IsComplementaryAction.exists_section
/-- info: 'TopComb.IsComplementaryAction.exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_section

#check TopComb.IsComplementaryAction.isManifoldWithBoundaryOfDim_and_boundary
/-- info: 'TopComb.IsComplementaryAction.isManifoldWithBoundaryOfDim_and_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isManifoldWithBoundaryOfDim_and_boundary

#check TopComb.IsComplementaryAction.exists_homeomorph
/-- info: 'TopComb.IsComplementaryAction.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_homeomorph

#check TopComb.fundamentalGroup_map_eq_one_of_homotopic
/-- info: 'TopComb.fundamentalGroup_map_eq_one_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalGroup_map_eq_one_of_homotopic

#check TopComb.isSimplyConnected_union_of_homotopic
/-- info: 'TopComb.isSimplyConnected_union_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplyConnected_union_of_homotopic

#check TopComb.ComplementaryModel.joinedIn_offRay
/-- info: 'TopComb.ComplementaryModel.joinedIn_offRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.joinedIn_offRay

#check TopComb.ComplementaryModel.overCollar
/-- info: 'TopComb.ComplementaryModel.overCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.overCollar

#check TopComb.ComplementaryModel.collar_eq_zero_iff
/-- info: 'TopComb.ComplementaryModel.collar_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.collar_eq_zero_iff

#check TopComb.ComplementaryModel.mem_overCollar_of_eq_zero
/-- info: 'TopComb.ComplementaryModel.mem_overCollar_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.mem_overCollar_of_eq_zero

#check TopComb.ComplementaryModel.isOpen_overCollar
/-- info: 'TopComb.ComplementaryModel.isOpen_overCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isOpen_overCollar

#check TopComb.ComplementaryModel.collarCoord
/-- info: 'TopComb.ComplementaryModel.collarCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.collarCoord

#check TopComb.ComplementaryModel.apply_collarCoord
/-- info: 'TopComb.ComplementaryModel.apply_collarCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.apply_collarCoord

#check TopComb.ComplementaryModel.norm_zero_eq
/-- info: 'TopComb.ComplementaryModel.norm_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.norm_zero_eq

#check TopComb.ComplementaryModel.collarZero
/-- info: 'TopComb.ComplementaryModel.collarZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.collarZero

#check TopComb.ComplementaryModel.homotopic_collarZero
/-- info: 'TopComb.ComplementaryModel.homotopic_collarZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.homotopic_collarZero

#check TopComb.ComplementaryModel.isPathConnected_overCollar
/-- info: 'TopComb.ComplementaryModel.isPathConnected_overCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isPathConnected_overCollar

#check TopComb.ComplementaryModel.isPathConnected_offRay_inter_overCollar
/-- info: 'TopComb.ComplementaryModel.isPathConnected_offRay_inter_overCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isPathConnected_offRay_inter_overCollar

#check TopComb.ComplementaryModel.isSimplyConnected_offRay_union_overCollar
/-- info: 'TopComb.ComplementaryModel.isSimplyConnected_offRay_union_overCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.isSimplyConnected_offRay_union_overCollar

#check TopComb.ComplementaryModel.simplyConnectedSpace
/-- info: 'TopComb.ComplementaryModel.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementaryModel.simplyConnectedSpace

#check TopComb.IsComplementaryAction.isIntCohomologySphere_fixedPoints
/-- info: 'TopComb.IsComplementaryAction.isIntCohomologySphere_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isIntCohomologySphere_fixedPoints

#check TopComb.IsComplementaryAction.pathConnectedSpace_manifoldBoundary
/-- info: 'TopComb.IsComplementaryAction.pathConnectedSpace_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.pathConnectedSpace_manifoldBoundary

#check TopComb.IsComplementaryAction.exists_orthogonalOp_eq
/-- info: 'TopComb.IsComplementaryAction.exists_orthogonalOp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_orthogonalOp_eq

#check TopComb.IsComplementaryAction.simplyConnectedSpace
/-- info: 'TopComb.IsComplementaryAction.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.simplyConnectedSpace
