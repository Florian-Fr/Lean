module

import TopComb.TransformationGroups.SmoothActions.HalfSpaceLinearization
import TopComb.TransformationGroups.SmoothActions.BoundaryFixedPoints
import TopComb.TransformationGroups.InvolutionCylinderCohomology
import TopComb.TransformationGroups.InvolutionCylinderOrientation
import TopComb.TransformationGroups.InvolutionCylinderManifold
import TopComb.TransformationGroups.InvolutionCylinder

/-! # Axiom audit of the library: involutions on the product of a sphere and an interval

Prints the results used for Lemma VI.8.1 of Bredon's *Introduction to Compact Transformation Groups*
(p. 338) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`): fixed points of finite groups at boundary points of a
manifold, and the cohomology, the manifold structure and the orientability of the fixed set.
Run with `lake env lean -DwarningAsError=true Audit/InvolutionCylinder.lean`. -/

#check TopComb.HalfSpaceGerm
/-- info: 'TopComb.HalfSpaceGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm

#check TopComb.HalfSpaceGerm.convex_nonneg
/-- info: 'TopComb.HalfSpaceGerm.convex_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.convex_nonneg

#check TopComb.HalfSpaceGerm.uniqueDiffWithinAt
/-- info: 'TopComb.HalfSpaceGerm.uniqueDiffWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.uniqueDiffWithinAt

#check TopComb.HalfSpaceGerm.derivative
/-- info: 'TopComb.HalfSpaceGerm.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative

#check TopComb.HalfSpaceGerm.hasFDerivWithinAt
/-- info: 'TopComb.HalfSpaceGerm.hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.hasFDerivWithinAt

#check TopComb.HalfSpaceGerm.center_mem
/-- info: 'TopComb.HalfSpaceGerm.center_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.center_mem

#check TopComb.HalfSpaceGerm.tendsto
/-- info: 'TopComb.HalfSpaceGerm.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.tendsto

#check TopComb.HalfSpaceGerm.derivative_one
/-- info: 'TopComb.HalfSpaceGerm.derivative_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative_one

#check TopComb.HalfSpaceGerm.derivative_mul
/-- info: 'TopComb.HalfSpaceGerm.derivative_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative_mul

#check TopComb.HalfSpaceGerm.derivative_mul_apply
/-- info: 'TopComb.HalfSpaceGerm.derivative_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative_mul_apply

#check TopComb.HalfSpaceGerm.nonneg_apply_derivative
/-- info: 'TopComb.HalfSpaceGerm.nonneg_apply_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.nonneg_apply_derivative

#check TopComb.HalfSpaceGerm.apply_derivative
/-- info: 'TopComb.HalfSpaceGerm.apply_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.apply_derivative

#check TopComb.HalfSpaceGerm.projection
/-- info: 'TopComb.HalfSpaceGerm.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.projection

#check TopComb.HalfSpaceGerm.average
/-- info: 'TopComb.HalfSpaceGerm.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.average

#check TopComb.HalfSpaceGerm.projection_apply
/-- info: 'TopComb.HalfSpaceGerm.projection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.projection_apply

#check TopComb.HalfSpaceGerm.card_inv_smul_sum_const
/-- info: 'TopComb.HalfSpaceGerm.card_inv_smul_sum_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.card_inv_smul_sum_const

#check TopComb.HalfSpaceGerm.projection_of_forall_eq
/-- info: 'TopComb.HalfSpaceGerm.projection_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.projection_of_forall_eq

#check TopComb.HalfSpaceGerm.derivative_projection
/-- info: 'TopComb.HalfSpaceGerm.derivative_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative_projection

#check TopComb.HalfSpaceGerm.projection_projection
/-- info: 'TopComb.HalfSpaceGerm.projection_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.projection_projection

#check TopComb.HalfSpaceGerm.apply_projection
/-- info: 'TopComb.HalfSpaceGerm.apply_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.apply_projection

#check TopComb.HalfSpaceGerm.average_apply
/-- info: 'TopComb.HalfSpaceGerm.average_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.average_apply

#check TopComb.HalfSpaceGerm.average_of_forall_eq
/-- info: 'TopComb.HalfSpaceGerm.average_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.average_of_forall_eq

#check TopComb.HalfSpaceGerm.derivative_inv_comp
/-- info: 'TopComb.HalfSpaceGerm.derivative_inv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.derivative_inv_comp

#check TopComb.HalfSpaceGerm.exists_lipschitz_average
/-- info: 'TopComb.HalfSpaceGerm.exists_lipschitz_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.exists_lipschitz_average

#check TopComb.HalfSpaceGerm.exists_fixed_chart
/-- info: 'TopComb.HalfSpaceGerm.exists_fixed_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.exists_fixed_chart

#check TopComb.HalfSpaceGerm.exists_isOpenEmbedding
/-- info: 'TopComb.HalfSpaceGerm.exists_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSpaceGerm.exists_isOpenEmbedding

#check TopComb.exists_continuousLinearEquiv_apply_zero
/-- info: 'TopComb.exists_continuousLinearEquiv_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousLinearEquiv_apply_zero

#check TopComb.chartAction
/-- info: 'TopComb.chartAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartAction

#check TopComb.eventually_smul_mem_extChartAt_source
/-- info: 'TopComb.eventually_smul_mem_extChartAt_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_smul_mem_extChartAt_source

#check TopComb.halfSpaceGerm_chartAction
/-- info: 'TopComb.halfSpaceGerm_chartAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSpaceGerm_chartAction

#check TopComb.exists_fixedPoints_isOpenEmbedding
/-- info: 'TopComb.exists_fixedPoints_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_isOpenEmbedding

#check TopComb.isBoundaryPoint_iff_apply_eq_zero
/-- info: 'TopComb.isBoundaryPoint_iff_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBoundaryPoint_iff_apply_eq_zero

#check TopComb.exists_fixedPoints_chart_of_isBoundaryPoint
/-- info: 'TopComb.exists_fixedPoints_chart_of_isBoundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_chart_of_isBoundaryPoint

#check TopComb.exists_isLocallyEuclideanAt_of_isInteriorPoint
/-- info: 'TopComb.exists_isLocallyEuclideanAt_of_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_of_isInteriorPoint

#check TopComb.Cech.bijective_cohomologyRestriction_of_subsingleton
/-- info: 'TopComb.Cech.bijective_cohomologyRestriction_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyRestriction_of_subsingleton

#check TopComb.Cech.union_range_subtypeVal
/-- info: 'TopComb.Cech.union_range_subtypeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.union_range_subtypeVal

#check TopComb.Cech.endConnecting
/-- info: 'TopComb.Cech.endConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.endConnecting

#check TopComb.Cech.bijective_endConnecting
/-- info: 'TopComb.Cech.bijective_endConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_endConnecting

#check TopComb.Cech.cohomologyUnionEquiv
/-- info: 'TopComb.Cech.cohomologyUnionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyUnionEquiv

#check TopComb.Cech.subsingleton_cohomology_union_zero
/-- info: 'TopComb.Cech.subsingleton_cohomology_union_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_union_zero

#check TopComb.Cech.cylinder_cohomology_equiv
/-- info: 'TopComb.Cech.cylinder_cohomology_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinder_cohomology_equiv

#check TopComb.Cech.IsModCohomologySphere.nonempty_linearEquiv
/-- info: 'TopComb.Cech.IsModCohomologySphere.nonempty_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.nonempty_linearEquiv

#check TopComb.Cech.subsingleton_cohomology_prod_unitInterval
/-- info: 'TopComb.Cech.subsingleton_cohomology_prod_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_prod_unitInterval

#check TopComb.Cech.levelHomeomorph
/-- info: 'TopComb.Cech.levelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.levelHomeomorph

#check TopComb.Cech.subsingleton_cohomology_fixedPoints_of_card
/-- info: 'TopComb.Cech.subsingleton_cohomology_fixedPoints_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_fixedPoints_of_card

#check TopComb.Cech.subsingleton_cohomology_fixedPoints_of_isPGroup
/-- info: 'TopComb.Cech.subsingleton_cohomology_fixedPoints_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_fixedPoints_of_isPGroup

#check TopComb.Cech.fixedPoints_cylinder
/-- info: 'TopComb.Cech.fixedPoints_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_cylinder

#check TopComb.Cech.isOrientable_of_forall_two_smul
/-- info: 'TopComb.Cech.isOrientable_of_forall_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_forall_two_smul

#check TopComb.Cech.complOnePointEquiv
/-- info: 'TopComb.Cech.complOnePointEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.complOnePointEquiv

#check TopComb.Cech.isOrientable_compl_of_forall_two_smul
/-- info: 'TopComb.Cech.isOrientable_compl_of_forall_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_compl_of_forall_two_smul

#check TopComb.Cech.IsModCohomologySphere.eq_zero_of_prime_smul_eq_zero
/-- info: 'TopComb.Cech.IsModCohomologySphere.eq_zero_of_prime_smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.eq_zero_of_prime_smul_eq_zero

#check TopComb.Cech.eq_zero_of_prime_smul_eq_zero_union
/-- info: 'TopComb.Cech.eq_zero_of_prime_smul_eq_zero_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_smul_eq_zero_union

#check TopComb.Cech.isOrientable_compl_union_of_sphere
/-- info: 'TopComb.Cech.isOrientable_compl_union_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_compl_union_of_sphere

#check TopComb.IsManifoldWithBoundaryOfDim.subset_closure_isLocallyEuclideanAt
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.subset_closure_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.subset_closure_isLocallyEuclideanAt

#check TopComb.isClopen_closure_isLocallyEuclideanAt
/-- info: 'TopComb.isClopen_closure_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_closure_isLocallyEuclideanAt

#check TopComb.Cech.rankENat_cohomology_eq_add_compl
/-- info: 'TopComb.Cech.rankENat_cohomology_eq_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_eq_add_compl

#check TopComb.Cech.eq_univ_of_isClopen_of_subsingleton
/-- info: 'TopComb.Cech.eq_univ_of_isClopen_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_univ_of_isClopen_of_subsingleton

#check TopComb.Cech.isLocallyEuclidean_of_isModCohomologySphere
/-- info: 'TopComb.Cech.isLocallyEuclidean_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_of_isModCohomologySphere

#check TopComb.Cech.isManifoldWithBoundaryOfDim_of_sphere
/-- info: 'TopComb.Cech.isManifoldWithBoundaryOfDim_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isManifoldWithBoundaryOfDim_of_sphere

#check TopComb.fixedPoints_cylinder_isManifoldWithBoundary
/-- info: 'TopComb.fixedPoints_cylinder_isManifoldWithBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_cylinder_isManifoldWithBoundary

#check TopComb.involutionAction
/-- info: 'TopComb.involutionAction' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAction

#check TopComb.involution_cylinder_isManifoldWithBoundary
/-- info: 'TopComb.involution_cylinder_isManifoldWithBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involution_cylinder_isManifoldWithBoundary

#check TopComb.cylinderFunctional
/-- info: 'TopComb.cylinderFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderFunctional

#check TopComb.cylinderFunctional_ne_zero
/-- info: 'TopComb.cylinderFunctional_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderFunctional_ne_zero

#check TopComb.range_modelWithCorners_cylinder
/-- info: 'TopComb.range_modelWithCorners_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_modelWithCorners_cylinder

#check TopComb.cohomology_equiv_sphere_cylinder
/-- info: 'TopComb.cohomology_equiv_sphere_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_equiv_sphere_cylinder

#check TopComb.involution_sphere_cylinder
/-- info: 'TopComb.involution_sphere_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involution_sphere_cylinder
