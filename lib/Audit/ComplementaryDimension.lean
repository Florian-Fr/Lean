module

import TopComb.Cech.PuncturedManifold
import TopComb.TransformationGroups.ComplementaryDimensionSphere

/-! # Axiom audit of the library: the complementary dimension theorem

Prints the statements for Theorem V.2.1 of Bredon's *Introduction to Compact Transformation
Groups* (the punctured cohomology-sphere manifold, the local analysis at the fixed set, parts (a)
and (b)) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ComplementaryDimension.lean`. -/

#check TopComb.Cech.radialPush
/-- info: 'TopComb.Cech.radialPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.radialPush

#check TopComb.Cech.radialPush_zero_left
/-- info: 'TopComb.Cech.radialPush_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.radialPush_zero_left

#check TopComb.Cech.radialPush_of_one_le_norm
/-- info: 'TopComb.Cech.radialPush_of_one_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.radialPush_of_one_le_norm

#check TopComb.Cech.one_le_radialPush_coeff
/-- info: 'TopComb.Cech.one_le_radialPush_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_radialPush_coeff

#check TopComb.Cech.radialPush_ne_zero
/-- info: 'TopComb.Cech.radialPush_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.radialPush_ne_zero

#check TopComb.Cech.one_le_norm_radialPush_one
/-- info: 'TopComb.Cech.one_le_norm_radialPush_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_norm_radialPush_one

#check TopComb.Cech.continuousOn_radialPush
/-- info: 'TopComb.Cech.continuousOn_radialPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousOn_radialPush

#check TopComb.Cech.injective_of_surjective_of_linearEquiv
/-- info: 'TopComb.Cech.injective_of_surjective_of_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_of_surjective_of_linearEquiv

#check TopComb.Cech.isAcyclic_of_cohomology_rel
/-- info: 'TopComb.Cech.isAcyclic_of_cohomology_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_cohomology_rel

#check TopComb.Cech.isAcyclic_compl_ball
/-- info: 'TopComb.Cech.isAcyclic_compl_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_compl_ball

#check TopComb.Cech.IsAcyclic.of_isIso_cohomologyMap
/-- info: 'TopComb.Cech.IsAcyclic.of_isIso_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.of_isIso_cohomologyMap

#check TopComb.Cech.IsAcyclic.of_homeomorph
/-- info: 'TopComb.Cech.IsAcyclic.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.of_homeomorph

#check TopComb.Cech.pushAlong
/-- info: 'TopComb.Cech.pushAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pushAlong

#check TopComb.Cech.pushAlong_apply
/-- info: 'TopComb.Cech.pushAlong_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pushAlong_apply

#check TopComb.Cech.pushAlong_of_notMem
/-- info: 'TopComb.Cech.pushAlong_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pushAlong_of_notMem

#check TopComb.Cech.isAcyclic_compl_singleton
/-- info: 'TopComb.Cech.isAcyclic_compl_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_compl_singleton

#check TopComb.orthogonalOp_orthogonalFixedSplit_eq_iff
/-- info: 'TopComb.orthogonalOp_orthogonalFixedSplit_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_orthogonalFixedSplit_eq_iff

#check TopComb.eq_zero_of_forall_orthogonalOp_complRep_eq
/-- info: 'TopComb.eq_zero_of_forall_orthogonalOp_complRep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_forall_orthogonalOp_complRep_eq

#check TopComb.finrank_orthogonalFixed_add_finrank_orthogonal
/-- info: 'TopComb.finrank_orthogonalFixed_add_finrank_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_add_finrank_orthogonal

#check TopComb.smul_eq_iff_of_chart
/-- info: 'TopComb.smul_eq_iff_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_iff_of_chart

#check TopComb.mem_fixedPoints_iff_of_chart
/-- info: 'TopComb.mem_fixedPoints_iff_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_iff_of_chart

#check TopComb.smul_mem_of_chart
/-- info: 'TopComb.smul_mem_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_of_chart

#check TopComb.isLocallyEuclideanAt_fixedPoints_of_chart
/-- info: 'TopComb.isLocallyEuclideanAt_fixedPoints_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_fixedPoints_of_chart

#check TopComb.exists_isPrincipalIsotropy_orthogonal_of_chart
/-- info: 'TopComb.exists_isPrincipalIsotropy_orthogonal_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrincipalIsotropy_orthogonal_of_chart

#check TopComb.stabilizer_eq_of_chart
/-- info: 'TopComb.stabilizer_eq_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_chart

#check TopComb.split_fst_ne_zero_of_chart
/-- info: 'TopComb.split_fst_ne_zero_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.split_fst_ne_zero_of_chart

#check TopComb.stabilizer_inv_norm_smul
/-- info: 'TopComb.stabilizer_inv_norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_inv_norm_smul

#check TopComb.forall_exists_orthogonalOp_eq_of_chart
/-- info: 'TopComb.forall_exists_orthogonalOp_eq_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_exists_orthogonalOp_eq_of_chart

#check TopComb.orbitType_mk_eq_of_chart
/-- info: 'TopComb.orbitType_mk_eq_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_eq_of_chart

#check TopComb.mem_pointsOfType_of_chart
/-- info: 'TopComb.mem_pointsOfType_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfType_of_chart

#check TopComb.exists_notMem_fixedPoints_of_chart
/-- info: 'TopComb.exists_notMem_fixedPoints_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_notMem_fixedPoints_of_chart

#check TopComb.exists_stabilizer_eq_of_chart
/-- info: 'TopComb.exists_stabilizer_eq_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_eq_of_chart

#check TopComb.exists_homeomorph_sphere_of_transitive
/-- info: 'TopComb.exists_homeomorph_sphere_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_sphere_of_transitive

#check TopComb.exists_fixedPoints_chart_of_chartedSpace
/-- info: 'TopComb.exists_fixedPoints_chart_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_chart_of_chartedSpace

#check TopComb.exists_fixedPoints_local
/-- info: 'TopComb.exists_fixedPoints_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_local

#check TopComb.complementaryDimension_principal
/-- info: 'TopComb.complementaryDimension_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_principal

#check TopComb.Cech.IsIntCohomologySphere.eq_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsIntCohomologySphere.eq_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.eq_of_isLocallyEuclideanAt

#check TopComb.exists_isIntCohomologySphere_fixedPoints_torus
/-- info: 'TopComb.exists_isIntCohomologySphere_fixedPoints_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIntCohomologySphere_fixedPoints_torus

#check TopComb.finrank_orthogonalFixed_torus_of_chart
/-- info: 'TopComb.finrank_orthogonalFixed_torus_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_torus_of_chart

#check TopComb.mulActionOfSurjective
/-- info: 'TopComb.mulActionOfSurjective' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulActionOfSurjective

#check TopComb.mulActionOfSurjective_smul
/-- info: 'TopComb.mulActionOfSurjective_smul' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulActionOfSurjective_smul

#check TopComb.IsLocallySmooth.of_surjective
/-- info: 'TopComb.IsLocallySmooth.of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.of_surjective

#check TopComb.isClopen_setOf_isLocallyEuclideanAt
/-- info: 'TopComb.isClopen_setOf_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_setOf_isLocallyEuclideanAt

#check TopComb.finrank_orthogonalFixed_comp
/-- info: 'TopComb.finrank_orthogonalFixed_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_comp

#check TopComb.ne_neg_of_norm_eq_one
/-- info: 'TopComb.ne_neg_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_neg_of_norm_eq_one

#check TopComb.orthogonalOp_eq_or_eq_neg
/-- info: 'TopComb.orthogonalOp_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_eq_or_eq_neg

#check TopComb.orthogonalOp_mul_eq_iff
/-- info: 'TopComb.orthogonalOp_mul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mul_eq_iff

#check TopComb.normalizerSign
/-- info: 'TopComb.normalizerSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerSign

#check TopComb.normalizerSign_eq_one_iff
/-- info: 'TopComb.normalizerSign_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerSign_eq_one_iff

#check TopComb.exists_normalizer_orthogonalOp_eq_neg
/-- info: 'TopComb.exists_normalizer_orthogonalOp_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizer_orthogonalOp_eq_neg

#check TopComb.smul_eq_iff_of_mem_pointsOfType
/-- info: 'TopComb.smul_eq_iff_of_mem_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_iff_of_mem_pointsOfType

#check TopComb.isIntCohomologySphere_fixedPoints_of_forall_not_le
/-- info: 'TopComb.isIntCohomologySphere_fixedPoints_of_forall_not_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_fixedPoints_of_forall_not_le

#check TopComb.isIntCohomologySphere_fixedPoints_of_le
/-- info: 'TopComb.isIntCohomologySphere_fixedPoints_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_fixedPoints_of_le

#check TopComb.complementaryDimension_sphere
/-- info: 'TopComb.complementaryDimension_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_sphere

#check TopComb.exists_homeomorph_orbit_of_stabilizer_eq
/-- info: 'TopComb.exists_homeomorph_orbit_of_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_orbit_of_stabilizer_eq

#check TopComb.complementaryDimension_orbit
/-- info: 'TopComb.complementaryDimension_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementaryDimension_orbit
