module

import TopComb.TransformationGroups.OrthogonalOrbitTypes
import TopComb.TransformationGroups.PrincipalOrbit

/-! # Axiom audit of the library: orbit types of orthogonal actions and principal orbits

Prints the results of `TopComb.TransformationGroups.OrthogonalOrbitTypes` (Exercise II.2 of
Bredon's *Introduction to Compact Transformation Groups*: finitely many orbit types for orthogonal
actions and their unit spheres; linear slices on the unit sphere of an orthogonal representation)
and of `TopComb.TransformationGroups.PrincipalOrbit` (Section IV.3 and Exercise IV.1: principal,
exceptional and singular orbits, the principal orbit theorem IV.3.1 and Theorem IV.3.2) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/PrincipalOrbit.lean`. -/

#check TopComb.orbitTypeMap
/-- info: 'TopComb.orbitTypeMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeMap

#check TopComb.orbitTypeMap_mk
/-- info: 'TopComb.orbitTypeMap_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeMap_mk

#check TopComb.IsLinearIsometricAction.smul_sub_smul
/-- info: 'TopComb.IsLinearIsometricAction.smul_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.smul_sub_smul

#check TopComb.IsLinearIsometricAction.inner_smul_smul
/-- info: 'TopComb.IsLinearIsometricAction.inner_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.inner_smul_smul

#check TopComb.IsLinearIsometricAction.stabilizer_real_smul
/-- info: 'TopComb.IsLinearIsometricAction.stabilizer_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.stabilizer_real_smul

#check TopComb.IsLinearIsometricAction.subgroup
/-- info: 'TopComb.IsLinearIsometricAction.subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.subgroup

#check TopComb.stabilizer_eq_map_stabilizer_sub
/-- info: 'TopComb.stabilizer_eq_map_stabilizer_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_map_stabilizer_sub

#check TopComb.finite_image_orbitTypeOf_of_submodule
/-- info: 'TopComb.finite_image_orbitTypeOf_of_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_orbitTypeOf_of_submodule

#check TopComb.finite_range_orbitTypeOf_of_isLinearIsometricAction
/-- info: 'TopComb.finite_range_orbitTypeOf_of_isLinearIsometricAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_of_isLinearIsometricAction

#check TopComb.finite_range_orbitTypeOf_sphere
/-- info: 'TopComb.finite_range_orbitTypeOf_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_sphere

#check TopComb.subspaceIsometry
/-- info: 'TopComb.subspaceIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceIsometry

#check TopComb.subspaceRepIsometry
/-- info: 'TopComb.subspaceRepIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceRepIsometry

#check TopComb.subspaceRepIsometry_apply
/-- info: 'TopComb.subspaceRepIsometry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceRepIsometry_apply

#check TopComb.subspaceRepUnitary
/-- info: 'TopComb.subspaceRepUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceRepUnitary

#check TopComb.subspaceRepUnitary_apply
/-- info: 'TopComb.subspaceRepUnitary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceRepUnitary_apply

#check TopComb.subspaceRep
/-- info: 'TopComb.subspaceRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceRep

#check TopComb.orthogonalOp_subspaceRep
/-- info: 'TopComb.orthogonalOp_subspaceRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_subspaceRep

#check TopComb.continuous_subspaceRep
/-- info: 'TopComb.continuous_subspaceRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subspaceRep

#check TopComb.IsLinearSliceOfDim
/-- info: 'TopComb.IsLinearSliceOfDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSliceOfDim

#check TopComb.isLinearSlice_iff_exists_isLinearSliceOfDim
/-- info: 'TopComb.isLinearSlice_iff_exists_isLinearSliceOfDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearSlice_iff_exists_isLinearSliceOfDim

#check TopComb.IsLinearSliceOfDim.isLinearSlice
/-- info: 'TopComb.IsLinearSliceOfDim.isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSliceOfDim.isLinearSlice

#check TopComb.IsSlice.preimage_subMulAction
/-- info: 'TopComb.IsSlice.preimage_subMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.preimage_subMulAction

#check TopComb.sphereChart
/-- info: 'TopComb.sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChart

#check TopComb.sphereChartInv
/-- info: 'TopComb.sphereChartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChartInv

#check TopComb.inner_add_eq_one
/-- info: 'TopComb.inner_add_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_add_eq_one

#check TopComb.add_ne_zero_of_inner_eq_zero
/-- info: 'TopComb.add_ne_zero_of_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_ne_zero_of_inner_eq_zero

#check TopComb.norm_sphereChart
/-- info: 'TopComb.norm_sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereChart

#check TopComb.inner_sphereChart
/-- info: 'TopComb.inner_sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereChart

#check TopComb.inner_sphereChart_pos
/-- info: 'TopComb.inner_sphereChart_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereChart_pos

#check TopComb.sphereChart_zero
/-- info: 'TopComb.sphereChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChart_zero

#check TopComb.inner_sphereChartInv
/-- info: 'TopComb.inner_sphereChartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereChartInv

#check TopComb.sphereChartInv_self
/-- info: 'TopComb.sphereChartInv_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChartInv_self

#check TopComb.sphereChartInv_sphereChart
/-- info: 'TopComb.sphereChartInv_sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChartInv_sphereChart

#check TopComb.sphereChart_sphereChartInv
/-- info: 'TopComb.sphereChart_sphereChartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChart_sphereChartInv

#check TopComb.continuousOn_sphereChartInv
/-- info: 'TopComb.continuousOn_sphereChartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_sphereChartInv

#check TopComb.continuousOn_sphereChart
/-- info: 'TopComb.continuousOn_sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_sphereChart

#check TopComb.sphereChart_smul
/-- info: 'TopComb.sphereChart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChart_smul

#check TopComb.sphereChartInv_smul
/-- info: 'TopComb.sphereChartInv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereChartInv_smul

#check TopComb.isLinearIsometricAction_orthogonalMulAction
/-- info: 'TopComb.isLinearIsometricAction_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearIsometricAction_orthogonalMulAction

#check TopComb.orthogonalMulAction_smul_add
/-- info: 'TopComb.orthogonalMulAction_smul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalMulAction_smul_add

#check TopComb.finite_range_orbitTypeOf_orthogonalMulAction
/-- info: 'TopComb.finite_range_orbitTypeOf_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_orthogonalMulAction

#check TopComb.finite_range_orbitTypeOf_orthogonalMulAction_sphere
/-- info: 'TopComb.finite_range_orbitTypeOf_orthogonalMulAction_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_orthogonalMulAction_sphere

#check TopComb.exists_isLinearSliceOfDim_sphere
/-- info: 'TopComb.exists_isLinearSliceOfDim_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLinearSliceOfDim_sphere

#check TopComb.exists_isLinearSliceOfDim_orthogonalSphere
/-- info: 'TopComb.exists_isLinearSliceOfDim_orthogonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLinearSliceOfDim_orthogonalSphere

#check TopComb.isLocallySmooth_orthogonalSphere
/-- info: 'TopComb.isLocallySmooth_orthogonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_orthogonalSphere

#check TopComb.IsPrincipalOrbit
/-- info: 'TopComb.IsPrincipalOrbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalOrbit

#check TopComb.IsExceptionalOrbit
/-- info: 'TopComb.IsExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExceptionalOrbit

#check TopComb.IsSingularOrbit
/-- info: 'TopComb.IsSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSingularOrbit

#check TopComb.exists_map_conj_le_of_mk_eq
/-- info: 'TopComb.exists_map_conj_le_of_mk_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_conj_le_of_mk_eq

#check TopComb.orbitTypeOf_le_of_mem_isSlice
/-- info: 'TopComb.orbitTypeOf_le_of_mem_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_le_of_mem_isSlice

#check TopComb.isOpen_inter_pointsOfType
/-- info: 'TopComb.isOpen_inter_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_inter_pointsOfType

#check TopComb.exists_isPrincipalIsotropy_of_local
/-- info: 'TopComb.exists_isPrincipalIsotropy_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrincipalIsotropy_of_local

#check TopComb.LinearPrincipalOrbits
/-- info: 'TopComb.LinearPrincipalOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearPrincipalOrbits

#check TopComb.map_conj_one
/-- info: 'TopComb.map_conj_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_one

#check TopComb.map_subtype_map_conj
/-- info: 'TopComb.map_subtype_map_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_subtype_map_conj

#check TopComb.stabilizer_coe_symm
/-- info: 'TopComb.stabilizer_coe_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_coe_symm

#check TopComb.exists_eq_smul_coe_symm
/-- info: 'TopComb.exists_eq_smul_coe_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_smul_coe_symm

#check TopComb.mk_map_subtype_le_orbitTypeOf
/-- info: 'TopComb.mk_map_subtype_le_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_map_subtype_le_orbitTypeOf

#check TopComb.coe_symm_mem_pointsOfType_iff
/-- info: 'TopComb.coe_symm_mem_pointsOfType_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_symm_mem_pointsOfType_iff

#check TopComb.exists_local_of_isLinearSliceOfDim
/-- info: 'TopComb.exists_local_of_isLinearSliceOfDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_of_isLinearSliceOfDim

#check TopComb.eq_or_eq_neg_of_norm_eq_one
/-- info: 'TopComb.eq_or_eq_neg_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_neg_of_norm_eq_one

#check TopComb.map_conj_top
/-- info: 'TopComb.map_conj_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_top

#check TopComb.preconnectedSpace_sphere_quotient
/-- info: 'TopComb.preconnectedSpace_sphere_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preconnectedSpace_sphere_quotient

#check TopComb.linearPrincipalOrbits
/-- info: 'TopComb.linearPrincipalOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearPrincipalOrbits

#check TopComb.exists_isPrincipalIsotropy_of_isLocallySmooth
/-- info: 'TopComb.exists_isPrincipalIsotropy_of_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrincipalIsotropy_of_isLocallySmooth

#check TopComb.isPrincipalIsotropy_iff
/-- info: 'TopComb.isPrincipalIsotropy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_iff

#check TopComb.IsPrincipalIsotropy.map_conj
/-- info: 'TopComb.IsPrincipalIsotropy.map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.map_conj

#check TopComb.IsPrincipalIsotropy.exists_le
/-- info: 'TopComb.IsPrincipalIsotropy.exists_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.exists_le

#check TopComb.IsPrincipalIsotropy.isClosed
/-- info: 'TopComb.IsPrincipalIsotropy.isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.isClosed

#check TopComb.IsPrincipalIsotropy.mk_eq
/-- info: 'TopComb.IsPrincipalIsotropy.mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.mk_eq

#check TopComb.isPrincipalOrbit_iff_mem_pointsOfType
/-- info: 'TopComb.isPrincipalOrbit_iff_mem_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_iff_mem_pointsOfType

#check TopComb.isPrincipalOrbit_iff_eq
/-- info: 'TopComb.isPrincipalOrbit_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_iff_eq

#check TopComb.locallyConnectedSpace_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.locallyConnectedSpace_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyConnectedSpace_of_isFiniteDimRealLieGroup

#check TopComb.finiteIndex_iff_connectedComponentOfOne_le
/-- info: 'TopComb.finiteIndex_iff_connectedComponentOfOne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_iff_connectedComponentOfOne_le

#check TopComb.finiteIndex_subgroupOf_map_conj
/-- info: 'TopComb.finiteIndex_subgroupOf_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_subgroupOf_map_conj

#check TopComb.finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy
/-- info: 'TopComb.finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy

#check TopComb.isExceptionalOrbit_iff
/-- info: 'TopComb.isExceptionalOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExceptionalOrbit_iff

#check TopComb.isSingularOrbit_iff
/-- info: 'TopComb.isSingularOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_iff

#check TopComb.IsPrincipalIsotropy.trichotomy
/-- info: 'TopComb.IsPrincipalIsotropy.trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.trichotomy

#check TopComb.map_subtype_top
/-- info: 'TopComb.map_subtype_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_subtype_top

#check TopComb.subgroupOf_map_subtype_self
/-- info: 'TopComb.subgroupOf_map_subtype_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupOf_map_subtype_self

#check TopComb.finiteIndex_subgroupOf_map_subtype_iff
/-- info: 'TopComb.finiteIndex_subgroupOf_map_subtype_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_subgroupOf_map_subtype_iff

#check TopComb.exists_isPrincipalIsotropy_orthogonal
/-- info: 'TopComb.exists_isPrincipalIsotropy_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrincipalIsotropy_orthogonal

#check TopComb.smul_eq_of_isPrincipalIsotropy_of_finiteIndex
/-- info: 'TopComb.smul_eq_of_isPrincipalIsotropy_of_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_isPrincipalIsotropy_of_finiteIndex

#check TopComb.IsPrincipalIsotropy.map_subtype_of_isSlice
/-- info: 'TopComb.IsPrincipalIsotropy.map_subtype_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.map_subtype_of_isSlice

#check TopComb.isPrincipalIsotropy_map_subtype_of_isLinearSlice
/-- info: 'TopComb.isPrincipalIsotropy_map_subtype_of_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_map_subtype_of_isLinearSlice

#check TopComb.exists_isPrincipalIsotropy_le_of_isLinearSlice
/-- info: 'TopComb.exists_isPrincipalIsotropy_le_of_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrincipalIsotropy_le_of_isLinearSlice

#check TopComb.isPrincipalOrbit_coe_symm_iff
/-- info: 'TopComb.isPrincipalOrbit_coe_symm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_coe_symm_iff

#check TopComb.isExceptionalOrbit_coe_symm_iff
/-- info: 'TopComb.isExceptionalOrbit_coe_symm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExceptionalOrbit_coe_symm_iff

#check TopComb.isSingularOrbit_coe_symm_iff
/-- info: 'TopComb.isSingularOrbit_coe_symm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_coe_symm_iff

#check TopComb.isPrincipalIsotropy_slice
/-- info: 'TopComb.isPrincipalIsotropy_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_slice

#check TopComb.isPrincipalOrbit_iff_forall_smul_eq
/-- info: 'TopComb.isPrincipalOrbit_iff_forall_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_iff_forall_smul_eq

#check TopComb.univ_smul_inter_pointsOfType_stabilizer
/-- info: 'TopComb.univ_smul_inter_pointsOfType_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_smul_inter_pointsOfType_stabilizer

#check TopComb.univ_smul_inter_pointsOfType_map_subtype
/-- info: 'TopComb.univ_smul_inter_pointsOfType_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_smul_inter_pointsOfType_map_subtype

#check TopComb.IsPrincipalIsotropy.le_stabilizer_of_commute
/-- info: 'TopComb.IsPrincipalIsotropy.le_stabilizer_of_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.le_stabilizer_of_commute

#check TopComb.IsPrincipalIsotropy.eq_bot_of_commute
/-- info: 'TopComb.IsPrincipalIsotropy.eq_bot_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.eq_bot_of_commute

#check TopComb.isPrincipalIsotropy_bot_of_commute
/-- info: 'TopComb.isPrincipalIsotropy_bot_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_bot_of_commute
