module

import TopComb.TransformationGroups.LocallySmoothTube
import TopComb.TransformationGroups.LocallySmoothDifferentiable
import TopComb.TransformationGroups.LocallySmoothRestrict
import TopComb.TransformationGroups.LocallySmoothOrbitTypes
import TopComb.TransformationGroups.LocallySmoothFixed
import TopComb.TransformationGroups.StationaryFundamentalGroup

/-! # Axiom audit of the library: locally smooth actions

Prints the results of the modules `TopComb.TransformationGroups.LocallySmoothTube`,
`LocallySmoothDifferentiable`, `LocallySmoothRestrict`, `LocallySmoothOrbitTypes`,
`LocallySmoothFixed` and `StationaryFundamentalGroup` (Section IV.1, Lemma IV.5.1 and
Proposition IV.9.1 of Bredon's *Introduction to Compact Transformation Groups*: linear slices and
linear tubes, smooth and orthogonal actions are locally smooth, restriction to closed subgroups,
locally Euclidean spaces, finiteness of orbit types near compact sets, fixed sets of normalizers,
stationary points and the fundamental group) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/LocallySmooth.lean`. -/

#check TopComb.contRepMulAction
/-- info: 'TopComb.contRepMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepMulAction

#check TopComb.continuousSMul_of_contRepresentation
/-- info: 'TopComb.continuousSMul_of_contRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_of_contRepresentation

#check TopComb.ballHomeomorph
/-- info: 'TopComb.ballHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballHomeomorph

#check TopComb.coe_ballHomeomorph
/-- info: 'TopComb.coe_ballHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_ballHomeomorph

#check TopComb.coe_ballHomeomorph_map
/-- info: 'TopComb.coe_ballHomeomorph_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_ballHomeomorph_map

#check TopComb.IsLinearSlice.isSlice
/-- info: 'TopComb.IsLinearSlice.isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.isSlice

#check TopComb.compactSpace_stabilizer_of_t1
/-- info: 'TopComb.compactSpace_stabilizer_of_t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_stabilizer_of_t1

#check TopComb.isLinearSlice_of_isTube
/-- info: 'TopComb.isLinearSlice_of_isTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearSlice_of_isTube

#check TopComb.IsLinearSlice.orthogonalOp_apply_self
/-- info: 'TopComb.IsLinearSlice.orthogonalOp_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.orthogonalOp_apply_self

#check TopComb.IsLinearSlice.exists_zero
/-- info: 'TopComb.IsLinearSlice.exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.exists_zero

#check TopComb.norm_orthogonalOp_apply
/-- info: 'TopComb.norm_orthogonalOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_orthogonalOp_apply

#check TopComb.IsLinearSlice.exists_subset_nhds
/-- info: 'TopComb.IsLinearSlice.exists_subset_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.exists_subset_nhds

#check TopComb.stabilizerSMulHom
/-- info: 'TopComb.stabilizerSMulHom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerSMulHom

#check TopComb.continuous_stabilizerSMulHom
/-- info: 'TopComb.continuous_stabilizerSMulHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_stabilizerSMulHom

#check TopComb.IsLinearSlice.smul
/-- info: 'TopComb.IsLinearSlice.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.smul

#check TopComb.stabilizer_eq_of_injective
/-- info: 'TopComb.stabilizer_eq_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_injective

#check TopComb.IsSlice.comap
/-- info: 'TopComb.IsSlice.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.comap

#check TopComb.IsLinearSlice.comap
/-- info: 'TopComb.IsLinearSlice.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.comap

#check TopComb.IsSlice.map
/-- info: 'TopComb.IsSlice.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.map

#check TopComb.IsLinearSlice.map
/-- info: 'TopComb.IsLinearSlice.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.map

#check TopComb.isLocallySmooth_congr
/-- info: 'TopComb.isLocallySmooth_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_congr

#check TopComb.IsLocallySmooth.subtype
/-- info: 'TopComb.IsLocallySmooth.subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.subtype

#check TopComb.IsLinearSlice.exists_linearTube
/-- info: 'TopComb.IsLinearSlice.exists_linearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.exists_linearTube

#check TopComb.isLocallySmooth_iff_forall_exists_linearTube
/-- info: 'TopComb.isLocallySmooth_iff_forall_exists_linearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_iff_forall_exists_linearTube

#check TopComb.IsLocallySmooth.exists_fixedPoints_chart
/-- info: 'TopComb.IsLocallySmooth.exists_fixedPoints_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_fixedPoints_chart

#check TopComb.IsLocallySmooth.exists_fixedPoints_homeomorph
/-- info: 'TopComb.IsLocallySmooth.exists_fixedPoints_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_fixedPoints_homeomorph

#check TopComb.isLocallySmooth_of_contMDiffSMul
/-- info: 'TopComb.isLocallySmooth_of_contMDiffSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_of_contMDiffSMul

#check TopComb.contMDiffSMul_orthogonalMulAction
/-- info: 'TopComb.contMDiffSMul_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_orthogonalMulAction

#check TopComb.isLocallySmooth_orthogonalMulAction
/-- info: 'TopComb.isLocallySmooth_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_orthogonalMulAction

#check TopComb.isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup

#check TopComb.doubleCosetMulAction
/-- info: 'TopComb.doubleCosetMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doubleCosetMulAction

#check TopComb.doubleCosetMulAction_smul
/-- info: 'TopComb.doubleCosetMulAction_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doubleCosetMulAction_smul

#check TopComb.infToStabilizerDoubleCoset
/-- info: 'TopComb.infToStabilizerDoubleCoset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infToStabilizerDoubleCoset

#check TopComb.coe_infToStabilizerDoubleCoset
/-- info: 'TopComb.coe_infToStabilizerDoubleCoset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_infToStabilizerDoubleCoset

#check TopComb.continuous_infToStabilizerDoubleCoset
/-- info: 'TopComb.continuous_infToStabilizerDoubleCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_infToStabilizerDoubleCoset

#check TopComb.exists_isLinearSlice_doubleCoset
/-- info: 'TopComb.exists_isLinearSlice_doubleCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLinearSlice_doubleCoset

#check TopComb.exists_doubleCosetSlice
/-- info: 'TopComb.exists_doubleCosetSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_doubleCosetSlice

#check TopComb.IsLocallySmooth.subgroup
/-- info: 'TopComb.IsLocallySmooth.subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.subgroup

#check TopComb.IsLocallySmooth.exists_isOpen_homeomorph
/-- info: 'TopComb.IsLocallySmooth.exists_isOpen_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_isOpen_homeomorph

#check TopComb.stabilizer_eq_map_of_linearSlice
/-- info: 'TopComb.stabilizer_eq_map_of_linearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_map_of_linearSlice

#check TopComb.IsLinearSlice.finite_image_orbitTypeOf
/-- info: 'TopComb.IsLinearSlice.finite_image_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.finite_image_orbitTypeOf

#check TopComb.IsLocallySmooth.finite_image_orbitTypeOf
/-- info: 'TopComb.IsLocallySmooth.finite_image_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.finite_image_orbitTypeOf

#check TopComb.normalFixedSubMulAction
/-- info: 'TopComb.normalFixedSubMulAction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalFixedSubMulAction

#check TopComb.mem_normalFixedSubMulAction
/-- info: 'TopComb.mem_normalFixedSubMulAction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalFixedSubMulAction

#check TopComb.isLocallySmooth_normalFixedSubMulAction
/-- info: 'TopComb.isLocallySmooth_normalFixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_normalFixedSubMulAction

#check TopComb.isLocallySmooth_fixedSubMulAction
/-- info: 'TopComb.isLocallySmooth_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_fixedSubMulAction

#check TopComb.exists_mapOfEq_smul_eq_conj
/-- info: 'TopComb.exists_mapOfEq_smul_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mapOfEq_smul_eq_conj
