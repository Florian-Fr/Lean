module

import TopComb.TransformationGroups.NearbySubgroups

/-! # Axiom audit of the library: the existence of tubes, general part

Prints the results of `TopComb/TransformationGroups/TubeExistence.lean` and
`TopComb/TransformationGroups/NearbySubgroups.lean` (Exercise I.8 and Section II.5 of Bredon's
*Introduction to Compact Transformation Groups*, for actions with a given orthogonal
representation, retraction or slice) and the averaging lemma of
`TopComb/TransformationGroups/Extension.lean`, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TubeExistence.lean`. -/

#check TopComb.exists_equivariant_extension_of_continuousMap
/-- info: 'TopComb.exists_equivariant_extension_of_continuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_continuousMap

#check TopComb.exists_equivariant_extension_of_isCompact
/-- info: 'TopComb.exists_equivariant_extension_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_isCompact

#check TopComb.isSlice_preimage_of_retraction
/-- info: 'TopComb.isSlice_preimage_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSlice_preimage_of_retraction

#check TopComb.continuousSMul_orthogonalMulAction
/-- info: 'TopComb.continuousSMul_orthogonalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_orthogonalMulAction

#check TopComb.exists_isSlice_of_orthogonal
/-- info: 'TopComb.exists_isSlice_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_of_orthogonal

#check TopComb.IsSlice.isOpen_smul
/-- info: 'TopComb.IsSlice.isOpen_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpen_smul

#check TopComb.IsSlice.map_conj_stabilizer_le
/-- info: 'TopComb.IsSlice.map_conj_stabilizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.map_conj_stabilizer_le

#check TopComb.IsSlice.exists_nhds_conj_le
/-- info: 'TopComb.IsSlice.exists_nhds_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_nhds_conj_le

#check TopComb.IsSlice.exists_isOpen_conj_le
/-- info: 'TopComb.IsSlice.exists_isOpen_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_isOpen_conj_le

#check TopComb.subconjugateNear_stabilizer_of_isSlice
/-- info: 'TopComb.subconjugateNear_stabilizer_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateNear_stabilizer_of_isSlice

#check TopComb.subconjugateNear_of_orthogonal
/-- info: 'TopComb.subconjugateNear_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateNear_of_orthogonal

#check TopComb.mem_normalizer_of_forall_conj_mem
/-- info: 'TopComb.mem_normalizer_of_forall_conj_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_forall_conj_mem

#check TopComb.mem_fixedPointsNormalizer_mk_iff
/-- info: 'TopComb.mem_fixedPointsNormalizer_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPointsNormalizer_mk_iff

#check TopComb.finite_orbitRel_fixedPointsNormalizer
/-- info: 'TopComb.finite_orbitRel_fixedPointsNormalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitRel_fixedPointsNormalizer
