module

import TopComb.TransformationGroups.LieRank
import TopComb.TransformationGroups.FixedTorusLocal
import TopComb.TransformationGroups.FixedTorusDimension
import TopComb.TransformationGroups.FixedTorusSphere

/-! # Axiom audit of the library: dimension of the fixed set of a maximal torus

Prints the results of the modules `TopComb.TransformationGroups.LieRank`,
`TopComb.TransformationGroups.FixedTorusLocal`, `TopComb.TransformationGroups.FixedTorusDimension`
and `TopComb.TransformationGroups.FixedTorusSphere` (the rank of a closed subgroup of a compact
Lie group, Theorem IV.5.3 and Corollary IV.5.4 of Bredon's *Introduction to Compact
Transformation Groups*) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FixedTorusDimension.lean`. -/

#check TopComb.lieRank
/-- info: 'TopComb.lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank

#check TopComb.coveringDim_map_subtype
/-- info: 'TopComb.coveringDim_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_map_subtype

#check TopComb.lieRank_map_subtype
/-- info: 'TopComb.lieRank_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_map_subtype

#check TopComb.metrizableSpace_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.metrizableSpace_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_of_isFiniteDimRealLieGroup

#check TopComb.coveringDim_le_of_le
/-- info: 'TopComb.coveringDim_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_le

#check TopComb.coveringDim_le_of_map_conj_le
/-- info: 'TopComb.coveringDim_le_of_map_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_map_conj_le

#check TopComb.coveringDim_map_conj
/-- info: 'TopComb.coveringDim_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_map_conj

#check TopComb.exists_coveringDim_eq_le
/-- info: 'TopComb.exists_coveringDim_eq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_eq_le

#check TopComb.bddAbove_lieRank
/-- info: 'TopComb.bddAbove_lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bddAbove_lieRank

#check TopComb.coveringDim_le_lieRank
/-- info: 'TopComb.coveringDim_le_lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_lieRank

#check TopComb.exists_isTorus_coveringDim_eq_lieRank
/-- info: 'TopComb.exists_isTorus_coveringDim_eq_lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorus_coveringDim_eq_lieRank

#check TopComb.lieRank_mono
/-- info: 'TopComb.lieRank_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_mono

#check TopComb.lieRank_map_conj
/-- info: 'TopComb.lieRank_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_map_conj

#check TopComb.exists_isMaximalTorusOf_le_of_isTorus
/-- info: 'TopComb.exists_isMaximalTorusOf_le_of_isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalTorusOf_le_of_isTorus

#check TopComb.eq_of_le_of_coveringDim_eq_of_isTorus
/-- info: 'TopComb.eq_of_le_of_coveringDim_eq_of_isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_le_of_coveringDim_eq_of_isTorus

#check TopComb.IsMaximalTorusOf.coveringDim_eq_lieRank
/-- info: 'TopComb.IsMaximalTorusOf.coveringDim_eq_lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.coveringDim_eq_lieRank

#check TopComb.isMaximalTorusOf_iff_coveringDim_eq
/-- info: 'TopComb.isMaximalTorusOf_iff_coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_iff_coveringDim_eq

#check TopComb.isMaximalTorusOf_top_iff
/-- info: 'TopComb.isMaximalTorusOf_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_top_iff

#check TopComb.coveringDim_eq_lieRank_of_isMaximalTorus
/-- info: 'TopComb.coveringDim_eq_lieRank_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_lieRank_of_isMaximalTorus

#check TopComb.isMaximalTorusOf_of_isMaximalTorus
/-- info: 'TopComb.isMaximalTorusOf_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_of_isMaximalTorus

#check TopComb.coveringDim_le_lieRank_of_isMulCommutative
/-- info: 'TopComb.coveringDim_le_lieRank_of_isMulCommutative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_lieRank_of_isMulCommutative

#check TopComb.coveringDim_quotient_add_le_of_isSlice
/-- info: 'TopComb.coveringDim_quotient_add_le_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_add_le_of_isSlice

#check TopComb.finite_range_normalizer_smul
/-- info: 'TopComb.finite_range_normalizer_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_normalizer_smul

#check TopComb.IsSlice.exists_isOpen_inter_fixedPoints_subset
/-- info: 'TopComb.IsSlice.exists_isOpen_inter_fixedPoints_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_isOpen_inter_fixedPoints_subset

#check TopComb.coveringDim_inter_fixedPoints_le
/-- info: 'TopComb.coveringDim_inter_fixedPoints_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_inter_fixedPoints_le

#check TopComb.natCast_finrank_le_coveringDim_inter
/-- info: 'TopComb.natCast_finrank_le_coveringDim_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCast_finrank_le_coveringDim_inter

#check TopComb.add_le_of_isLinearSlice
/-- info: 'TopComb.add_le_of_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_le_of_isLinearSlice

#check TopComb.finrank_orthogonalFixed_pos
/-- info: 'TopComb.finrank_orthogonalFixed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_pos

#check TopComb.stabilizer_orthogonalFixedSplit
/-- info: 'TopComb.stabilizer_orthogonalFixedSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_orthogonalFixedSplit

#check TopComb.IsPrincipalIsotropy.of_stabilizer
/-- info: 'TopComb.IsPrincipalIsotropy.of_stabilizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.of_stabilizer

#check TopComb.isPrincipalIsotropy_orthogonalFixedComplRep_iff
/-- info: 'TopComb.isPrincipalIsotropy_orthogonalFixedComplRep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_orthogonalFixedComplRep_iff

#check TopComb.finrank_orthogonalFixed_comp_subtype
/-- info: 'TopComb.finrank_orthogonalFixed_comp_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_comp_subtype

#check TopComb.orthogonalOp_inv_apply_apply
/-- info: 'TopComb.orthogonalOp_inv_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_inv_apply_apply

#check TopComb.orthogonalOp_apply_inv_apply
/-- info: 'TopComb.orthogonalOp_apply_inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_apply_inv_apply

#check TopComb.isSymmetric_orthogonalOp_add_inv
/-- info: 'TopComb.isSymmetric_orthogonalOp_add_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSymmetric_orthogonalOp_add_inv

#check TopComb.isMulCommutative_of_le
/-- info: 'TopComb.isMulCommutative_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMulCommutative_of_le

#check TopComb.exists_ne_zero_coveringDim_le_lieRank_add_one
/-- info: 'TopComb.exists_ne_zero_coveringDim_le_lieRank_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_zero_coveringDim_le_lieRank_add_one

#check TopComb.finrank_orthogonalFixed_add_le
/-- info: 'TopComb.finrank_orthogonalFixed_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_add_le

#check TopComb.coveringDim_fixedPoints_add_le
/-- info: 'TopComb.coveringDim_fixedPoints_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_fixedPoints_add_le

#check TopComb.lieRank_bot
/-- info: 'TopComb.lieRank_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_bot

#check TopComb.isLocallySmooth_quotient
/-- info: 'TopComb.isLocallySmooth_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_quotient

#check TopComb.coveringDim_quotient_bot
/-- info: 'TopComb.coveringDim_quotient_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_bot

#check TopComb.lieRank_add_lieRank_le_coveringDim_quotient
/-- info: 'TopComb.lieRank_add_lieRank_le_coveringDim_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_add_lieRank_le_coveringDim_quotient

#check TopComb.coveringDim_eq_coveringDim_ker_add_one
/-- info: 'TopComb.coveringDim_eq_coveringDim_ker_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_coveringDim_ker_add_one

#check TopComb.exists_coveringDim_le_lieRank_stabilizer_add_one
/-- info: 'TopComb.exists_coveringDim_le_lieRank_stabilizer_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_le_lieRank_stabilizer_add_one

#check TopComb.coveringDim_quotient_add_le_of_fixedPoints_eq_empty
/-- info: 'TopComb.coveringDim_quotient_add_le_of_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_add_le_of_fixedPoints_eq_empty
