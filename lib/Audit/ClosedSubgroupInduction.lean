module

import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.SliceRestrict

/-! # Axiom audit of the library: induction over closed subgroups and restricted slices

Prints the results of `TopComb.TransformationGroups.ClosedSubgroupInduction` (closed subgroups of
compact Lie groups, the descending chain condition, the induction principles over closed subgroups
and over compact Lie groups, and the slice theorem for `IsFiniteDimRealLieGroup`) and of
`TopComb.TransformationGroups.SliceRestrict` (shrinking slices, the part of a slice over a set of
the orbit space, and twisted products with a trivial factor), used for Sections II.6 and II.7 of
Bredon's *Introduction to Compact Transformation Groups*, and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ClosedSubgroupInduction.lean`. -/

#check TopComb.isFiniteDimRealLieGroup_subgroup_of_isClosed
/-- info: 'TopComb.isFiniteDimRealLieGroup_subgroup_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_subgroup_of_isClosed

#check TopComb.wellFounded_isClosed_lt
/-- info: 'TopComb.wellFounded_isClosed_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wellFounded_isClosed_lt

#check TopComb.closedSubgroup_induction
/-- info: 'TopComb.closedSubgroup_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedSubgroup_induction

#check TopComb.compactLieGroup_induction
/-- info: 'TopComb.compactLieGroup_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactLieGroup_induction

#check TopComb.exists_isSlice_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.exists_isSlice_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_of_isFiniteDimRealLieGroup

#check TopComb.exists_isTube_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.exists_isTube_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTube_of_isFiniteDimRealLieGroup

#check TopComb.exists_isSlice_of_isClosed_subgroup
/-- info: 'TopComb.exists_isSlice_of_isClosed_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_of_isClosed_subgroup

#check TopComb.isClosed_stabilizer_of_continuousSMul
/-- info: 'TopComb.isClosed_stabilizer_of_continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_stabilizer_of_continuousSMul

#check TopComb.compactSpace_stabilizer
/-- info: 'TopComb.compactSpace_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_stabilizer

#check TopComb.isFiniteDimRealLieGroup_stabilizer
/-- info: 'TopComb.isFiniteDimRealLieGroup_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_stabilizer

#check TopComb.stabilizer_ne_top_iff
/-- info: 'TopComb.stabilizer_ne_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_ne_top_iff

#check TopComb.map_subtype_stabilizer
/-- info: 'TopComb.map_subtype_stabilizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_subtype_stabilizer

#check TopComb.mem_sliceOver
/-- info: 'TopComb.mem_sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sliceOver

#check TopComb.univ_smul_sliceOver
/-- info: 'TopComb.univ_smul_sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_smul_sliceOver

#check TopComb.image_val_preimage_val
/-- info: 'TopComb.image_val_preimage_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_val_preimage_val

#check TopComb.IsSlice.inter_isOpen
/-- info: 'TopComb.IsSlice.inter_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.inter_isOpen

#check TopComb.IsSlice.inter_preimage
/-- info: 'TopComb.IsSlice.inter_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.inter_preimage

#check TopComb.IsSlice.exists_subset_nhds
/-- info: 'TopComb.IsSlice.exists_subset_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_subset_nhds

#check TopComb.IsSlice.isOpen_image_quotient_mk
/-- info: 'TopComb.IsSlice.isOpen_image_quotient_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpen_image_quotient_mk

#check TopComb.IsSlice.exists_section_of_sliceOver
/-- info: 'TopComb.IsSlice.exists_section_of_sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_section_of_sliceOver

#check TopComb.IsSlice.isEmbedding_twistedSMul_sliceOver
/-- info: 'TopComb.IsSlice.isEmbedding_twistedSMul_sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isEmbedding_twistedSMul_sliceOver

#check TopComb.IsSlice.twistedSliceOverHomeomorph
/-- info: 'TopComb.IsSlice.twistedSliceOverHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.twistedSliceOverHomeomorph

#check TopComb.IsSlice.coe_twistedSliceOverHomeomorph
/-- info: 'TopComb.IsSlice.coe_twistedSliceOverHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.coe_twistedSliceOverHomeomorph

#check TopComb.IsSlice.twistedSliceOverHomeomorph_smul
/-- info: 'TopComb.IsSlice.twistedSliceOverHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.twistedSliceOverHomeomorph_smul

#check TopComb.IsSlice.sliceOverOrbitHomeomorph
/-- info: 'TopComb.IsSlice.sliceOverOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.sliceOverOrbitHomeomorph

#check TopComb.IsSlice.coe_sliceOverOrbitHomeomorph_mk
/-- info: 'TopComb.IsSlice.coe_sliceOverOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.coe_sliceOverOrbitHomeomorph_mk

#check TopComb.TwistedProduct.mk_mul_symm
/-- info: 'TopComb.TwistedProduct.mk_mul_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.mk_mul_symm

#check TopComb.TwistedProduct.prodHomeomorph
/-- info: 'TopComb.TwistedProduct.prodHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.prodHomeomorph

#check TopComb.TwistedProduct.prodHomeomorph_mk
/-- info: 'TopComb.TwistedProduct.prodHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.prodHomeomorph_mk

#check TopComb.TwistedProduct.prodHomeomorph_smul
/-- info: 'TopComb.TwistedProduct.prodHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.prodHomeomorph_smul
