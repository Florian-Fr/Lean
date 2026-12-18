module

import PaperLib.Topology.Dimension.NobelingPontryagin
import TopComb.TransformationGroups.OrbitEmbedding
import TopComb.Dimension.OrbitSpace
import TopComb.TransformationGroups.OnePointAction

/-! # Axiom audit of the library: embeddings, orbit spaces and dimension

Prints the statements used for Section II.10 of Bredon's *Introduction to Compact Transformation
Groups* (the vendored Nöbeling–Pontryagin embedding theorem, equivariant embeddings detected on
orbit spaces, metrizability and dimension of orbit spaces, the one-point compactification of a
`G`-space) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrbitDimension.lean`. -/

#check HasCoveringDimLE.exists_isEmbedding_euclideanSpace
/-- info: 'HasCoveringDimLE.exists_isEmbedding_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasCoveringDimLE.exists_isEmbedding_euclideanSpace

#check HasCoveringDimLE.exists_isClosedEmbedding_euclideanSpace
/-- info: 'HasCoveringDimLE.exists_isClosedEmbedding_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasCoveringDimLE.exists_isClosedEmbedding_euclideanSpace

#check TopComb.isEmbedding_of_isEmbedding_orbitSpaceMap
/-- info: 'TopComb.isEmbedding_of_isEmbedding_orbitSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_of_isEmbedding_orbitSpaceMap

#check TopComb.hasCoveringDimLE_of_forall_exists_isOpen
/-- info: 'TopComb.hasCoveringDimLE_of_forall_exists_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_forall_exists_isOpen

#check TopComb.IsOpen.exists_iUnion_isClosed_of_perfectlyNormalSpace
/-- info: 'TopComb.IsOpen.exists_iUnion_isClosed_of_perfectlyNormalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpen.exists_iUnion_isClosed_of_perfectlyNormalSpace

#check TopComb.hasCoveringDimLE_of_countable_isLocallyClosed_cover
/-- info: 'TopComb.hasCoveringDimLE_of_countable_isLocallyClosed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_countable_isLocallyClosed_cover

#check TopComb.metrizableSpace_separableSpace_orbitRel_quotient
/-- info: 'TopComb.metrizableSpace_separableSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_separableSpace_orbitRel_quotient

#check TopComb.secondCountableTopology_orbitRel_quotient
/-- info: 'TopComb.secondCountableTopology_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_orbitRel_quotient

#check TopComb.hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq
/-- info: 'TopComb.hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq

#check TopComb.hasCoveringDimLE_orbitRel_quotient
/-- info: 'TopComb.hasCoveringDimLE_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbitRel_quotient

#check TopComb.onePointMulAction
/-- info: 'TopComb.onePointMulAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointMulAction

#check TopComb.onePoint_smul_coe
/-- info: 'TopComb.onePoint_smul_coe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePoint_smul_coe

#check TopComb.onePoint_smul_infty
/-- info: 'TopComb.onePoint_smul_infty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePoint_smul_infty

#check TopComb.stabilizer_onePoint_coe
/-- info: 'TopComb.stabilizer_onePoint_coe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_onePoint_coe

#check TopComb.stabilizer_onePoint_infty
/-- info: 'TopComb.stabilizer_onePoint_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_onePoint_infty

#check TopComb.orbitTypeOf_onePoint_coe
/-- info: 'TopComb.orbitTypeOf_onePoint_coe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_onePoint_coe

#check TopComb.range_orbitTypeOf_onePoint
/-- info: 'TopComb.range_orbitTypeOf_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_orbitTypeOf_onePoint

#check TopComb.finite_range_orbitTypeOf_onePoint
/-- info: 'TopComb.finite_range_orbitTypeOf_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_onePoint

#check TopComb.onePoint_continuousSMul
/-- info: 'TopComb.onePoint_continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePoint_continuousSMul

#check TopComb.secondCountableTopology_onePoint
/-- info: 'TopComb.secondCountableTopology_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_onePoint

#check TopComb.metrizableSpace_onePoint
/-- info: 'TopComb.metrizableSpace_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_onePoint

#check TopComb.metrizableSpace_separableSpace_onePoint
/-- info: 'TopComb.metrizableSpace_separableSpace_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_separableSpace_onePoint

#check TopComb.hasCoveringDimLE_onePoint
/-- info: 'TopComb.hasCoveringDimLE_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_onePoint

#check TopComb.subMulActionRange
/-- info: 'TopComb.subMulActionRange' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subMulActionRange

#check TopComb.pointsOfTypeSubMulAction
/-- info: 'TopComb.pointsOfTypeSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfTypeSubMulAction

#check TopComb.coveringDim_orbitRel_quotient_le
/-- info: 'TopComb.coveringDim_orbitRel_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbitRel_quotient_le

#check TopComb.exists_isEmbedding_orbitRel_quotient
/-- info: 'TopComb.exists_isEmbedding_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isEmbedding_orbitRel_quotient

#check TopComb.isEmbedding_of_comp_eq_comp_orbitRel_mk
/-- info: 'TopComb.isEmbedding_of_comp_eq_comp_orbitRel_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_of_comp_eq_comp_orbitRel_mk
