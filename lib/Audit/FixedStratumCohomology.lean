module

import TopComb.TransformationGroups.FixedStratumCohomology

/-! # Axiom audit of the library: top classes of `G(M^K)` mod `2`

Prints the statements of `TransformationGroups/FixedStratumCohomology.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/FixedStratumCohomology.lean`.

The statements: twisted products over compact Lie groups are locally Euclidean and second
countable, the pieces of a fixed set `M^K` of a given local dimension, the isotropy groups of
points of `M^K ∩ M_(K)`, and `Ȟᵏ(A⁺, ∞; 𝔽₂) ≠ 0` for closed sets `A ⊇ G(M^K)` (Bredon,
*Introduction to Compact Transformation Groups*, Proposition IV.3.9 and the remark after it). -/

#check TopComb.isLocallyEuclideanAt_twistedProduct
/-- info: 'TopComb.isLocallyEuclideanAt_twistedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_twistedProduct

#check TopComb.TwistedProduct.secondCountableTopology
/-- info: 'TopComb.TwistedProduct.secondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.secondCountableTopology

#check TopComb.smul_mem_fixedPoints_of_mem_normalizer
/-- info: 'TopComb.smul_mem_fixedPoints_of_mem_normalizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_fixedPoints_of_mem_normalizer

#check TopComb.isClosed_fixedPoints
/-- info: 'TopComb.isClosed_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints

#check TopComb.fixedPointsSMulHomeomorph
/-- info: 'TopComb.fixedPointsSMulHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsSMulHomeomorph

#check TopComb.fixedPointsSMulHomeomorph_apply
/-- info: 'TopComb.fixedPointsSMulHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsSMulHomeomorph_apply

#check TopComb.fixedPointsDim
/-- info: 'TopComb.fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsDim

#check TopComb.fixedPointsDim_subset
/-- info: 'TopComb.fixedPointsDim_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsDim_subset

#check TopComb.preimage_val_fixedPointsDim
/-- info: 'TopComb.preimage_val_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_val_fixedPointsDim

#check TopComb.isClosed_setOf_isLocallyEuclideanAt
/-- info: 'TopComb.isClosed_setOf_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_isLocallyEuclideanAt

#check TopComb.HasLinearFixedCells.exists_isLocallyEuclideanAt
/-- info: 'TopComb.HasLinearFixedCells.exists_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearFixedCells.exists_isLocallyEuclideanAt

#check TopComb.smul_mem_fixedPointsDim
/-- info: 'TopComb.smul_mem_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_fixedPointsDim

#check TopComb.fixedPointsDimSubMulAction
/-- info: 'TopComb.fixedPointsDimSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsDimSubMulAction

#check TopComb.mem_fixedPointsDimSubMulAction
/-- info: 'TopComb.mem_fixedPointsDimSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPointsDimSubMulAction

#check TopComb.isLocallyEuclideanAt_fixedPointsDim
/-- info: 'TopComb.isLocallyEuclideanAt_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_fixedPointsDim

#check TopComb.isClosed_fixedPoints_diff_fixedPointsDim
/-- info: 'TopComb.isClosed_fixedPoints_diff_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints_diff_fixedPointsDim

#check TopComb.isClosed_fixedPointsDim
/-- info: 'TopComb.isClosed_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPointsDim

#check TopComb.stabilizer_eq_of_mem_fixedPoints
/-- info: 'TopComb.stabilizer_eq_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_mem_fixedPoints

#check TopComb.mem_normalizer_of_smul_eq
/-- info: 'TopComb.mem_normalizer_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_smul_eq

#check TopComb.univ_smul_fixedPoints_eq
/-- info: 'TopComb.univ_smul_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_smul_fixedPoints_eq

#check TopComb.injOn_twistedSMul_fixedPointsDim
/-- info: 'TopComb.injOn_twistedSMul_fixedPointsDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_twistedSMul_fixedPointsDim

#check TopComb.exists_isProperMap_isOpenCell_of_subset
/-- info: 'TopComb.exists_isProperMap_isOpenCell_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isProperMap_isOpenCell_of_subset

#check TopComb.nontrivial_cohomology_zmod_two_of_subset
/-- info: 'TopComb.nontrivial_cohomology_zmod_two_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_cohomology_zmod_two_of_subset

#check TopComb.nontrivial_cohomology_zmod_two_univ_smul_fixedPoints
/-- info: 'TopComb.nontrivial_cohomology_zmod_two_univ_smul_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_cohomology_zmod_two_univ_smul_fixedPoints
