module

import TopComb.TransformationGroups.Mostow

/-! # Axiom audit of the library: Mostow's embedding theorem

Prints the results of `TopComb.TransformationGroups.Mostow` (orthogonal direct sums, cones and the
Palais join in euclidean space, Theorem II.10.1 and Corollary II.10.2 of Bredon's *Introduction to
Compact Transformation Groups*, and the remark after Corollary II.10.2) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Mostow.lean`. -/

#check TopComb.orthogonalContRep
/-- info: 'TopComb.orthogonalContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalContRep

#check TopComb.orthogonalContRep_apply
/-- info: 'TopComb.orthogonalContRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalContRep_apply

#check TopComb.piContRep
/-- info: 'TopComb.piContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piContRep

#check TopComb.piContRep_apply
/-- info: 'TopComb.piContRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piContRep_apply

#check TopComb.prodContRep
/-- info: 'TopComb.prodContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodContRep

#check TopComb.prodContRep_apply
/-- info: 'TopComb.prodContRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodContRep_apply

#check TopComb.continuous_orthogonalContRep
/-- info: 'TopComb.continuous_orthogonalContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalContRep

#check TopComb.continuous_piContRep
/-- info: 'TopComb.continuous_piContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_piContRep

#check TopComb.continuous_prodContRep
/-- info: 'TopComb.continuous_prodContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_prodContRep

#check TopComb.continuous_trivialContRep
/-- info: 'TopComb.continuous_trivialContRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_trivialContRep

#check TopComb.exists_orthogonalOp_of_contRepresentation
/-- info: 'TopComb.exists_orthogonalOp_of_contRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalOp_of_contRepresentation

#check TopComb.ClosedCone.instCompactSpace
/-- info: 'TopComb.ClosedCone.instCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.instCompactSpace

#check TopComb.ClosedCone.toProd
/-- info: 'TopComb.ClosedCone.toProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.toProd

#check TopComb.ClosedCone.toProd_mk
/-- info: 'TopComb.ClosedCone.toProd_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.toProd_mk

#check TopComb.ClosedCone.continuous_toProd
/-- info: 'TopComb.ClosedCone.continuous_toProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.continuous_toProd

#check TopComb.ClosedCone.toProd_injective
/-- info: 'TopComb.ClosedCone.toProd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.toProd_injective

#check TopComb.ClosedCone.isClosedEmbedding_toProd
/-- info: 'TopComb.ClosedCone.isClosedEmbedding_toProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.isClosedEmbedding_toProd

#check TopComb.ClosedCone.toProd_smul
/-- info: 'TopComb.ClosedCone.toProd_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.toProd_smul

#check TopComb.exists_isClosedEmbedding_pi_closedCone
/-- info: 'TopComb.exists_isClosedEmbedding_pi_closedCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClosedEmbedding_pi_closedCone

#check TopComb.exists_isEmbedding_palaisJoin
/-- info: 'TopComb.exists_isEmbedding_palaisJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isEmbedding_palaisJoin

#check TopComb.exists_orthogonal_forall_isEmbedding_of_isNUniversal
/-- info: 'TopComb.exists_orthogonal_forall_isEmbedding_of_isNUniversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_forall_isEmbedding_of_isNUniversal

#check TopComb.exists_subgroups_of_finite_range_orbitTypeOf
/-- info: 'TopComb.exists_subgroups_of_finite_range_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subgroups_of_finite_range_orbitTypeOf

#check TopComb.exists_orthogonal_forall_isEmbedding_of_lieGroup
/-- info: 'TopComb.exists_orthogonal_forall_isEmbedding_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_forall_isEmbedding_of_lieGroup

#check TopComb.exists_isEmbedding_orthogonal_of_lieGroup
/-- info: 'TopComb.exists_isEmbedding_orthogonal_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isEmbedding_orthogonal_of_lieGroup

#check TopComb.exists_isClosedEmbedding_orthogonal_of_lieGroup
/-- info: 'TopComb.exists_isClosedEmbedding_orthogonal_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClosedEmbedding_orthogonal_of_lieGroup
