import TopComb.LinAlg.StrongGenPosCriterion
import TopComb.LinAlg.StrongGenPosPolynomial

/-! # Axiom audit of the library: criteria for strong general position

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/StrongGenPosCriterion.lean`.

The results are from M. A. Perles and M. Sigron, *Strong general position*, arXiv:1409.2899. -/

#check TopComb.StrongGenPos.genPos
#check TopComb.strongGenPos_iff_of_genPos
#check TopComb.strongGenPos_iff_of_le_card
#check TopComb.strongGenPos_iff
#check TopComb.exists_mvPolynomial_strongGenPos

/-- info: 'TopComb.StrongGenPos.genPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.StrongGenPos.genPos

/-- info: 'TopComb.strongGenPos_iff_of_genPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.strongGenPos_iff_of_genPos

/-- info: 'TopComb.strongGenPos_iff_of_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.strongGenPos_iff_of_le_card

/-- info: 'TopComb.strongGenPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.strongGenPos_iff

/-- info: 'TopComb.exists_mvPolynomial_strongGenPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mvPolynomial_strongGenPos
