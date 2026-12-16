module

import TopComb.CompactLie.Abelian

/-! # Axiom audit of the library: connected abelian Lie groups

Prints the statements of `TopComb.CompactLie.Abelian` (Lemma 0.5.3 and Theorem 0.5.4 of Bredon's
*Introduction to Compact Transformation Groups*) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactLieAbelian.lean`. -/

#check TopComb.sumExtend_inl
/-- info: 'TopComb.sumExtend_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sumExtend_inl

#check TopComb.linearIndependent_coe_basis_of_discrete
/-- info: 'TopComb.linearIndependent_coe_basis_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_coe_basis_of_discrete

#check TopComb.exists_basis_closure_eq_of_discreteTopology
/-- info: 'TopComb.exists_basis_closure_eq_of_discreteTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_closure_eq_of_discreteTopology

#check TopComb.basisTorusCoordinates
/-- info: 'TopComb.basisTorusCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basisTorusCoordinates

#check TopComb.basisTorusCoordinates_apply
/-- info: 'TopComb.basisTorusCoordinates_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basisTorusCoordinates_apply

#check TopComb.continuous_basisTorusCoordinates
/-- info: 'TopComb.continuous_basisTorusCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_basisTorusCoordinates

#check TopComb.basisTorusCoordinates_surjective
/-- info: 'TopComb.basisTorusCoordinates_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basisTorusCoordinates_surjective

#check TopComb.isOpenMap_basisTorusCoordinates
/-- info: 'TopComb.isOpenMap_basisTorusCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_basisTorusCoordinates

#check TopComb.ker_basisTorusCoordinates
/-- info: 'TopComb.ker_basisTorusCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_basisTorusCoordinates

#check TopComb.exists_continuousAddEquiv_quotient_of_discreteTopology
/-- info: 'TopComb.exists_continuousAddEquiv_quotient_of_discreteTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousAddEquiv_quotient_of_discreteTopology

#check TopComb.continuousMulEquivPiCircleProd
/-- info: 'TopComb.continuousMulEquivPiCircleProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousMulEquivPiCircleProd

#check TopComb.isCoveringMap_lieExp
/-- info: 'TopComb.isCoveringMap_lieExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoveringMap_lieExp

#check TopComb.simplyConnectedSpace_leftInvariantDerivation
/-- info: 'TopComb.simplyConnectedSpace_leftInvariantDerivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_leftInvariantDerivation

#check TopComb.finrank_leftInvariantDerivation
/-- info: 'TopComb.finrank_leftInvariantDerivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_leftInvariantDerivation

#check TopComb.exists_continuousMulEquiv_pi_circle_prod
/-- info: 'TopComb.exists_continuousMulEquiv_pi_circle_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_pi_circle_prod

#check TopComb.isLocalDiffeomorph_lieExp
/-- info: 'TopComb.isLocalDiffeomorph_lieExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_lieExp
