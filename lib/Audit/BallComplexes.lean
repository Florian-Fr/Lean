module

import TopComb.Nerve.ConvexNerve
import TopComb.Examples.BallComplexes
import TopComb.Examples.WitnessComplex

/-!
# Axiom audit: the nerve of closed convex sets, alpha complexes and witness complexes

The statements of the results on the nerve of closed convex sets, alpha complexes and witness complexes,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.IsENR.exists_retraction_of_isClosed
/--
info: 'TopComb.IsENR.exists_retraction_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_retraction_of_isClosed

#check TopComb.IsENR.hasHomotopyExtensionProperty
/--
info: 'TopComb.IsENR.hasHomotopyExtensionProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.hasHomotopyExtensionProperty

#check TopComb.isENR_iUnion_of_convex
/--
info: 'TopComb.isENR_iUnion_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_iUnion_of_convex

#check TopComb.hasHomotopyExtensionProperty_of_convex
/--
info: 'TopComb.hasHomotopyExtensionProperty_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_of_convex

#check TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_convex
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_convex

#check TopComb.squaredBall
/--
info: 'TopComb.squaredBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squaredBall

#check TopComb.squaredDist
/--
info: 'TopComb.squaredDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squaredDist

#check TopComb.powerCell
/--
info: 'TopComb.powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerCell

#check TopComb.ballRegion
/--
info: 'TopComb.ballRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballRegion

#check TopComb.voronoiRegion
/--
info: 'TopComb.voronoiRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.voronoiRegion

#check TopComb.ballDualComplex
/--
info: 'TopComb.ballDualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballDualComplex

#check TopComb.alphaComplex
/--
info: 'TopComb.alphaComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alphaComplex

#check TopComb.powerComplex
/--
info: 'TopComb.powerComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerComplex

#check TopComb.delaunayComplex
/--
info: 'TopComb.delaunayComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.delaunayComplex

#check TopComb.squaredBall_sq
/--
info: 'TopComb.squaredBall_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squaredBall_sq

#check TopComb.iUnion_ballRegion
/--
info: 'TopComb.iUnion_ballRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iUnion_ballRegion

#check TopComb.isClosed_ballRegion
/--
info: 'TopComb.isClosed_ballRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_ballRegion

#check TopComb.mem_ballDualComplex
/--
info: 'TopComb.mem_ballDualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_ballDualComplex

#check TopComb.alphaComplex_mono
/--
info: 'TopComb.alphaComplex_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alphaComplex_mono

#check TopComb.alphaComplex_zero
/--
info: 'TopComb.alphaComplex_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alphaComplex_zero

#check TopComb.eventually_alphaComplex_eq_bot
/--
info: 'TopComb.eventually_alphaComplex_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_alphaComplex_eq_bot

#check TopComb.eventually_alphaComplex_eq_powerComplex
/--
info: 'TopComb.eventually_alphaComplex_eq_powerComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_alphaComplex_eq_powerComplex

#check TopComb.powerCell_const
/--
info: 'TopComb.powerCell_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerCell_const

#check TopComb.eventually_alphaComplex_const_eq
/--
info: 'TopComb.eventually_alphaComplex_const_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_alphaComplex_const_eq

#check TopComb.eventually_ballDualComplex_const_eq
/--
info: 'TopComb.eventually_ballDualComplex_const_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_ballDualComplex_const_eq

#check TopComb.exists_powerComplex_ne_delaunayComplex
/--
info: 'TopComb.exists_powerComplex_ne_delaunayComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_powerComplex_ne_delaunayComplex

#check TopComb.convex_powerCell
/--
info: 'TopComb.convex_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_powerCell

#check TopComb.convex_ballRegion
/--
info: 'TopComb.convex_ballRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_ballRegion

#check TopComb.contractibleSpace_iInter_ballRegion
/--
info: 'TopComb.contractibleSpace_iInter_ballRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_iInter_ballRegion

#check TopComb.nonempty_homotopyEquiv_ballDualComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_ballDualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_ballDualComplex

#check TopComb.nonempty_homotopyEquiv_alphaComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_alphaComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_alphaComplex

#check TopComb.Witnesses
/--
info: 'TopComb.Witnesses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Witnesses

#check TopComb.witnessComplex
/--
info: 'TopComb.witnessComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.witnessComplex

#check TopComb.mem_witnessComplex_iff_forall_subset
/--
info: 'TopComb.mem_witnessComplex_iff_forall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_witnessComplex_iff_forall_subset

#check TopComb.singleton_mem_witnessComplex
/--
info: 'TopComb.singleton_mem_witnessComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_witnessComplex

#check TopComb.witnessComplex_mono
/--
info: 'TopComb.witnessComplex_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.witnessComplex_mono

#check TopComb.Witnesses.subset_or_subset
/--
info: 'TopComb.Witnesses.subset_or_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Witnesses.subset_or_subset

#check TopComb.existsUnique_witnesses_card_eq
/--
info: 'TopComb.existsUnique_witnesses_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_witnesses_card_eq

#check TopComb.isGreatest_witnessComplex
/--
info: 'TopComb.isGreatest_witnessComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGreatest_witnessComplex
