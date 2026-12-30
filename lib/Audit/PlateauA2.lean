import TopComb.Index.HomogeneousHeight
import TopComb.Rips.Plateau.FiveSimplexHeight
import TopComb.Rips.Plateau.FiveSimplexHeightValue

/-! Audit: the height of the space of inscribed regular 5-simplices (arXiv:2612.10355,
Proposition 5.9). -/

#check @TopComb.Z2.HomogeneousInvolution.heightGE_one
#check @TopComb.Z2.HomogeneousInvolution.heightGE_succ
#check @TopComb.Z2.HomogeneousInvolution.heightGE_succ_space
#check @TopComb.Rips.Plateau.heightGE_simplexSpace_four
#check @TopComb.Rips.Plateau.four_le_ht_simplexSpace_four
#check @TopComb.Rips.Plateau.nine_le_ht_simplexJoin_four
#check @TopComb.Rips.Plateau.ht_simplexSpace_four
#check @TopComb.Rips.Plateau.ht_simplexJoin_four

/--
info: 'TopComb.Z2.HomogeneousInvolution.heightGE_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HomogeneousInvolution.heightGE_one

/--
info: 'TopComb.Z2.HomogeneousInvolution.heightGE_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HomogeneousInvolution.heightGE_succ

/--
info: 'TopComb.Z2.HomogeneousInvolution.heightGE_succ_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HomogeneousInvolution.heightGE_succ_space

/--
info: 'TopComb.Rips.Plateau.heightGE_simplexSpace_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightGE_simplexSpace_four

/--
info: 'TopComb.Rips.Plateau.four_le_ht_simplexSpace_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.four_le_ht_simplexSpace_four

/--
info: 'TopComb.Rips.Plateau.nine_le_ht_simplexJoin_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.nine_le_ht_simplexJoin_four

/--
info: 'TopComb.Rips.Plateau.ht_simplexSpace_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexSpace_four

/--
info: 'TopComb.Rips.Plateau.ht_simplexJoin_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexJoin_four
