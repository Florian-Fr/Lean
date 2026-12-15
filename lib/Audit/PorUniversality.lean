import TopComb.Por.StablePattern
import TopComb.Por.StablePair
import TopComb.Por.Dominance
import TopComb.Por.DominantTerm
import TopComb.Por.DominantConverse
import TopComb.Por.GenericLinear
import TopComb.Por.TverbergUniversal

/-!
# Pór's universality of Tverberg partitions: statement and axiom audit

The library statements of Pór's Theorem 1.7 (arXiv:1805.07197) for points in general position
and of its ingredients (stable patterns and the pair rule, dominant and super-dominant sequences,
the dominant term of the Tverberg system, the converse for super-dominant sequences, a generic
affine map) depend only on the axioms listed in the guards.
-/

#check TopComb.LevelGreedy.stable_unique

/--
info: 'TopComb.LevelGreedy.stable_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LevelGreedy.stable_unique

#check TopComb.LevelGreedy.exists_stablePair

/--
info: 'TopComb.LevelGreedy.exists_stablePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LevelGreedy.exists_stablePair

#check TopComb.LevelGreedy.exists_stablePair_range

/--
info: 'TopComb.LevelGreedy.exists_stablePair_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LevelGreedy.exists_stablePair_range

#check TopComb.Por.exists_dom_subseq

/--
info: 'TopComb.Por.exists_dom_subseq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Por.exists_dom_subseq

#check TopComb.Por.SuperDom.exists_cruxRank

/--
info: 'TopComb.Por.SuperDom.exists_cruxRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Por.SuperDom.exists_cruxRank

#check TopComb.SuperDomTverberg.exists_dominant

/--
info: 'TopComb.SuperDomTverberg.exists_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.exists_dominant

#check TopComb.SuperDomTverberg.pos_dominant

/--
info: 'TopComb.SuperDomTverberg.pos_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.pos_dominant

#check TopComb.SuperDomTverberg.cramer_ne_zero_of_cruxRank

/--
info: 'TopComb.SuperDomTverberg.cramer_ne_zero_of_cruxRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.cramer_ne_zero_of_cruxRank

#check TopComb.SuperDomTverberg.exists_cramer_mul_neg_of_cruxRank

/--
info: 'TopComb.SuperDomTverberg.exists_cramer_mul_neg_of_cruxRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.exists_cramer_mul_neg_of_cruxRank

#check TopComb.pos_colorful_of_relation_superDom

/--
info: 'TopComb.pos_colorful_of_relation_superDom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_colorful_of_relation_superDom

#check TopComb.SuperDomTverberg.card_le_and_isColorfulTuple_superDom

/--
info: 'TopComb.SuperDomTverberg.card_le_and_isColorfulTuple_superDom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.card_le_and_isColorfulTuple_superDom

#check TopComb.SuperDomTverberg.isColorfulTuple_iff_minimal_superDom

/--
info: 'TopComb.SuperDomTverberg.isColorfulTuple_iff_minimal_superDom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuperDomTverberg.isColorfulTuple_iff_minimal_superDom

#check TopComb.GenericLinear.exists_affine_GP

/--
info: 'TopComb.GenericLinear.exists_affine_GP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLinear.exists_affine_GP

#check TopComb.exists_subseq_isColorfulTuple_iff

/--
info: 'TopComb.exists_subseq_isColorfulTuple_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subseq_isColorfulTuple_iff
