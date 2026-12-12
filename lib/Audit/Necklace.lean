module

import TopComb.Necklace.Alternating
import TopComb.Necklace.Alon
import TopComb.Necklace.Colored

/-! # Axiom audit of the library: continuous necklace splitting

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Necklace.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1806.02484,
Theorem 2.2, Corollary 2.3, Theorem 4.1 and Lemmas 4.3 and 4.4. -/

#check TopComb.Necklace.IsCutSeq.mem_Icc

/--
info: 'TopComb.Necklace.IsCutSeq.mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.IsCutSeq.mem_Icc

#check TopComb.Necklace.sum_classIncr

/--
info: 'TopComb.Necklace.sum_classIncr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.sum_classIncr

#check TopComb.Necklace.classIncr_eq_div

/--
info: 'TopComb.Necklace.classIncr_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.classIncr_eq_div

#check TopComb.Necklace.exists_signed_increment_partition

/--
info: 'TopComb.Necklace.exists_signed_increment_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_signed_increment_partition

#check TopComb.Necklace.exists_alternating_of_signed

/--
info: 'TopComb.Necklace.exists_alternating_of_signed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_alternating_of_signed

#check TopComb.Necklace.exists_alternating_increment_partition

/--
info: 'TopComb.Necklace.exists_alternating_increment_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_alternating_increment_partition

#check TopComb.Necklace.splits_two

/--
info: 'TopComb.Necklace.splits_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.splits_two

#check TopComb.Necklace.joinCuts_isCutSeq

/--
info: 'TopComb.Necklace.joinCuts_isCutSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.joinCuts_isCutSeq

#check TopComb.Necklace.continuousOn_joinTestMap

/--
info: 'TopComb.Necklace.continuousOn_joinTestMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.continuousOn_joinTestMap

#check TopComb.Necklace.joinTestMap_tupAct

/--
info: 'TopComb.Necklace.joinTestMap_tupAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.joinTestMap_tupAct

#check TopComb.Necklace.classIncr_join_eq

/--
info: 'TopComb.Necklace.classIncr_join_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.classIncr_join_eq

#check TopComb.Necklace.splits_of_isPrimePow

/--
info: 'TopComb.Necklace.splits_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.splits_of_isPrimePow

#check TopComb.Necklace.classPrimitive_sub_of_cell

/--
info: 'TopComb.Necklace.classPrimitive_sub_of_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.classPrimitive_sub_of_cell

#check TopComb.Necklace.exists_common_refinement

/--
info: 'TopComb.Necklace.exists_common_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_common_refinement

#check TopComb.Necklace.exists_pad

/--
info: 'TopComb.Necklace.exists_pad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_pad

#check TopComb.Necklace.Splits.mul

/--
info: 'TopComb.Necklace.Splits.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.Splits.mul

#check TopComb.Necklace.splits_one

/--
info: 'TopComb.Necklace.splits_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.splits_one

#check TopComb.Necklace.splits

/--
info: 'TopComb.Necklace.splits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.splits

#check TopComb.Necklace.exists_classInjective_extension

/--
info: 'TopComb.Necklace.exists_classInjective_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_classInjective_extension

#check TopComb.Necklace.exists_fun_card_fiber

/--
info: 'TopComb.Necklace.exists_fun_card_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_fun_card_fiber

#check TopComb.Necklace.exists_extension_card_fiber

/--
info: 'TopComb.Necklace.exists_extension_card_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_extension_card_fiber

#check TopComb.Necklace.le_card_cuts_add_one

/--
info: 'TopComb.Necklace.le_card_cuts_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.le_card_cuts_add_one

#check TopComb.Necklace.classIncr_compress

/--
info: 'TopComb.Necklace.classIncr_compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.classIncr_compress

#check TopComb.Necklace.coloredSplits_of_std

/--
info: 'TopComb.Necklace.coloredSplits_of_std' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.coloredSplits_of_std

#check TopComb.Necklace.one_le_bridgeMass

/--
info: 'TopComb.Necklace.one_le_bridgeMass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.one_le_bridgeMass

#check TopComb.Necklace.mapsTo_bridge

/--
info: 'TopComb.Necklace.mapsTo_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.mapsTo_bridge

#check TopComb.Necklace.continuousOn_bridge

/--
info: 'TopComb.Necklace.continuousOn_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.continuousOn_bridge

#check TopComb.Necklace.exists_zero_of_isSrMap_rainbowJoin

/--
info: 'TopComb.Necklace.exists_zero_of_isSrMap_rainbowJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_zero_of_isSrMap_rainbowJoin

#check TopComb.Necklace.exists_bmz_embedding

/--
info: 'TopComb.Necklace.exists_bmz_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_bmz_embedding

#check TopComb.Necklace.classIncr_eq_joinTestMap

/--
info: 'TopComb.Necklace.classIncr_eq_joinTestMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.classIncr_eq_joinTestMap

#check TopComb.Necklace.hasColoredSplitting_of_embedding

/--
info: 'TopComb.Necklace.hasColoredSplitting_of_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.hasColoredSplitting_of_embedding

#check TopComb.Necklace.stdColoredSplits

/--
info: 'TopComb.Necklace.stdColoredSplits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.stdColoredSplits

#check TopComb.Necklace.exists_zero_of_isSrMap_bmzJoin

/--
info: 'TopComb.Necklace.exists_zero_of_isSrMap_bmzJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_zero_of_isSrMap_bmzJoin

#check TopComb.Necklace.coloredSplits

/--
info: 'TopComb.Necklace.coloredSplits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.coloredSplits
