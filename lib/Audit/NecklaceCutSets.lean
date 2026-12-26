import TopComb.Necklace.CutSets

/-! # Axiom audit of the library: necklaces as sequences of beads

Prints the statements of `TopComb/Necklace/CutSets.lean` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/NecklaceCutSets.lean`. -/

#check @TopComb.Necklace.exists_cutSet_of_beadCount_eq_mul
/--
info: 'TopComb.Necklace.exists_cutSet_of_beadCount_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_cutSet_of_beadCount_eq_mul

#check @TopComb.Necklace.card_image_Icc_le
/--
info: 'TopComb.Necklace.card_image_Icc_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.card_image_Icc_le

#check @TopComb.Necklace.le_card_cutSet_of_ordConnected
/--
info: 'TopComb.Necklace.le_card_cutSet_of_ordConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.le_card_cutSet_of_ordConnected
