import TopComb.Hedetniemi.Endgame.Framework

/-! Propositions 5 and 12 of *Counterexamples to the topological Hedetniemi conjecture*, the product
formula for the height, and the construction of Section 5 for all admissible parameters: public
statements and their transitive axioms. Lemma 6 occurs as the explicit hypothesis
`SquaringVanishes k`, and Lemma 11 as the explicit hypothesis `NullFamilyObstruction r a`. -/

#check TopComb.Hedetniemi.heightInput_of_squaringVanishes
/--
info: 'TopComb.Hedetniemi.heightInput_of_squaringVanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.heightInput_of_squaringVanishes

#check TopComb.Hedetniemi.SignGysin.sign_cone_gysin
/--
info: 'TopComb.Hedetniemi.SignGysin.sign_cone_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.SignGysin.sign_cone_gysin

#check TopComb.Hedetniemi.exists_cylinder
/--
info: 'TopComb.Hedetniemi.exists_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.exists_cylinder

#check TopComb.Z2.HeightGE.prod
/--
info: 'TopComb.Z2.HeightGE.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.prod

#check TopComb.Z2.ht_prod
/--
info: 'TopComb.Z2.ht_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_prod

#check TopComb.Hedetniemi.isHeightIndexPair_of_heightInput
/--
info: 'TopComb.Hedetniemi.isHeightIndexPair_of_heightInput' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.isHeightIndexPair_of_heightInput

#check TopComb.Hedetniemi.isIndexPair_of_heightInput
/--
info: 'TopComb.Hedetniemi.isIndexPair_of_heightInput' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.isIndexPair_of_heightInput

#check TopComb.Hedetniemi.isHeightIndexPair_of_admissible
/--
info: 'TopComb.Hedetniemi.isHeightIndexPair_of_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.isHeightIndexPair_of_admissible

#check TopComb.Hedetniemi.isIndexPair_of_admissible
/--
info: 'TopComb.Hedetniemi.isIndexPair_of_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.isIndexPair_of_admissible
