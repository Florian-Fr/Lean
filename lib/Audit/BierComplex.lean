module

import TopComb.Simplicial.BierComplex

/-! # Axiom audit of the library: Bier complexes and their facets

Prints the principal statements of `TopComb/Simplicial/BierComplex.lean` (Section 5.6 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BierComplex.lean`. -/

#check TopComb.Bier.mem_bierComplex_iff
/--
info: 'TopComb.Bier.mem_bierComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.mem_bierComplex_iff

#check TopComb.Bier.isLowerSet_alexanderDual
/--
info: 'TopComb.Bier.isLowerSet_alexanderDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isLowerSet_alexanderDual

#check TopComb.Bier.isLowerSet_bierComplex
/--
info: 'TopComb.Bier.isLowerSet_bierComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isLowerSet_bierComplex

#check TopComb.Bier.maximal_bierComplex_iff
/--
info: 'TopComb.Bier.maximal_bierComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.maximal_bierComplex_iff

#check TopComb.Bier.card_of_maximal_bierComplex
/--
info: 'TopComb.Bier.card_of_maximal_bierComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.card_of_maximal_bierComplex

#check TopComb.Bier.exists_maximal_bierComplex_superset
/--
info: 'TopComb.Bier.exists_maximal_bierComplex_superset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.exists_maximal_bierComplex_superset
