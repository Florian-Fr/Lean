module

import TopComb.Polytope.Sperner

/-! # Axiom audit of the library: pebble families and the polytopal Sperner lemma

Prints the principal statements of `TopComb/Polytope/Pebbles.lean` (pebble families of polytopes)
and `TopComb/Polytope/Sperner.lean` (the polytopal Sperner lemma of De Loera, Peterson
and Su) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PolytopeSperner.lean`. The file imports only the module
of the results it checks, not the root `TopComb`. -/

#check TopComb.Polytope.eventually_lineMap_notMem
/-- info: 'TopComb.Polytope.eventually_lineMap_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.eventually_lineMap_notMem

#check TopComb.Polytope.exists_weights_of_lineMap_mem
/-- info: 'TopComb.Polytope.exists_weights_of_lineMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_weights_of_lineMap_mem

#check TopComb.Polytope.card_eq_affineDim_add_one
/-- info: 'TopComb.Polytope.card_eq_affineDim_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.card_eq_affineDim_add_one

#check TopComb.Polytope.affineDim_lt_ncard_extremePoints
/-- info: 'TopComb.Polytope.affineDim_lt_ncard_extremePoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.affineDim_lt_ncard_extremePoints

#check TopComb.Polytope.affineSpan_le_of_affineDim_add_one
/-- info: 'TopComb.Polytope.affineSpan_le_of_affineDim_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.affineSpan_le_of_affineDim_add_one

#check TopComb.Polytope.exists_pebbles
/-- info: 'TopComb.Polytope.exists_pebbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_pebbles

#check TopComb.Polytope.surjOn_of_le_supporting
/-- info: 'TopComb.Polytope.surjOn_of_le_supporting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.surjOn_of_le_supporting

#check TopComb.Polytope.polytopal_sperner
/-- info: 'TopComb.Polytope.polytopal_sperner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.polytopal_sperner
