module

import TopComb.Polytope.TopologicalSperner

/-! # Axiom audit of the library: the polytopal Sperner lemma for topological triangulations

Prints the principal statements of `TopComb.Polytope.TopologicalSperner`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.Polytope.card_le_card_rainbow_of_homeomorph

/-- info: 'TopComb.Polytope.card_le_card_rainbow_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.card_le_card_rainbow_of_homeomorph

#check @TopComb.Polytope.atanassov

/-- info: 'TopComb.Polytope.atanassov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.atanassov
