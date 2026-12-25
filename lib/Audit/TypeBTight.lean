module

import TopComb.ColoredTverberg.TypeBTight

/-! # Axiom audit of the library: the size of the color classes in the colored Tverberg theorem of type B

Prints the principal statements of `TopComb.ColoredTverberg.TypeBTight`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.ColoredTverberg.exists_typeB_coloring_of_card

/-- info: 'TopComb.ColoredTverberg.exists_typeB_coloring_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredTverberg.exists_typeB_coloring_of_card
