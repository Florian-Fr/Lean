module

import TopComb.FairDivision.RentalRebates

/-! # Axiom audit of the library: rental harmony with rebates

Prints the principal statements of `TopComb.FairDivision.RentalRebates`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.FairDivision.rental_harmony_with_rebates

/-- info: 'TopComb.FairDivision.rental_harmony_with_rebates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.rental_harmony_with_rebates

#check @TopComb.FairDivision.rental_harmony_of_prefers_free

/-- info: 'TopComb.FairDivision.rental_harmony_of_prefers_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.rental_harmony_of_prefers_free

#check @TopComb.FairDivision.envy_free_chores_approx

/-- info: 'TopComb.FairDivision.envy_free_chores_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.envy_free_chores_approx
