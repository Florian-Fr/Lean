module

import TopComb.FairDivision.TeamSplitting

/-! # Axiom audit of the library: number of cuts in consensus halvings, and team splitting

Prints the principal statements of `TopComb.FairDivision.TeamSplitting`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.FairDivision.continuousValuation_signedMeasure

/-- info: 'TopComb.FairDivision.continuousValuation_signedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.continuousValuation_signedMeasure

#check @TopComb.FairDivision.consensus_halving_signedMeasures

/-- info: 'TopComb.FairDivision.consensus_halving_signedMeasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.consensus_halving_signedMeasures

#check @TopComb.FairDivision.exists_measures_card_le_of_halving

/-- info: 'TopComb.FairDivision.exists_measures_card_le_of_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_measures_card_le_of_halving

#check @TopComb.FairDivision.team_splitting

/-- info: 'TopComb.FairDivision.team_splitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.team_splitting
