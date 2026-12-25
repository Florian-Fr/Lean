module

import TopComb.Rips.BallIntersection

/-! # Axiom audit of the library: Vietoris–Rips complexes and intersections of balls

Prints the principal statements of `TopComb.Rips.BallIntersection`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.isConnBelow_cliqueCx_of_closedNbhd

/-- info: 'TopComb.isConnBelow_cliqueCx_of_closedNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_closedNbhd

#check @TopComb.Rips.isConnBelow_vietorisRips_of_balls

/-- info: 'TopComb.Rips.isConnBelow_vietorisRips_of_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.isConnBelow_vietorisRips_of_balls

#check @TopComb.Rips.connGE_vietorisRips_of_balls

/-- info: 'TopComb.Rips.connGE_vietorisRips_of_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.connGE_vietorisRips_of_balls

#check @TopComb.Rips.connGE_vietorisRips_of_measure

/-- info: 'TopComb.Rips.connGE_vietorisRips_of_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.connGE_vietorisRips_of_measure

#check @TopComb.Rips.isConnBelow_vietorisRips_of_correspondenceEGHDist_lt

/-- info: 'TopComb.Rips.isConnBelow_vietorisRips_of_correspondenceEGHDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.isConnBelow_vietorisRips_of_correspondenceEGHDist_lt

#check @TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt

/-- info: 'TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt
