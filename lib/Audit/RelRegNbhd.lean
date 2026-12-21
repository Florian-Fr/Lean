module

import TopComb.PLTop.RelRegNbhd

/-! # Axiom audit of the library: relative regular neighbourhoods

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/RelRegNbhd.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

Sublevel balls of a collapsible polyhedron meeting a collared hypersurface (the ball `J` of
Weber's Lemma 5 in Step B of the PL Haefliger–Weber theorem, arXiv:2511.07636, row 77). -/

#check @TopComb.RelRegNbhd.eventually_relSublevel_ball
/-- info: 'TopComb.RelRegNbhd.eventually_relSublevel_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.eventually_relSublevel_ball

#check @TopComb.RelRegNbhd.eventually_relSublevel_properPair
/-- info: 'TopComb.RelRegNbhd.eventually_relSublevel_properPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.eventually_relSublevel_properPair
