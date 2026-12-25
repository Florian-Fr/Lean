import TopComb.GromovHausdorff.RegularPolygon

/-! # Axiom audit of the library: Gromov–Hausdorff distances between regular polygons

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/GromovHausdorffRegularPolygon.lean`. -/

#check TopComb.correspondenceEGHDist_regularPolygon_of_dvd
/-- info: 'TopComb.correspondenceEGHDist_regularPolygon_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_regularPolygon_of_dvd

#check TopComb.correspondenceEGHDist_regularPolygon_two
/-- info: 'TopComb.correspondenceEGHDist_regularPolygon_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_regularPolygon_two

#check TopComb.correspondenceEGHDist_regularPolygon_three
/-- info: 'TopComb.correspondenceEGHDist_regularPolygon_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_regularPolygon_three
