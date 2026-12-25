import TopComb.GromovHausdorff.Ultrametric

/-! # Axiom audit of the library: Gromov–Hausdorff distances to simplexes

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/GromovHausdorffSimplex.lean`. -/

#check TopComb.two_mul_correspondenceEGHDist_of_unique
/-- info: 'TopComb.two_mul_correspondenceEGHDist_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_of_unique

#check TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt
/-- info: 'TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt

#check TopComb.two_mul_correspondenceEGHDist_simplex
/-- info: 'TopComb.two_mul_correspondenceEGHDist_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_simplex

#check TopComb.two_mul_correspondenceEGHDist_simplex_extreme
/-- info: 'TopComb.two_mul_correspondenceEGHDist_simplex_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_simplex_extreme

#check TopComb.exists_isMinSpanningTree
/-- info: 'TopComb.exists_isMinSpanningTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMinSpanningTree

#check TopComb.exists_antitone_edgeLength
/-- info: 'TopComb.exists_antitone_edgeLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_antitone_edgeLength

#check TopComb.isUltrametricDist_iff_isGreatest_edgeLength
/-- info: 'TopComb.isUltrametricDist_iff_isGreatest_edgeLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUltrametricDist_iff_isGreatest_edgeLength

#check TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric
/-- info: 'TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric

#check TopComb.diam_eq_spectrumLength_one
/-- info: 'TopComb.diam_eq_spectrumLength_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diam_eq_spectrumLength_one
