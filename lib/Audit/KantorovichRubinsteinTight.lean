import TopComb.Probability.KantorovichRubinsteinTight

/-! # Axiom audit of the library: Kantorovich–Rubinstein duality for tight measures

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/KantorovichRubinsteinTight.lean`.

From D. A. Edwards, *On the Kantorovich–Rubinstein theorem*, Expo. Math. 29 (2011), 387–398. -/

#check TopComb.wassersteinEDist_one_eq_iSup_of_isTight

/-- info: 'TopComb.wassersteinEDist_one_eq_iSup_of_isTight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wassersteinEDist_one_eq_iSup_of_isTight

#check TopComb.exists_lipschitzWith_wassersteinEDist_one_eq

/-- info: 'TopComb.exists_lipschitzWith_wassersteinEDist_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lipschitzWith_wassersteinEDist_one_eq

#check TopComb.exists_isCoupling_eLpNorm_eq_wassersteinEDist_one

/-- info: 'TopComb.exists_isCoupling_eLpNorm_eq_wassersteinEDist_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCoupling_eLpNorm_eq_wassersteinEDist_one

#check TopComb.isLeast_measure_ne_coupling

/-- info: 'TopComb.isLeast_measure_ne_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_measure_ne_coupling

#check TopComb.isLeast_measure_ne_coupling_etvDist

/-- info: 'TopComb.isLeast_measure_ne_coupling_etvDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_measure_ne_coupling_etvDist

#check TopComb.standardBorelSpace_of_sigmaCompactSpace

/-- info: 'TopComb.standardBorelSpace_of_sigmaCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.standardBorelSpace_of_sigmaCompactSpace
