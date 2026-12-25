import TopComb.Spaces.FullyNormal
import TopComb.Spaces.UncountableProducts

/-! # Axiom audit of the library: paracompactness, full normality and products of metric spaces

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ProductSpaces.lean`. -/

#check TopComb.isFullyNormal_iff_star
/-- info: 'TopComb.isFullyNormal_iff_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullyNormal_iff_star

#check TopComb.isFullyNormal_of_paracompactSpace
/-- info: 'TopComb.isFullyNormal_of_paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullyNormal_of_paracompactSpace

#check TopComb.IsFullyNormal.paracompactSpace
/-- info: 'TopComb.IsFullyNormal.paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullyNormal.paracompactSpace

#check TopComb.isFullyNormal_iff_paracompactSpace
/-- info: 'TopComb.isFullyNormal_iff_paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullyNormal_iff_paracompactSpace

#check TopComb.isFullyNormal_of_pseudoMetricSpace
/-- info: 'TopComb.isFullyNormal_of_pseudoMetricSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullyNormal_of_pseudoMetricSpace

#check TopComb.not_normalSpace_pi_nat
/-- info: 'TopComb.not_normalSpace_pi_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_normalSpace_pi_nat

#check TopComb.countable_of_normalSpace_pi
/-- info: 'TopComb.countable_of_normalSpace_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_of_normalSpace_pi

#check TopComb.countable_not_countablyCompactSpace_of_normalSpace_pi
/-- info: 'TopComb.countable_not_countablyCompactSpace_of_normalSpace_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_not_countablyCompactSpace_of_normalSpace_pi

#check TopComb.normalSpace_pi_iff
/-- info: 'TopComb.normalSpace_pi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalSpace_pi_iff

#check TopComb.paracompactSpace_pi_iff
/-- info: 'TopComb.paracompactSpace_pi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_pi_iff
