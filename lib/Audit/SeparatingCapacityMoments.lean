import TopComb.Combinatorics.SeparatingCapacityMoments

/-! # Axiom audit: expected numbers for separable dichotomies

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SeparatingCapacityMoments.lean`.

Source: T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities
with applications in pattern recognition*, IEEE Trans. Electronic Computers EC-14 (1965),
326–334. -/

#check TopComb.averageExtreme
#check TopComb.tendsto_averageExtreme
#check TopComb.tendsto_averageExtreme_of_le_two
#check TopComb.tendsto_averageExtreme_of_two_le
#check TopComb.separableCount_div_sub_succ
#check TopComb.hasSum_mul_separableCount_sub
#check TopComb.sum_mul_separableCount_sub_pred

/-- info: 'TopComb.averageExtreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.averageExtreme

/-- info: 'TopComb.tendsto_averageExtreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_averageExtreme

/-- info: 'TopComb.tendsto_averageExtreme_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_averageExtreme_of_le_two

/-- info: 'TopComb.tendsto_averageExtreme_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_averageExtreme_of_two_le

/-- info: 'TopComb.separableCount_div_sub_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.separableCount_div_sub_succ

/-- info: 'TopComb.hasSum_mul_separableCount_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasSum_mul_separableCount_sub

/-- info: 'TopComb.sum_mul_separableCount_sub_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sum_mul_separableCount_sub_pred
