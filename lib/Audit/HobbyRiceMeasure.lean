import TopComb.HobbyRice.Measure

/-! # Axiom audit of the library: the Hobby–Rice theorem for finite nonatomic measures

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HobbyRiceMeasure.lean`.

From C. R. Hobby and J. R. Rice, *A moment problem in L₁ approximation*, Proc. Amer. Math. Soc. 16
(1965), 665–670. -/

#check TopComb.exists_cuts_of_counter

/-- info: 'TopComb.exists_cuts_of_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cuts_of_counter

#check TopComb.hobby_rice_measure_line

/-- info: 'TopComb.hobby_rice_measure_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_measure_line

#check TopComb.hobby_rice_measure_counter

/-- info: 'TopComb.hobby_rice_measure_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_measure_counter

#check TopComb.hobby_rice_measure

/-- info: 'TopComb.hobby_rice_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_measure

#check TopComb.hobby_rice_measure_of_borel_le

/-- info: 'TopComb.hobby_rice_measure_of_borel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_measure_of_borel_le
