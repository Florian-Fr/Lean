import TopComb.FairDivision.KuhnAlgorithm

/-! # Axiom audit of the library: path following and approximate fixed points

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/KuhnAlgorithm.lean`. -/

#check TopComb.exists_isDoorPath
/-- info: 'TopComb.exists_isDoorPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isDoorPath

#check TopComb.KuhnAlgorithm.exists_other_room
/-- info: 'TopComb.KuhnAlgorithm.exists_other_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.exists_other_room

#check TopComb.KuhnAlgorithm.doors_of_room
/-- info: 'TopComb.KuhnAlgorithm.doors_of_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.doors_of_room

#check TopComb.KuhnAlgorithm.exists_isDoorPath
/-- info: 'TopComb.KuhnAlgorithm.exists_isDoorPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.exists_isDoorPath

#check TopComb.KuhnAlgorithm.exists_isLabellingOf
/-- info: 'TopComb.KuhnAlgorithm.exists_isLabellingOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.exists_isLabellingOf

#check TopComb.KuhnAlgorithm.exists_forall_abs_sub_le
/-- info: 'TopComb.KuhnAlgorithm.exists_forall_abs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.exists_forall_abs_sub_le

#check TopComb.KuhnAlgorithm.exists_path_to_approximate_fixed_point
/-- info: 'TopComb.KuhnAlgorithm.exists_path_to_approximate_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuhnAlgorithm.exists_path_to_approximate_fixed_point
