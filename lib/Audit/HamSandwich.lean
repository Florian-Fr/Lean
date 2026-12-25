module

import TopComb.MassPartition.HamSandwich

/-! # Axiom audit of the library: the ham sandwich theorem

Prints the statements of `TopComb/MassPartition/HamSandwich.lean` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HamSandwich.lean`. The file imports only the module of the
results it checks, not the root `TopComb`. -/

#check TopComb.MassPartition.exists_hyperplane_bisecting
/-- info: 'TopComb.MassPartition.exists_hyperplane_bisecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisecting

#check TopComb.MassPartition.exists_hyperplane_bisecting_of_absolutelyContinuous
/-- info: 'TopComb.MassPartition.exists_hyperplane_bisecting_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisecting_of_absolutelyContinuous
