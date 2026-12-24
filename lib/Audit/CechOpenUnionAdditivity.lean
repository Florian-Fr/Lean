module

import TopComb.Cech.OpenUnionAdditivity

/-! # Axiom audit of the library: Čech cohomology of disjoint unions of open sets

Prints the statements of `TopComb.Cech.OpenUnionAdditivity` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechOpenUnionAdditivity.lean`. -/

#check TopComb.Smith.eq_zero_of_forall_restrict_family
/-- info: 'TopComb.Smith.eq_zero_of_forall_restrict_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.eq_zero_of_forall_restrict_family

#check TopComb.Cech.exists_projection_eq_zero
/-- info: 'TopComb.Cech.exists_projection_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_projection_eq_zero

#check TopComb.Cech.eq_zero_of_forall_restrict_open
/-- info: 'TopComb.Cech.eq_zero_of_forall_restrict_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_forall_restrict_open
