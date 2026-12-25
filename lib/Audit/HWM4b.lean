module

import TopComb.HW.FKTGeneric
import TopComb.HW.FKTScaffold
import TopComb.HW.FKTTrace

/-! # Axiom audit of the library: Step B of Weber's theorem, subdivision and vertex genericity

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWM4b.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1): subdivision and
vertex genericity, the scaffold (Step B from the hypothesis `WeberProp7Stmt`) and the traces. -/

#check @TopComb.HW.exists_subdiv_affOn
/-- info: 'TopComb.HW.exists_subdiv_affOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_subdiv_affOn

#check @TopComb.HW.exists_vertexGeneric_approx
/-- info: 'TopComb.HW.exists_vertexGeneric_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_vertexGeneric_approx

#check @TopComb.HW.exists_generic_nondegAE
/-- info: 'TopComb.HW.exists_generic_nondegAE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_generic_nondegAE

#check @TopComb.HW.eq_of_vertexGeneric
/-- info: 'TopComb.HW.eq_of_vertexGeneric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eq_of_vertexGeneric

#check @TopComb.HW.eq_of_vertexGeneric_of_disjoint
/-- info: 'TopComb.HW.eq_of_vertexGeneric_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eq_of_vertexGeneric_of_disjoint

#check @TopComb.HW.exists_plEmb_of_two_mul_add_one_le
/-- info: 'TopComb.HW.exists_plEmb_of_two_mul_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_plEmb_of_two_mul_add_one_le

#check @TopComb.HW.injOn_union_of_clean
/-- info: 'TopComb.HW.injOn_union_of_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_union_of_clean

#check @TopComb.HW.weberAdd_of_prop7
/-- info: 'TopComb.HW.weberAdd_of_prop7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberAdd_of_prop7

#check @TopComb.HW.exists_plEmb_of_weberAdd
/-- info: 'TopComb.HW.exists_plEmb_of_weberAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_plEmb_of_weberAdd

#check @TopComb.HW.WeberProp7Stmt
#check @TopComb.HW.WeberAddStmt
#check @TopComb.HW.exists_plEmb_of_prop7
/-- info: 'TopComb.HW.exists_plEmb_of_prop7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_plEmb_of_prop7

#check @TopComb.HW.mem_openFace_of_double
/-- info: 'TopComb.HW.mem_openFace_of_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_openFace_of_double

#check @TopComb.HW.exists_trace_in_convex
/-- info: 'TopComb.HW.exists_trace_in_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_in_convex
