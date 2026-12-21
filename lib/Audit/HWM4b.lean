module

import TopComb.HW.FKTGeneric
import TopComb.HW.FKTScaffold
import TopComb.HW.FKTTrace
import TopComb.HW.FKTConeNbhd
import TopComb.HW.FKTW12

/-! # Axiom audit of the library: Step B of Weber's theorem, subdivision and vertex genericity

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWM4b.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1): subdivision and
vertex genericity, and the pieces of Weber's route that give Step B from the hypothesis
`WeberProp7Stmt` (the scaffold, the traces, the conical neighbourhood and the ball `N`). -/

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

#check @TopComb.HW.exists_cone_nbhd_vertex
/-- info: 'TopComb.HW.exists_cone_nbhd_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_cone_nbhd_vertex

#check @TopComb.HW.exists_cone_nbhd_of_weber
/-- info: 'TopComb.HW.exists_cone_nbhd_of_weber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_cone_nbhd_of_weber

#check @TopComb.HW.TubeFrame
#check @TopComb.HW.TubeFrame.gauge
#check @TopComb.HW.FarCond

#check @TopComb.HW.exists_cone_of_gauge
/-- info: 'TopComb.HW.exists_cone_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_cone_of_gauge

#check @TopComb.HW.exists_tubeFrame
/-- info: 'TopComb.HW.exists_tubeFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tubeFrame

#check @TopComb.HW.TubeFrame.isGaugeAt
/-- info: 'TopComb.HW.TubeFrame.isGaugeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isGaugeAt

#check @TopComb.HW.TubeFrame.gauge_eq_one_iff
/-- info: 'TopComb.HW.TubeFrame.gauge_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.gauge_eq_one_iff

#check @TopComb.HW.TubeFrame.bijOn_link
/-- info: 'TopComb.HW.TubeFrame.bijOn_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.bijOn_link

#check @TopComb.HW.TubeFrame.exists_delta
/-- info: 'TopComb.HW.TubeFrame.exists_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.exists_delta

#check @TopComb.HW.exists_tube_far
/-- info: 'TopComb.HW.exists_tube_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tube_far

#check @TopComb.HW.exists_tube_nbhd
/-- info: 'TopComb.HW.exists_tube_nbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tube_nbhd

#check @TopComb.HW.exists_tubeFrame_of_injOn
/-- info: 'TopComb.HW.exists_tubeFrame_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tubeFrame_of_injOn

#check @TopComb.HW.gauge_le_one_iff_mem_homothety
/-- info: 'TopComb.HW.gauge_le_one_iff_mem_homothety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.gauge_le_one_iff_mem_homothety

#check @TopComb.HW.gauge_eq_one_iff_mem_homothety
/-- info: 'TopComb.HW.gauge_eq_one_iff_mem_homothety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.gauge_eq_one_iff_mem_homothety

#check @TopComb.HW.slice_cone
/-- info: 'TopComb.HW.slice_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.slice_cone

#check @TopComb.HW.exists_tube_nbhd_of_weber
/-- info: 'TopComb.HW.exists_tube_nbhd_of_weber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tube_nbhd_of_weber

#check @TopComb.HW.mem_convexHull_of_link
/-- info: 'TopComb.HW.mem_convexHull_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_convexHull_of_link

#check @TopComb.HW.join_form
/-- info: 'TopComb.HW.join_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.join_form

#check @TopComb.HW.join_form_of_mem
/-- info: 'TopComb.HW.join_form_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.join_form_of_mem

#check @TopComb.HW.bijOn_linkMap
/-- info: 'TopComb.HW.bijOn_linkMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.bijOn_linkMap
