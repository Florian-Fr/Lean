module

import TopComb.HW.Trace
import TopComb.HW.PWZ
import TopComb.HW.PWZStmt

/-! # Axiom audit of the library: the PWZ embedding step for Weber's theorem

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWM1.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

For the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1):
`PWZStdWRStmt` (`PWZStdStmt` with the range `3q + 3 ≤ 2(p + c)`) and the generic
cones `TraceGPStmt`. -/

#check @TopComb.HW.PWZStdStmt
#check @TopComb.HW.PWZStdWRStmt
#check TopComb.HW.pwzStdWR
/-- info: 'TopComb.HW.pwzStdWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.pwzStdWR

#check @TopComb.HW.pwz_core
/-- info: 'TopComb.HW.pwz_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.pwz_core

#check @TopComb.HW.exists_prep
/-- info: 'TopComb.HW.exists_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_prep

#check @TopComb.HW.exists_cones
/-- info: 'TopComb.HW.exists_cones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_cones

#check @TopComb.HW.exists_emb_of_cones
/-- info: 'TopComb.HW.exists_emb_of_cones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_emb_of_cones

#check @TopComb.HW.TraceGPStmt
#check TopComb.HW.traceGP
/-- info: 'TopComb.HW.traceGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.traceGP

#check @TopComb.HW.isConeInjective_of_not_mem_sup
/-- info: 'TopComb.HW.isConeInjective_of_not_mem_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isConeInjective_of_not_mem_sup

#check @TopComb.HW.coneSet_inter_subset
/-- info: 'TopComb.HW.coneSet_inter_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.coneSet_inter_subset
