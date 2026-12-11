module

import FairDivisionKKM

/-! # Axiom audit

Checks that every result of arXiv:1701.04955 formalized here depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit.lean`. -/

#check FairDivisionKKM.corollary_3_4
/-- info: 'FairDivisionKKM.corollary_3_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_4

#check FairDivisionKKM.theorem_3_6
/-- info: 'FairDivisionKKM.theorem_3_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_6

#check FairDivisionKKM.corollary_3_7
/-- info: 'FairDivisionKKM.corollary_3_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_7

#check FairDivisionKKM.theorem_3_8
/-- info: 'FairDivisionKKM.theorem_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_8

#check FairDivisionKKM.corollary_3_9
/-- info: 'FairDivisionKKM.corollary_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_9
