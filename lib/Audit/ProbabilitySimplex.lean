module

import TopComb.Basic.ProbabilitySimplex

/-! # Axiom audit of the library: the probability simplex

Prints the principal statements of `TopComb/Basic/ProbabilitySimplex.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/ProbabilitySimplex.lean`. The file
imports only the module of the results it checks, not the root `TopComb`. -/

#check TopComb.compact_simplex
/-- info: 'TopComb.compact_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compact_simplex

#check TopComb.convex_simplex
/-- info: 'TopComb.convex_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_simplex

#check TopComb.single_mem_simplex
/-- info: 'TopComb.single_mem_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.single_mem_simplex

#check TopComb.convexHull_range_single_eq_simplex
/-- info: 'TopComb.convexHull_range_single_eq_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexHull_range_single_eq_simplex

#check TopComb.simplexEquivStdSimplex
/-- info: 'TopComb.simplexEquivStdSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexEquivStdSimplex

#check TopComb.range_weights_eq_simplex
/-- info: 'TopComb.range_weights_eq_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_weights_eq_simplex
