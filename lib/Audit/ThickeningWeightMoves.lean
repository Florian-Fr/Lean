module

import TopComb.MetricThickening.WeightMoves

/-! # Axiom audit of the library: moving mass between two points of a finite law

Prints the principal statement and checks that it depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ThickeningWeightMoves.lean`.
The file imports only the module of the result it checks, not the root `TopComb`.

From the formalization of arXiv:1706.04876 (the example for Lemma A.3). -/

#check TopComb.FiniteProbability.dist_le_of_weights_eq

/--
info: 'TopComb.FiniteProbability.dist_le_of_weights_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_le_of_weights_eq
