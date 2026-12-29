import TopComb.ColorfulCaratheodory.PositiveCircuitIndep

/-! # Axiom audit of the library: Positive circuits that are independent in a matroid

Source: A. F. Holmsen, *A combinatorial version of the colorful Carathéodory theorem*,
arXiv:1305.3960. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/PositiveCircuitIndep.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1.3.
#check TopComb.OrientedMatroid.exists_isPosCircuit_indep

/-- info: 'TopComb.OrientedMatroid.exists_isPosCircuit_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_isPosCircuit_indep

-- Theorem 1.3, a bound for the rank of the oriented matroid.
#check TopComb.OrientedMatroid.exists_indep_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_indep_containsPosCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_indep_containsPosCircuit

-- Theorem 1.2.
#check TopComb.exists_mem_convexHull_range_of_forall_lt

/-- info: 'TopComb.exists_mem_convexHull_range_of_forall_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_convexHull_range_of_forall_lt

-- Theorem 1.2 for oriented matroids.
#check TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise

/-- info: 'TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise

-- Positive circuits are circuits of the underlying matroid.
#check TopComb.OrientedMatroid.IsPosCircuit.isCircuit

/-- info: 'TopComb.OrientedMatroid.IsPosCircuit.isCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsPosCircuit.isCircuit
