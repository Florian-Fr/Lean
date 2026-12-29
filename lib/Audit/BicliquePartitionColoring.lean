import TopComb.Combinatorics.BicliquePartitionColoring

/-! # Axiom audit of the library: graphs that are unions of complete bipartite graphs

Source: J. Fox, *A note on the Alon-Saks-Seymour problem*, arXiv:2605.28915. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/BicliquePartitionColoring.lean`.
The file imports only the module of the results it checks, not the root `TopComb`. -/

-- Theorem 1, the recursion.
#check TopComb.BicliquePartition.maxChromatic_succ_le

/-- info: 'TopComb.BicliquePartition.maxChromatic_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.maxChromatic_succ_le

-- Theorem 1, the explicit bound.
#check TopComb.BicliquePartition.maxChromatic_le_two_rpow

/-- info: 'TopComb.BicliquePartition.maxChromatic_le_two_rpow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.maxChromatic_le_two_rpow

-- Proposition 1.
#check TopComb.BicliquePartition.maxChromatic_succ_le_half

/-- info: 'TopComb.BicliquePartition.maxChromatic_succ_le_half' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.maxChromatic_succ_le_half

-- The maximum is attained by a finite graph.
#check TopComb.BicliquePartition.exists_chromaticNumber_eq_maxChromatic

/-- info: 'TopComb.BicliquePartition.exists_chromaticNumber_eq_maxChromatic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_chromaticNumber_eq_maxChromatic

-- The maximum bounds the chromatic number of all graphs, finite or not.
#check TopComb.BicliquePartition.HasBicliquePartition.colorable_maxChromatic

/-- info: 'TopComb.BicliquePartition.HasBicliquePartition.colorable_maxChromatic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.HasBicliquePartition.colorable_maxChromatic

-- The value for `k = 0`.
#check TopComb.BicliquePartition.maxChromatic_zero

/-- info: 'TopComb.BicliquePartition.maxChromatic_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.maxChromatic_zero

-- The lower bound from the complete graph.
#check TopComb.BicliquePartition.succ_le_maxChromatic

/-- info: 'TopComb.BicliquePartition.succ_le_maxChromatic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.succ_le_maxChromatic
