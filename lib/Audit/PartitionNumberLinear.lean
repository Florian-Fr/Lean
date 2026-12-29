import TopComb.AbstractConvexity.PartitionNumberLinear

/-! # Axiom audit of the library: partition numbers of convexity spaces grow linearly

Source: D. Pálvölgyi, *Radon numbers grow linearly*, arXiv:1912.02239. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/PartitionNumberLinear.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1, for families of points.
#check TopComb.AbstractConvexity.exists_partitionBound_mul

/-- info: 'TopComb.AbstractConvexity.exists_partitionBound_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_partitionBound_mul

-- Theorem 1, for the partition numbers.
#check TopComb.AbstractConvexity.exists_partitionNumber_le_mul

/-- info: 'TopComb.AbstractConvexity.exists_partitionNumber_le_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_partitionNumber_le_mul

-- Theorem 1, for sets of points.
#check TopComb.AbstractConvexity.exists_radonNumber_le_mul

/-- info: 'TopComb.AbstractConvexity.exists_radonNumber_le_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_radonNumber_le_mul

-- Section 2, disjoint members of a dense uniform family.
#check TopComb.exists_pairwiseDisjoint_of_lt_card

/-- info: 'TopComb.exists_pairwiseDisjoint_of_lt_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairwiseDisjoint_of_lt_card

-- The fractional Helly theorem of Holmsen and Lee.
#check TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le

-- The selection lemma for convexity spaces.
#check TopComb.AbstractConvexity.PartitionBound.hasSelection

/-- info: 'TopComb.AbstractConvexity.PartitionBound.hasSelection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.PartitionBound.hasSelection
