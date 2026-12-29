import TopComb.AbstractConvexity.UnionsOfConvexSetsBounds

/-! # Axiom audit of the library: Theorems of Radon and Tverberg for unions of convex sets

Source: N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for
unions of convex sets*, arXiv:2506.17777. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/UnionsOfConvexSets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.5, the least number for two parts.
#check TopComb.AbstractConvexity.unionPartitionNumber_two_le

/-- info: 'TopComb.AbstractConvexity.unionPartitionNumber_two_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.unionPartitionNumber_two_le

-- Theorem 1.5, the partitions.
#check TopComb.AbstractConvexity.hasUnionPartition_two_ofModule

/-- info: 'TopComb.AbstractConvexity.hasUnionPartition_two_ofModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.hasUnionPartition_two_ofModule

-- Theorem 1.6, the least number for `r` parts.
#check TopComb.AbstractConvexity.unionPartitionNumber_le

/-- info: 'TopComb.AbstractConvexity.unionPartitionNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.unionPartitionNumber_le

-- Theorem 1.6, the partitions.
#check TopComb.AbstractConvexity.hasUnionPartition_ofModule

/-- info: 'TopComb.AbstractConvexity.hasUnionPartition_ofModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.hasUnionPartition_ofModule

-- Theorem 1.9, convexity spaces and two parts.
#check TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two

/-- info: 'TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two

-- Theorem 1.10, convexity spaces and `r` parts.
#check TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le

-- The bound in terms of the dimension of the halfspaces.
#check TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition

/-- info: 'TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition

-- The case of convex sets.
#check TopComb.AbstractConvexity.hasUnionPartition_one_iff

/-- info: 'TopComb.AbstractConvexity.hasUnionPartition_one_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.hasUnionPartition_one_iff

-- Remark 2.2, the case of two parts.
#check TopComb.VCDimension.isPartitionShattered_two_iff

/-- info: 'TopComb.VCDimension.isPartitionShattered_two_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.isPartitionShattered_two_iff

-- Remark 2.6, monotonicity in the number of parts.
#check TopComb.VCDimension.IsPartitionShattered.mono_right

/-- info: 'TopComb.VCDimension.IsPartitionShattered.mono_right' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.IsPartitionShattered.mono_right

-- Lemma 2.7, the upper bound for shattered sets.
#check TopComb.VCDimension.IsPartitionShattered.card_le

/-- info: 'TopComb.VCDimension.IsPartitionShattered.card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.IsPartitionShattered.card_le

-- Lemma 2.7, an example with many elements.
#check TopComb.VCDimension.exists_isPartitionShattered

/-- info: 'TopComb.VCDimension.exists_isPartitionShattered' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.exists_isPartitionShattered

-- Lemma 2.8, the number of the realizable partitions.
#check TopComb.VCDimension.card_realizable_le

/-- info: 'TopComb.VCDimension.card_realizable_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_realizable_le

-- Lemma 4.1, separation of unions of convex sets.
#check TopComb.AbstractConvexity.SeparatesConvexSets.exists_unions_of_polytopes

/-- info: 'TopComb.AbstractConvexity.SeparatesConvexSets.exists_unions_of_polytopes'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.SeparatesConvexSets.exists_unions_of_polytopes

-- Theorem 5.4, the bound for the line.
#check TopComb.AbstractConvexity.unionPartitionNumber_line_le

/-- info: 'TopComb.AbstractConvexity.unionPartitionNumber_line_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.unionPartitionNumber_line_le

-- Proposition 5.6, the lower bound.
#check TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber

/-- info: 'TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber
