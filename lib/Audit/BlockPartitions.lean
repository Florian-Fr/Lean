import TopComb.BlockPartitions.Infinite
import TopComb.BlockPartitions.Nonexpanding

/-! # Axiom audit of the library: partitions of sequences into blocks of almost equal size

Source: I. Bárány, V. S. Grinberg, *Block Partitions of Sequences*, arXiv:1308.2452. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/BlockPartitions.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Every element lies in exactly one block of a finite partition.
#check TopComb.BlockPartitions.IsBlockPartition.existsUnique_mem

/-- info: 'TopComb.BlockPartitions.IsBlockPartition.existsUnique_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.IsBlockPartition.existsUnique_mem

-- Theorem 2.1: numbers in `[0, 1]`, block sums that differ by at most one.
#check TopComb.BlockPartitions.exists_blockSum_le_add_one

/-- info: 'TopComb.BlockPartitions.exists_blockSum_le_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_blockSum_le_add_one

-- Remarks after Theorem 2.1: the constant one is best possible, and there are no empty blocks for
-- large sums.
#check TopComb.BlockPartitions.exists_blockSum_one_add_one_le

/-- info: 'TopComb.BlockPartitions.exists_blockSum_one_add_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_blockSum_one_add_one_le

#check TopComb.BlockPartitions.lt_succ_of_blockSum_le_add_one

/-- info: 'TopComb.BlockPartitions.lt_succ_of_blockSum_le_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.lt_succ_of_blockSum_le_add_one

-- Theorem 2.4: numbers `a m ≤ 1` with nonnegative sum.
#check TopComb.BlockPartitions.exists_blockSum_le_add_one_of_sum_nonneg

/-- info: 'TopComb.BlockPartitions.exists_blockSum_le_add_one_of_sum_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_blockSum_le_add_one_of_sum_nonneg

-- Lemma 2.5: partition into blocks with sums in `[0, 1]`.
#check TopComb.BlockPartitions.exists_blockSum_mem_Icc

/-- info: 'TopComb.BlockPartitions.exists_blockSum_mem_Icc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_blockSum_mem_Icc

-- Corollary 2.6: numbers in `[-1, 1]`.
#check TopComb.BlockPartitions.exists_blockSum_le_add_one_of_abs_le_one

/-- info: 'TopComb.BlockPartitions.exists_blockSum_le_add_one_of_abs_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_blockSum_le_add_one_of_abs_le_one

-- Every element lies in exactly one block of an infinite partition.
#check TopComb.BlockPartitions.IsInfiniteBlockPartition.existsUnique_mem

/-- info: 'TopComb.BlockPartitions.IsInfiniteBlockPartition.existsUnique_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.IsInfiniteBlockPartition.existsUnique_mem

-- Theorem 3.1: infinite sequences of numbers in `[0, 1]`.
#check TopComb.BlockPartitions.exists_isBalancedAround

/-- info: 'TopComb.BlockPartitions.exists_isBalancedAround' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_isBalancedAround

-- Remark before Theorem 3.1: convergent sums.
#check TopComb.BlockPartitions.not_isBalancedAround_of_summable

/-- info: 'TopComb.BlockPartitions.not_isBalancedAround_of_summable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.not_isBalancedAround_of_summable

-- Theorem 3.2: infinite sequences of numbers `a m ≤ 1`.
#check TopComb.BlockPartitions.exists_isBalancedAround_of_le_one

/-- info: 'TopComb.BlockPartitions.exists_isBalancedAround_of_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_isBalancedAround_of_le_one

-- Theorem 4.1: functions of blocks that grow by at most one.
#check TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_one

/-- info: 'TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_one

-- Example after Theorem 4.1: `ℓ_p` norms of sums of nonnegative vectors.
#check TopComb.BlockPartitions.exists_norm_blockSum_le_add_one

/-- info: 'TopComb.BlockPartitions.exists_norm_blockSum_le_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_norm_blockSum_le_add_one

-- Theorem 4.2: functions of blocks that change by at most one.
#check TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_two

/-- info: 'TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_two

-- Norms of sums of vectors in an arbitrary normed space.
#check TopComb.BlockPartitions.exists_abs_norm_blockSum_sub_le_two

/-- info: 'TopComb.BlockPartitions.exists_abs_norm_blockSum_sub_le_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPartitions.exists_abs_norm_blockSum_sub_le_two

-- Lemma 4.3: a continuous map of the simplex to itself that preserves the faces is surjective.
#check TopComb.FairDivision.simplex_surjective

/-- info: 'TopComb.FairDivision.simplex_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.simplex_surjective
