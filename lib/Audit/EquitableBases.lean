import TopComb.EquitableBases.CompleteGraphFour
import TopComb.EquitableBases.FairDivision

/-! # Axiom audit of the library: equitable partitions into bases

Source: H. Akrami, S. Liu, R. Raj, L. A. Végh, *Matroids are Equitable*, arXiv:2507.12100. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/EquitableBases.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

-- Theorem 1.1, matroids are equitable.
#check TopComb.EquitableBases.exists_partition_floor_le_ncard_inter_le_ceil

/-- info: 'TopComb.EquitableBases.exists_partition_floor_le_ncard_inter_le_ceil' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.exists_partition_floor_le_ncard_inter_le_ceil

-- Theorem 1.1 for any union of disjoint bases.
#check TopComb.EquitableBases.IsBasePartition.exists_floor_le_ncard_inter_le_ceil

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_floor_le_ncard_inter_le_ceil'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_floor_le_ncard_inter_le_ceil

-- Corollary 1.2, two bases and two sets.
#check TopComb.EquitableBases.exists_two_bases_two_sets

/-- info: 'TopComb.EquitableBases.exists_two_bases_two_sets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.exists_two_bases_two_sets

-- Theorem 1.4, exchangeable sets.
#check TopComb.EquitableBases.exists_exchangeable_set

/-- info: 'TopComb.EquitableBases.exists_exchangeable_set' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.exists_exchangeable_set

-- Theorem 4.1, two sets.
#check TopComb.EquitableBases.exists_partition_two_sets

/-- info: 'TopComb.EquitableBases.exists_partition_two_sets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.exists_partition_two_sets

-- Theorem 4.1, the pairs of numbers.
#check TopComb.EquitableBases.exists_pairs_of_abs_sub_le

/-- info: 'TopComb.EquitableBases.exists_pairs_of_abs_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.exists_pairs_of_abs_sub_le

-- Example 4.3, the complete graph with four vertices.
#check TopComb.EquitableBases.completeGraph_four_two_sets

/-- info: 'TopComb.EquitableBases.completeGraph_four_two_sets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.completeGraph_four_two_sets

-- Corollary 1.8, a common binary valuation.
#check TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_binary

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_binary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_binary

-- Theorem 1.9, a common valuation with three values.
#check TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_three_values

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_three_values' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_three_values

-- Corollary 5.2, two agents.
#check TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_two_agents

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_two_agents' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_two_agents

-- Corollary 1.11, the maximin share for a binary valuation.
#check TopComb.EquitableBases.IsBasePartition.maximinShare_eq_floor

/-- info: 'TopComb.EquitableBases.IsBasePartition.maximinShare_eq_floor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.maximinShare_eq_floor

-- The maximin share for a valuation with two values.
#check TopComb.EquitableBases.IsBasePartition.maximinShare_eq

/-- info: 'TopComb.EquitableBases.IsBasePartition.maximinShare_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.maximinShare_eq

-- Theorem 1.12, maximin share allocations.
#check TopComb.EquitableBases.IsBasePartition.exists_maximinShare_le

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_maximinShare_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_maximinShare_le

-- An allocation with a prescribed set for every agent.
#check TopComb.EquitableBases.IsBasePartition.exists_forall_div_le

/-- info: 'TopComb.EquitableBases.IsBasePartition.exists_forall_div_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquitableBases.IsBasePartition.exists_forall_div_le
