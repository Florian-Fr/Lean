import TopComb.BorsukPartition.ExplicitDimensions
import TopComb.BorsukPartition.Growth

/-! # Axiom audit of the library: Partitions into parts of smaller diameter

Source: J. Kahn, G. Kalai, *A counterexample to Borsuk's conjecture*, arXiv:math/9307229. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/BorsukPartition.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- The theorem of Frankl and Wilson for subsets with half of the elements.
#check TopComb.BorsukPartition.card_le_two_mul_choose

/-- info: 'TopComb.BorsukPartition.card_le_two_mul_choose' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.card_le_two_mul_choose

-- The same for families through a fixed element.
#check TopComb.BorsukPartition.card_le_choose_of_forall_mem

/-- info: 'TopComb.BorsukPartition.card_le_choose_of_forall_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.card_le_choose_of_forall_mem

-- The number `f(d)` is defined.
#check TopComb.BorsukPartition.exists_forall_isPartitionedIntoSmaller

/-- info: 'TopComb.BorsukPartition.exists_forall_isPartitionedIntoSmaller' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.exists_forall_isPartitionedIntoSmaller

-- The finite set of Section 2.
#check TopComb.BorsukPartition.exists_finset_card_le_choose

/-- info: 'TopComb.BorsukPartition.exists_finset_card_le_choose' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.exists_finset_card_le_choose

-- The lower bound of Section 2.
#check TopComb.BorsukPartition.choose_div_le_euclideanBorsukNumber

/-- info: 'TopComb.BorsukPartition.choose_div_le_euclideanBorsukNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.choose_div_le_euclideanBorsukNumber

-- Remark 1 for finite sets and covers.
#check TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller

/-- info: 'TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller

-- Remark 1 in dimension 1325.
#check TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325

/-- info: 'TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325

-- Remark 1 in all dimensions larger than 2014.
#check TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt

/-- info: 'TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt

-- Theorem 1 for finite sets and covers.
#check TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le

/-- info: 'TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le

-- Theorem 1.
#check TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber

/-- info: 'TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber
