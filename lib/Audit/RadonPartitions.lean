import TopComb.RadonPartitions.Boxes
import TopComb.RadonPartitions.DisjointPairs
import TopComb.RadonPartitions.UniqueCommonPartition
import TopComb.RadonPartitions.Values

/-! # Axiom audit of the library: Radon partitions in products of convexity spaces

Source: J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73
(1969), 7–30. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/RadonPartitions.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Products of convexity spaces (formulas (6.2), (6.3))
#check TopComb.RadonPartitions.radonNumber_piConvexity_le_iff

/-- info: 'TopComb.RadonPartitions.radonNumber_piConvexity_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_piConvexity_le_iff

#check TopComb.RadonPartitions.radonNumber_euclideanProduct_le_iff

/-- info: 'TopComb.RadonPartitions.radonNumber_euclideanProduct_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_euclideanProduct_le_iff

#check TopComb.RadonPartitions.radonNumber_euclideanProduct_le_finrank

/-- info: 'TopComb.RadonPartitions.radonNumber_euclideanProduct_le_finrank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_euclideanProduct_le_finrank

#check TopComb.RadonPartitions.radonNumber_euclideanProduct_mono

/-- info: 'TopComb.RadonPartitions.radonNumber_euclideanProduct_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_euclideanProduct_mono

#check TopComb.RadonPartitions.productRadonNumber_le_sum

/-- info: 'TopComb.RadonPartitions.productRadonNumber_le_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_le_sum

#check TopComb.RadonPartitions.productRadonNumber_mono

/-- info: 'TopComb.RadonPartitions.productRadonNumber_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_mono

#check TopComb.RadonPartitions.productRadonNumber_one_factor

/-- info: 'TopComb.RadonPartitions.productRadonNumber_one_factor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_one_factor

-- Hilfssatz 1: distinct supersets and distinct disjoint sets
#check TopComb.RadonPartitions.exists_injective_superset

/-- info: 'TopComb.RadonPartitions.exists_injective_superset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_injective_superset

#check TopComb.RadonPartitions.exists_injective_disjoint

/-- info: 'TopComb.RadonPartitions.exists_injective_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_injective_disjoint

-- Pairs of disjoint sets, and Gallai's lemma
#check TopComb.RadonPartitions.IsInseparable.trans

/-- info: 'TopComb.RadonPartitions.IsInseparable.trans' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.IsInseparable.trans

#check TopComb.RadonPartitions.exists_isMatchingMap_disjoint

/-- info: 'TopComb.RadonPartitions.exists_isMatchingMap_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_isMatchingMap_disjoint

#check TopComb.RadonPartitions.exists_disjoint_pairs

/-- info: 'TopComb.RadonPartitions.exists_disjoint_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_disjoint_pairs

#check TopComb.RadonPartitions.exists_chain_map

/-- info: 'TopComb.RadonPartitions.exists_chain_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_chain_map

-- Satz 3: the Radon number of axis-parallel boxes
#check TopComb.RadonPartitions.boxConvexity_eq

/-- info: 'TopComb.RadonPartitions.boxConvexity_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.boxConvexity_eq

#check TopComb.RadonPartitions.exists_forall_exists_not_isRadonPart

/-- info: 'TopComb.RadonPartitions.exists_forall_exists_not_isRadonPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_forall_exists_not_isRadonPart

#check TopComb.RadonPartitions.radonNumber_boxConvexity_le_iff

/-- info: 'TopComb.RadonPartitions.radonNumber_boxConvexity_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_boxConvexity_le_iff

#check TopComb.RadonPartitions.isLeast_radonNumber_boxConvexity

/-- info: 'TopComb.RadonPartitions.isLeast_radonNumber_boxConvexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.isLeast_radonNumber_boxConvexity

-- Hilfssatz 2: the regions of hyperplanes through the origin
#check TopComb.card_linearSignPatterns_le

/-- info: 'TopComb.card_linearSignPatterns_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_linearSignPatterns_le

#check TopComb.card_linearSignPatterns_eq_iff

/-- info: 'TopComb.card_linearSignPatterns_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_linearSignPatterns_eq_iff

-- Satz 4: the least number of Radon partitions
#check TopComb.RadonPartitions.minRadonPartitions_succ_succ

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_succ_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_succ_succ

#check TopComb.RadonPartitions.minRadonPartitions_of_le

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_of_le

#check TopComb.RadonPartitions.minRadonPartitions_one

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_one

#check TopComb.RadonPartitions.minRadonPartitions_add_two

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_add_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_add_two

#check TopComb.RadonPartitions.minRadonPartitions_le_card

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_le_card

#check TopComb.RadonPartitions.isLeast_minRadonPartitions

/-- info: 'TopComb.RadonPartitions.isLeast_minRadonPartitions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.isLeast_minRadonPartitions

#check TopComb.RadonPartitions.card_radonPartitions_eq_iff

/-- info: 'TopComb.RadonPartitions.card_radonPartitions_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.card_radonPartitions_eq_iff

-- Formulas (8.20) to (8.23)
#check TopComb.RadonPartitions.minRadonPartitions_add_reflect

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_add_reflect' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_add_reflect

#check TopComb.RadonPartitions.minRadonPartitions_two_mul_add_two

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_two_mul_add_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_two_mul_add_two

#check TopComb.RadonPartitions.sum_minRadonPartitions

/-- info: 'TopComb.RadonPartitions.sum_minRadonPartitions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.sum_minRadonPartitions

#check TopComb.RadonPartitions.minRadonPartitions_add_three

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_add_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_add_three

#check TopComb.RadonPartitions.minRadonPartitions_two

/-- info: 'TopComb.RadonPartitions.minRadonPartitions_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.minRadonPartitions_two

-- Two factors (formula (9.1))
#check TopComb.RadonPartitions.exists_unique_common_partition

/-- info: 'TopComb.RadonPartitions.exists_unique_common_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.exists_unique_common_partition

#check TopComb.RadonPartitions.productRadonNumber_two_factors

/-- info: 'TopComb.RadonPartitions.productRadonNumber_two_factors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_two_factors

-- Satz 5: the bound by counting
#check TopComb.RadonPartitions.card_not_isRadonPart_add_le

/-- info: 'TopComb.RadonPartitions.card_not_isRadonPart_add_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.card_not_isRadonPart_add_le

#check TopComb.RadonPartitions.radonNumber_euclideanProduct_le_of_lt

/-- info: 'TopComb.RadonPartitions.radonNumber_euclideanProduct_le_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.radonNumber_euclideanProduct_le_of_lt

#check TopComb.RadonPartitions.productRadonNumber_le_of_lt

/-- info: 'TopComb.RadonPartitions.productRadonNumber_le_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_le_of_lt

#check TopComb.RadonPartitions.two_factors_bound_iff

/-- info: 'TopComb.RadonPartitions.two_factors_bound_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.two_factors_bound_iff

-- Formulas (11.1) to (11.5)
#check TopComb.RadonPartitions.productRadonNumber_one_mul_mul

/-- info: 'TopComb.RadonPartitions.productRadonNumber_one_mul_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_one_mul_mul

#check TopComb.RadonPartitions.productRadonNumber_two_mul_mul

/-- info: 'TopComb.RadonPartitions.productRadonNumber_two_mul_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_two_mul_mul

#check TopComb.RadonPartitions.productRadonNumber_one_one_mul_mul

/-- info: 'TopComb.RadonPartitions.productRadonNumber_one_one_mul_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_one_one_mul_mul

#check TopComb.RadonPartitions.productRadonNumber_one_two_mul_mul

/-- info: 'TopComb.RadonPartitions.productRadonNumber_one_two_mul_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_one_two_mul_mul

#check TopComb.RadonPartitions.productRadonNumber_one_one_one_mul_mul

/-- info: 'TopComb.RadonPartitions.productRadonNumber_one_one_one_mul_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadonPartitions.productRadonNumber_one_one_one_mul_mul
