import TopComb.Convex.TverbergPartitionSizes

/-! # Axiom audit of the library: Tverberg partitions with prescribed sizes of the parts

Source: M. J. White, *On Tverberg partitions*, Israel J. Math. 219 (2017), arXiv:1508.07262. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/TverbergPartitionSizes.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1 and the Proposition on the number of partitions.
#check TopComb.exists_finset_tverbergPartitions_card_parts

/-- info: 'TopComb.exists_finset_tverbergPartitions_card_parts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finset_tverbergPartitions_card_parts

-- Lemma 3.1 and Corollaries 3.2 and 3.3.
#check TopComb.TverbergSizes.hullsMeet_iff

/-- info: 'TopComb.TverbergSizes.hullsMeet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergSizes.hullsMeet_iff

-- Corollary 3.3, the sizes of the classes.
#check TopComb.TverbergSizes.IsGood.card_class

/-- info: 'TopComb.TverbergSizes.IsGood.card_class' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergSizes.IsGood.card_class

-- The number of labeled partitions.
#check TopComb.TverbergSizes.ncard_hullsMeet

/-- info: 'TopComb.TverbergSizes.ncard_hullsMeet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergSizes.ncard_hullsMeet

-- Labeled and unlabeled partitions.
#check TopComb.factorial_mul_ncard_tverbergPartitions

/-- info: 'TopComb.factorial_mul_ncard_tverbergPartitions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorial_mul_ncard_tverbergPartitions
