import TopComb.Tverberg.EpsilonPartitions

/-! # Axiom audit of the library: Tverberg partitions as weak epsilon-nets

Source: P. Soberón, *Tverberg partitions as weak epsilon-nets*, arXiv:1711.11496. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/TverbergEpsilonPartitions.lean`. The file imports only the modules of the results it checks,
not the root `TopComb`. -/

-- Theorem 1.3, the least number of partitions.
#check TopComb.isLeast_card_epsilon_tverberg

/-- info: 'TopComb.isLeast_card_epsilon_tverberg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_card_epsilon_tverberg

-- Theorem 1.3, the partitions.
#check TopComb.exists_epsilon_tverberg

/-- info: 'TopComb.exists_epsilon_tverberg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_tverberg

-- Theorem 1.3, the lower bound for every set and all partitions.
#check TopComb.exists_subset_forall_iInter_convexHull_eq_empty

/-- info: 'TopComb.exists_subset_forall_iInter_convexHull_eq_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subset_forall_iInter_convexHull_eq_empty

-- Theorem 2.3, the least number of transversals.
#check TopComb.isLeast_card_epsilon_transversals

/-- info: 'TopComb.isLeast_card_epsilon_transversals' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_card_epsilon_transversals

-- Theorem 2.3, the transversals.
#check TopComb.exists_epsilon_transversals

/-- info: 'TopComb.exists_epsilon_transversals' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_transversals

-- Theorem 2.3, the lower bound for spaces of dimension at least `r - 1`.
#check TopComb.exists_forall_zero_notMem_convexHull

/-- info: 'TopComb.exists_forall_zero_notMem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_zero_notMem_convexHull

-- Transversals in low dimensions.
#check TopComb.exists_epsilon_transversals_of_finrank

/-- info: 'TopComb.exists_epsilon_transversals_of_finrank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_transversals_of_finrank

-- The colorful theorem for partitions.
#check TopComb.exists_epsilon_colorful_tverberg

/-- info: 'TopComb.exists_epsilon_colorful_tverberg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_colorful_tverberg

-- The colorful theorem for partitions, for a given number of partitions.
#check TopComb.exists_epsilon_colorful_tverberg_of_pow_lt

/-- info: 'TopComb.exists_epsilon_colorful_tverberg_of_pow_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_colorful_tverberg_of_pow_lt

-- The colorful theorem for blocks.
#check TopComb.exists_epsilon_colorful_transversals

/-- info: 'TopComb.exists_epsilon_colorful_transversals' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_epsilon_colorful_transversals

-- Permutations that agree nowhere with a map.
#check TopComb.card_forall_ne_le_numDerangements

/-- info: 'TopComb.card_forall_ne_le_numDerangements' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_forall_ne_le_numDerangements

-- The selections.
#check TopComb.exists_selections

/-- info: 'TopComb.exists_selections' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_selections

-- The number of the partitions in terms of logarithms.
#check TopComb.sub_one_div_pow_lt_iff

/-- info: 'TopComb.sub_one_div_pow_lt_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sub_one_div_pow_lt_iff
