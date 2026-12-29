import TopComb.Combinatorics.CliqueIndependentSet

/-! # Axiom audit of the library: chromatic numbers and partitions into complete bipartite graphs

Source: H. Huang, B. Sudakov, *A counterexample to the Alon–Saks–Seymour conjecture and related
problems*, arXiv:1002.4687. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/AlonSaksSeymour.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.2.
#check TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le

/-- info: 'TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le

-- Conjecture 1.1 does not hold.
#check TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt

/-- info: 'TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt

-- Proposition 2.1.
#check TopComb.BicliquePartition.indepNum_comparisonGraph_le

/-- info: 'TopComb.BicliquePartition.indepNum_comparisonGraph_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.indepNum_comparisonGraph_le

-- Corollary 2.2.
#check TopComb.BicliquePartition.pow_le_chromaticNumber_comparisonGraph

/-- info: 'TopComb.BicliquePartition.pow_le_chromaticNumber_comparisonGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.pow_le_chromaticNumber_comparisonGraph

-- Proposition 2.3.
#check TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le

/-- info: 'TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le

-- Proposition 2.3, the partition.
#check TopComb.BicliquePartition.exists_isBicliquePartition_comparisonGraph

/-- info: 'TopComb.BicliquePartition.exists_isBicliquePartition_comparisonGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_isBicliquePartition_comparisonGraph

-- Proposition 3.1.
#check TopComb.BicliquePartition.card_le_of_isBicliqueCovering

/-- info: 'TopComb.BicliquePartition.card_le_of_isBicliqueCovering' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.card_le_of_isBicliqueCovering

-- Proposition 3.1 for the covering number.
#check TopComb.BicliquePartition.card_le_bicliqueCoverNumber

/-- info: 'TopComb.BicliquePartition.card_le_bicliqueCoverNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.card_le_bicliqueCoverNumber

-- Section 3, the order of the lower bound.
#check TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow

/-- info: 'TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow

-- The theorem of Graham and Pollak.
#check TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one

/-- info: 'TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one

-- Question 3.2.
#check TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt

/-- info: 'TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt

-- Claim 3.3.
#check TopComb.BicliquePartition.indepNum_orPower_le

/-- info: 'TopComb.BicliquePartition.indepNum_orPower_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.indepNum_orPower_le

-- Corollary 3.4.
#check TopComb.BicliquePartition.pow_le_chromaticNumber_orPower

/-- info: 'TopComb.BicliquePartition.pow_le_chromaticNumber_orPower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.pow_le_chromaticNumber_orPower

-- Claim 3.5.
#check TopComb.BicliquePartition.bicliqueCoverNumber_orPower_le

/-- info: 'TopComb.BicliquePartition.bicliqueCoverNumber_orPower_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.bicliqueCoverNumber_orPower_le

-- Claim 3.6.
#check TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le

/-- info: 'TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le

-- Theorem 4.1.
#check TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity

/-- info: 'TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity

-- Section 4, the theorem of Alon and Haviv.
#check TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le

/-- info: 'TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le' depends on
axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le

-- Claim 4.2.
#check TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le

/-- info: 'TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le

-- The partition number is attained.
#check TopComb.BicliquePartition.hasBicliquePartition_bicliquePartitionNumber

/-- info: 'TopComb.BicliquePartition.hasBicliquePartition_bicliquePartitionNumber' depends on
axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.hasBicliquePartition_bicliquePartitionNumber

-- The covering number is attained.
#check TopComb.BicliquePartition.exists_isBicliqueCovering

/-- info: 'TopComb.BicliquePartition.exists_isBicliqueCovering' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_isBicliqueCovering

-- The number of rectangles is attained.
#check TopComb.BicliquePartition.exists_isCliqueIndepCovering

/-- info: 'TopComb.BicliquePartition.exists_isCliqueIndepCovering' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BicliquePartition.exists_isCliqueIndepCovering
