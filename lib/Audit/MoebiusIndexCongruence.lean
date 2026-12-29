import TopComb.SubgroupComplexes.IndexFunction

/-! # Axiom audit of the library: the theorem of Hawkes, Isaacs and Özaydin

Source: M. van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydin*,
arXiv:1907.00513. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/MoebiusIndexCongruence.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 5.1, the theorem of Hawkes, Isaacs and Özaydin.
#check TopComb.SubgroupComplexes.dvd_sum_mu_conjugates

/-- info: 'TopComb.SubgroupComplexes.dvd_sum_mu_conjugates' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_sum_mu_conjugates

-- Formula (8), all subgroups of a given order.
#check TopComb.SubgroupComplexes.dvd_sum_mu_card_eq

/-- info: 'TopComb.SubgroupComplexes.dvd_sum_mu_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_sum_mu_card_eq

-- Theorem 6.1, the sum over the conjugates.
#check TopComb.SubgroupComplexes.dvd_sum_card_singleGenerators

/-- info: 'TopComb.SubgroupComplexes.dvd_sum_card_singleGenerators' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_sum_card_singleGenerators

-- Theorem 6.1, the second formulation.
#check TopComb.SubgroupComplexes.dvd_card_conjugates_mul_card

/-- info: 'TopComb.SubgroupComplexes.dvd_card_conjugates_mul_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_card_conjugates_mul_card

-- The theorem of Frobenius.
#check TopComb.DivisorSums.dvd_card_pow_eq_one

/-- info: 'TopComb.DivisorSums.dvd_card_pow_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisorSums.dvd_card_pow_eq_one

-- Proposition 6.2.
#check TopComb.SubgroupComplexes.totientInverse_zpowers_mem_closure

/-- info: 'TopComb.SubgroupComplexes.totientInverse_zpowers_mem_closure' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientInverse_zpowers_mem_closure

-- Proposition 6.2, the coefficients for permutation characters.
#check TopComb.SubgroupComplexes.totientInverse_zpowers_eq_sum

/-- info: 'TopComb.SubgroupComplexes.totientInverse_zpowers_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientInverse_zpowers_eq_sum

-- Proposition 6.3.
#check TopComb.SubgroupComplexes.totientInverse_eq_sum

/-- info: 'TopComb.SubgroupComplexes.totientInverse_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientInverse_eq_sum

-- Proposition 6.3 for an interval of the subgroup lattice.
#check TopComb.SubgroupComplexes.totientInverse_eq_sum_Icc

/-- info: 'TopComb.SubgroupComplexes.totientInverse_eq_sum_Icc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientInverse_eq_sum_Icc

-- Formula (12).
#check TopComb.SubgroupComplexes.card_singleGenerators_eq

/-- info: 'TopComb.SubgroupComplexes.card_singleGenerators_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.card_singleGenerators_eq

-- Formula (13).
#check TopComb.SubgroupComplexes.indexFunction_mul_indexInverse

/-- info: 'TopComb.SubgroupComplexes.indexFunction_mul_indexInverse' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.indexFunction_mul_indexInverse

-- Formula (14).
#check TopComb.SubgroupComplexes.totientInverse_apply

/-- info: 'TopComb.SubgroupComplexes.totientInverse_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientInverse_apply

-- The inverse of the totient function.
#check TopComb.SubgroupComplexes.totientFunction_mul_totientInverse

/-- info: 'TopComb.SubgroupComplexes.totientFunction_mul_totientInverse' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.totientFunction_mul_totientInverse

-- Proposition 2.1.
#check TopComb.SubsetTranslations.dvd_sum_choose_mul_card_orderOf

/-- info: 'TopComb.SubsetTranslations.dvd_sum_choose_mul_card_orderOf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubsetTranslations.dvd_sum_choose_mul_card_orderOf

-- The number of subsets fixed by a subgroup.
#check TopComb.SubsetTranslations.card_filter_le_stabilizer

/-- info: 'TopComb.SubsetTranslations.card_filter_le_stabilizer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubsetTranslations.card_filter_le_stabilizer

-- Proposition 3.4.
#check TopComb.DivisorSums.forall_dvd_sum_divisors_iff_of_pos

/-- info: 'TopComb.DivisorSums.forall_dvd_sum_divisors_iff_of_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisorSums.forall_dvd_sum_divisors_iff_of_pos

-- Corollary 3.5.
#check TopComb.DivisorSums.forall_dvd_sum_divisors_iff

/-- info: 'TopComb.DivisorSums.forall_dvd_sum_divisors_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisorSums.forall_dvd_sum_divisors_iff
