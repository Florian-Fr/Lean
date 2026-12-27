import TopComb.TverbergNumbers.CountPrime
import TopComb.TverbergNumbers.SelectionLemma

/-! # Axiom audit of the library: The number of Tverberg partitions for a prime number of parts

Source: A. Lopez, P. Soberón, *Asymptotically sharp bounds for the number of Tverberg partitions*,
arXiv:2612.22686. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/TverbergPartitionCount.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The rank bound for functions with the pairing of the cup power of the carry cocycle.
#check TopComb.TverbergNumbers.div_four_pow_le_card_support

/-- info: 'TopComb.TverbergNumbers.div_four_pow_le_card_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.div_four_pow_le_card_support

-- The rank bound with a better constant.
#check TopComb.TverbergNumbers.div_pi_pow_le_card_support

/-- info: 'TopComb.TverbergNumbers.div_pi_pow_le_card_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.div_pi_pow_le_card_support

-- Such a function that is zero outside the Tverberg labelings.
#check TopComb.TverbergNumbers.exists_isGood_weights

/-- info: 'TopComb.TverbergNumbers.exists_isGood_weights' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.exists_isGood_weights

-- Proposition 1 for a prime number of parts.
#check TopComb.TverbergNumbers.div_four_pow_div_factorial_le_ncard_tverbergPartitions

/-- info: 'TopComb.TverbergNumbers.div_four_pow_div_factorial_le_ncard_tverbergPartitions'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.div_four_pow_div_factorial_le_ncard_tverbergPartitions

-- The bound with a better constant.
#check TopComb.TverbergNumbers.div_pi_pow_div_factorial_le_ncard_tverbergPartitions

/-- info: 'TopComb.TverbergNumbers.div_pi_pow_div_factorial_le_ncard_tverbergPartitions'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.div_pi_pow_div_factorial_le_ncard_tverbergPartitions

-- Theorem 1 for a prime number of parts.
#check TopComb.TverbergNumbers.factorial_pow_div_four_pow_le_ncard_tverbergPartitions

/-- info: 'TopComb.TverbergNumbers.factorial_pow_div_four_pow_le_ncard_tverbergPartitions'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.factorial_pow_div_four_pow_le_ncard_tverbergPartitions

-- Theorem 1 for a prime number of parts, exponential form.
#check TopComb.TverbergNumbers.factorial_pow_mul_exp_le_ncard_tverbergPartitions

/-- info: 'TopComb.TverbergNumbers.factorial_pow_mul_exp_le_ncard_tverbergPartitions'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.factorial_pow_mul_exp_le_ncard_tverbergPartitions

-- Theorem 2.
#check TopComb.TverbergNumbers.exists_div_four_mul_choose_le

/-- info: 'TopComb.TverbergNumbers.exists_div_four_mul_choose_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.exists_div_four_mul_choose_le

-- Theorem 2 with a better constant.
#check TopComb.TverbergNumbers.exists_div_pi_mul_choose_le

/-- info: 'TopComb.TverbergNumbers.exists_div_pi_mul_choose_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergNumbers.exists_div_pi_mul_choose_le
