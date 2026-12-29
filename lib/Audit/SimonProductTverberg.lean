import TopComb.SimonProductTverberg.Constraints
import TopComb.SimonProductTverberg.Polytopes
import TopComb.SimonProductTverberg.TensorHull
import TopComb.SimonProductTverberg.GroupedConsequences
import TopComb.SimonProductTverberg.OddConsequences
import TopComb.SimonProductTverberg.BalancedConsequences
import TopComb.SimonProductTverberg.OddSmallConsequences
import TopComb.SimonProductTverberg.DihedralScope

/-! # Axiom audit for Simon's Cartesian product Tverberg theorems
Source: S. Simon, arXiv:2608.02979v2 (cases stated in the literature record).
-/

#check TopComb.SimonProductTverberg.HasPoints.hasFamily

/-- info: 'TopComb.SimonProductTverberg.HasPoints.hasFamily' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.HasPoints.hasFamily

#check TopComb.SimonProductTverberg.binaryPoint_disjoint

/-- info: 'TopComb.SimonProductTverberg.binaryPoint_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.binaryPoint_disjoint

#check TopComb.SimonProductTverberg.gridPoint_update_neg

/-- info: 'TopComb.SimonProductTverberg.gridPoint_update_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.gridPoint_update_neg

#check TopComb.SimonProductTverberg.continuous_testMap

/-- info: 'TopComb.SimonProductTverberg.continuous_testMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.continuous_testMap

#check TopComb.SimonProductTverberg.testMap_update_neg

/-- info: 'TopComb.SimonProductTverberg.testMap_update_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.testMap_update_neg

#check TopComb.SimonProductTverberg.points_of_testMap_zero

/-- info: 'TopComb.SimonProductTverberg.points_of_testMap_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.points_of_testMap_zero

#check TopComb.SimonProductTverberg.exists_points_binary_of_not_mem

/-- info: 'TopComb.SimonProductTverberg.exists_points_binary_of_not_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_points_binary_of_not_mem

#check TopComb.SimonProductTverberg.admissible_binary_of_not_mem

/-- info: 'TopComb.SimonProductTverberg.admissible_binary_of_not_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_binary_of_not_mem

#check TopComb.SimonProductTverberg.criterion_geometric

/-- info: 'TopComb.SimonProductTverberg.criterion_geometric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.criterion_geometric

#check TopComb.SimonProductTverberg.admissible_geometric

/-- info: 'TopComb.SimonProductTverberg.admissible_geometric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_geometric

#check TopComb.SimonProductTverberg.exists_recursiveWeights

/-- info: 'TopComb.SimonProductTverberg.exists_recursiveWeights' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_recursiveWeights

#check TopComb.SimonProductTverberg.RecursiveWeights.coeff_eq_one

/-- info: 'TopComb.SimonProductTverberg.RecursiveWeights.coeff_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.RecursiveWeights.coeff_eq_one

#check TopComb.SimonProductTverberg.RecursiveWeights.criterion

/-- info: 'TopComb.SimonProductTverberg.RecursiveWeights.criterion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.RecursiveWeights.criterion

#check TopComb.SimonProductTverberg.RecursiveWeights.admissible

/-- info: 'TopComb.SimonProductTverberg.RecursiveWeights.admissible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.RecursiveWeights.admissible

#check TopComb.SimonProductTverberg.coeff_two

/-- info: 'TopComb.SimonProductTverberg.coeff_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.coeff_two

#check TopComb.SimonProductTverberg.criterion_two

/-- info: 'TopComb.SimonProductTverberg.criterion_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.criterion_two

#check TopComb.SimonProductTverberg.admissible_two

/-- info: 'TopComb.SimonProductTverberg.admissible_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_two

#check TopComb.SimonProductTverberg.criterion_two_prescribed

/-- info: 'TopComb.SimonProductTverberg.criterion_two_prescribed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.criterion_two_prescribed

#check TopComb.SimonProductTverberg.admissible_two_prescribed

/-- info: 'TopComb.SimonProductTverberg.admissible_two_prescribed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_two_prescribed

#check TopComb.SimonProductTverberg.BinaryCriterion.small_family

/-- info: 'TopComb.SimonProductTverberg.BinaryCriterion.small_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.BinaryCriterion.small_family

#check TopComb.SimonProductTverberg.exists_polytope_family

/-- info: 'TopComb.SimonProductTverberg.exists_polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_polytope_family

#check TopComb.SimonProductTverberg.BinaryCriterion.polytope_family

/-- info: 'TopComb.SimonProductTverberg.BinaryCriterion.polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.BinaryCriterion.polytope_family

#check TopComb.SimonProductTverberg.Admissible.tensor_partition

/-- info: 'TopComb.SimonProductTverberg.Admissible.tensor_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.Admissible.tensor_partition

#check TopComb.SimonProductTverberg.BinaryCriterion.tensor_partition

/-- info: 'TopComb.SimonProductTverberg.BinaryCriterion.tensor_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.BinaryCriterion.tensor_partition

#check TopComb.SimonProductTverberg.exists_block_configuration

/-- info: 'TopComb.SimonProductTverberg.exists_block_configuration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_block_configuration

#check TopComb.SimonProductTverberg.exists_points_grouped_binary

/-- info: 'TopComb.SimonProductTverberg.exists_points_grouped_binary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_points_grouped_binary

#check TopComb.SimonProductTverberg.admissible_grouped_binary

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_binary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_binary

#check TopComb.SimonProductTverberg.admissible_grouped_geometric

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_geometric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_geometric

#check TopComb.SimonProductTverberg.RecursiveWeights.admissible_grouped

/-- info: 'TopComb.SimonProductTverberg.RecursiveWeights.admissible_grouped' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.RecursiveWeights.admissible_grouped

#check TopComb.SimonProductTverberg.Admissible.tensor_partition_general

/-- info: 'TopComb.SimonProductTverberg.Admissible.tensor_partition_general' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.Admissible.tensor_partition_general

#check TopComb.SimonProductTverberg.simplex_small_faces

/-- info: 'TopComb.SimonProductTverberg.simplex_small_faces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.simplex_small_faces

#check TopComb.SimonProductTverberg.grouped_tensor_partition

/-- info: 'TopComb.SimonProductTverberg.grouped_tensor_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.grouped_tensor_partition

#check TopComb.SimonProductTverberg.grouped_polytope_family

/-- info: 'TopComb.SimonProductTverberg.grouped_polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.grouped_polytope_family

#check TopComb.SimonProductTverberg.exists_prime_block_configuration

/-- info: 'TopComb.SimonProductTverberg.exists_prime_block_configuration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_prime_block_configuration

#check TopComb.SimonProductTverberg.exists_points_grouped_prime_of_zeros

/-- info: 'TopComb.SimonProductTverberg.exists_points_grouped_prime_of_zeros' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_points_grouped_prime_of_zeros

#check TopComb.SimonProductTverberg.admissible_grouped_prime_of_zeros

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_prime_of_zeros' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_prime_of_zeros

#check TopComb.SimonProductTverberg.oddRep_or_neg

/-- info: 'TopComb.SimonProductTverberg.oddRep_or_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddRep_or_neg

#check TopComb.SimonProductTverberg.OddRep.ne_zero

/-- info: 'TopComb.SimonProductTverberg.OddRep.ne_zero' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.OddRep.ne_zero

#check TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff

/-- info: 'TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff

#check TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff_perm

/-- info: 'TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff_perm

#check TopComb.SimonProductTverberg.oddEuler_two_coeff_nonzero

/-- info: 'TopComb.SimonProductTverberg.oddEuler_two_coeff_nonzero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddEuler_two_coeff_nonzero

#check TopComb.SimonProductTverberg.oddEuler_two_balanced_coeff_nonzero

/-- info: 'TopComb.SimonProductTverberg.oddEuler_two_balanced_coeff_nonzero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddEuler_two_balanced_coeff_nonzero

#check TopComb.SimonProductTverberg.choose_half_nonzero_of_even_digits

/-- info: 'TopComb.SimonProductTverberg.choose_half_nonzero_of_even_digits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.choose_half_nonzero_of_even_digits

#check TopComb.SimonProductTverberg.aeval_ne_zero_of_top

/-- info: 'TopComb.SimonProductTverberg.aeval_ne_zero_of_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.aeval_ne_zero_of_top

#check TopComb.SimonProductTverberg.even_product_nonzero

/-- info: 'TopComb.SimonProductTverberg.even_product_nonzero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.even_product_nonzero

#check TopComb.SimonProductTverberg.primeBase_homology_vanish

/-- info: 'TopComb.SimonProductTverberg.primeBase_homology_vanish' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeBase_homology_vanish

#check TopComb.SimonProductTverberg.primeClass_top_nonzero

/-- info: 'TopComb.SimonProductTverberg.primeClass_top_nonzero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeClass_top_nonzero

#check TopComb.SimonProductTverberg.primeClass_higher_zero

/-- info: 'TopComb.SimonProductTverberg.primeClass_higher_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeClass_higher_zero

#check TopComb.SimonProductTverberg.prime_character_zero

/-- info: 'TopComb.SimonProductTverberg.prime_character_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.prime_character_zero

#check TopComb.SimonProductTverberg.primeCharacter_injective

/-- info: 'TopComb.SimonProductTverberg.primeCharacter_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeCharacter_injective

#check TopComb.SimonProductTverberg.primeCharacter_surjective

/-- info: 'TopComb.SimonProductTverberg.primeCharacter_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeCharacter_surjective

#check TopComb.SimonProductTverberg.eq_zero_of_primeFourier

/-- info: 'TopComb.SimonProductTverberg.eq_zero_of_primeFourier' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.eq_zero_of_primeFourier

#check TopComb.SimonProductTverberg.primeGridZeros_of_odd_coeff

/-- info: 'TopComb.SimonProductTverberg.primeGridZeros_of_odd_coeff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeGridZeros_of_odd_coeff

#check TopComb.SimonProductTverberg.admissible_grouped_odd_geometric

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_odd_geometric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_odd_geometric

#check TopComb.SimonProductTverberg.admissible_grouped_odd_geometric_printed

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_odd_geometric_printed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_odd_geometric_printed

#check TopComb.SimonProductTverberg.admissible_two_odd

/-- info: 'TopComb.SimonProductTverberg.admissible_two_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_two_odd

#check TopComb.SimonProductTverberg.admissible_two_odd_printed

/-- info: 'TopComb.SimonProductTverberg.admissible_two_odd_printed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_two_odd_printed

#check TopComb.SimonProductTverberg.admissible_odd_balanced_two

/-- info: 'TopComb.SimonProductTverberg.admissible_odd_balanced_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_odd_balanced_two

#check TopComb.SimonProductTverberg.exists_points_grouped_odd

/-- info: 'TopComb.SimonProductTverberg.exists_points_grouped_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_points_grouped_odd

#check TopComb.SimonProductTverberg.admissible_grouped_odd

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_odd

#check TopComb.SimonProductTverberg.grouped_odd_tensor_partition

/-- info: 'TopComb.SimonProductTverberg.grouped_odd_tensor_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.grouped_odd_tensor_partition

#check TopComb.SimonProductTverberg.grouped_odd_polytope_family

/-- info: 'TopComb.SimonProductTverberg.grouped_odd_polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.grouped_odd_polytope_family

#check TopComb.SimonProductTverberg.admissible_odd_balanced_two_printed

/-- info: 'TopComb.SimonProductTverberg.admissible_odd_balanced_two_printed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_odd_balanced_two_printed

#check TopComb.SimonProductTverberg.normalizedMoore_eq_det

/-- info: 'TopComb.SimonProductTverberg.normalizedMoore_eq_det' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.normalizedMoore_eq_det

#check TopComb.SimonProductTverberg.exists_oddEuler_moore_scalar

/-- info: 'TopComb.SimonProductTverberg.exists_oddEuler_moore_scalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_oddEuler_moore_scalar

#check TopComb.SimonProductTverberg.pairPerm_card

/-- info: 'TopComb.SimonProductTverberg.pairPerm_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.pairPerm_card

#check TopComb.SimonProductTverberg.moore_sq_balanced_coeff

/-- info: 'TopComb.SimonProductTverberg.moore_sq_balanced_coeff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.moore_sq_balanced_coeff

#check TopComb.SimonProductTverberg.oddEuler_balanced_coeff_nonzero

/-- info: 'TopComb.SimonProductTverberg.oddEuler_balanced_coeff_nonzero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.oddEuler_balanced_coeff_nonzero

#check TopComb.SimonProductTverberg.balanced_block_sum

/-- info: 'TopComb.SimonProductTverberg.balanced_block_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.balanced_block_sum

#check TopComb.SimonProductTverberg.balanced_dimension_identity

/-- info: 'TopComb.SimonProductTverberg.balanced_dimension_identity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.balanced_dimension_identity

#check TopComb.SimonProductTverberg.admissible_grouped_odd_balanced

/-- info: 'TopComb.SimonProductTverberg.admissible_grouped_odd_balanced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.admissible_grouped_odd_balanced

#check TopComb.SimonProductTverberg.HasSmallPoints.hasSmallFamily

/-- info: 'TopComb.SimonProductTverberg.HasSmallPoints.hasSmallFamily' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.HasSmallPoints.hasSmallFamily

#check TopComb.SimonProductTverberg.exists_small_polytope_family

/-- info: 'TopComb.SimonProductTverberg.exists_small_polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_small_polytope_family

#check TopComb.SimonProductTverberg.BinaryCriterion.small_points

/-- info: 'TopComb.SimonProductTverberg.BinaryCriterion.small_points' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.BinaryCriterion.small_points

#check TopComb.SimonProductTverberg.BinaryCriterion.small_polytope_family

/-- info: 'TopComb.SimonProductTverberg.BinaryCriterion.small_polytope_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.BinaryCriterion.small_polytope_family

#check TopComb.SimonProductTverberg.polytope_small_faces

/-- info: 'TopComb.SimonProductTverberg.polytope_small_faces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.polytope_small_faces

#check TopComb.SimonProductTverberg.primeGridZeros_with_constraints

/-- info: 'TopComb.SimonProductTverberg.primeGridZeros_with_constraints' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.primeGridZeros_with_constraints

#check TopComb.SimonProductTverberg.exists_small_points_odd

/-- info: 'TopComb.SimonProductTverberg.exists_small_points_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_small_points_odd

#check TopComb.SimonProductTverberg.exists_small_points_odd_printed

/-- info: 'TopComb.SimonProductTverberg.exists_small_points_odd_printed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_small_points_odd_printed

#check TopComb.SimonProductTverberg.small_family_odd

/-- info: 'TopComb.SimonProductTverberg.small_family_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.small_family_odd

#check TopComb.SimonProductTverberg.small_polytope_family_odd

/-- info: 'TopComb.SimonProductTverberg.small_polytope_family_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.small_polytope_family_odd

#check TopComb.SimonProductTverberg.gridPoint_swap

/-- info: 'TopComb.SimonProductTverberg.gridPoint_swap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.gridPoint_swap

#check TopComb.SimonProductTverberg.testMap_swap_of_symmetric

/-- info: 'TopComb.SimonProductTverberg.testMap_swap_of_symmetric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.testMap_swap_of_symmetric

#check TopComb.SimonProductTverberg.exists_points_dihedral_symmetric

/-- info: 'TopComb.SimonProductTverberg.exists_points_dihedral_symmetric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_points_dihedral_symmetric

#check TopComb.SimonProductTverberg.exists_testMap_not_swap_equivariant

/-- info: 'TopComb.SimonProductTverberg.exists_testMap_not_swap_equivariant' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonProductTverberg.exists_testMap_not_swap_equivariant
