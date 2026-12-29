import TopComb.Combinatorics.BinaryCodesEntropyBound
import TopComb.Combinatorics.BinaryCodesLinearProgramming
import TopComb.Combinatorics.DisjointDifferences
import TopComb.Combinatorics.FocalFamiliesLowerBounds
import TopComb.Combinatorics.IntersectingDifferences
import TopComb.Combinatorics.OneSidedFocalAsymptotics

/-! # Axiom audit of the library: near-sunflowers and focal families

Source: N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/FocalFamilies.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.3(a): the upper bounds for near-sunflowers and focal families.
#check TopComb.nearSunflower_focal_upper_bound

/-- info: 'TopComb.nearSunflower_focal_upper_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearSunflower_focal_upper_bound

-- Theorem 1.3(b): the lower bounds for near-sunflowers and focal families.
#check TopComb.nearSunflower_focal_lower_bound

/-- info: 'TopComb.nearSunflower_focal_lower_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearSunflower_focal_lower_bound

-- Theorem 3.1: the bounds for alphabets with `q` letters.
#check TopComb.focal_bounds

/-- info: 'TopComb.focal_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.focal_bounds

-- Proposition 3.2: the lower bound for prime powers `q ≥ n`.
#check TopComb.pow_ceil_le_maxFocalFree

/-- info: 'TopComb.pow_ceil_le_maxFocalFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_ceil_le_maxFocalFree

-- The bound of McEliece, Rodemich, Rumsey and Welch, used in Section 4.
#check TopComb.exists_forall_card_hammingCode_le_two_pow

/-- info: 'TopComb.exists_forall_card_hammingCode_le_two_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_card_hammingCode_le_two_pow

-- The finite inequality for test functions behind this bound.
#check TopComb.card_code_mul_le

/-- info: 'TopComb.card_code_mul_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_code_mul_le

-- Theorem 4.1: three pairs with disjoint symmetric differences.
#check TopComb.exists_forall_disjoint_symmDiff

/-- info: 'TopComb.exists_forall_disjoint_symmDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_disjoint_symmDiff

-- Corollary 4.2: focal families in linear codes.
#check TopComb.exists_forall_isFocal_of_le_finrank

/-- info: 'TopComb.exists_forall_isFocal_of_le_finrank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_isFocal_of_le_finrank

-- Section 5: the symmetry between `0`-focal and `1`-focal families.
#check TopComb.maxOneSidedFocalFree_zero_eq_one

/-- info: 'TopComb.maxOneSidedFocalFree_zero_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxOneSidedFocalFree_zero_eq_one

-- Section 5: the symmetry for vectors with `k` ones.
#check TopComb.maxUniformOneSidedFocalFree_zero_eq_one

/-- info: 'TopComb.maxUniformOneSidedFocalFree_zero_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxUniformOneSidedFocalFree_zero_eq_one

-- Theorem 5.2: one-sided focal families of vectors with `k` ones.
#check TopComb.maxUniformOneSidedFocalFree_one_le

/-- info: 'TopComb.maxUniformOneSidedFocalFree_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxUniformOneSidedFocalFree_one_le

-- Corollary 5.3: the bound in summation form.
#check TopComb.maxOneSidedFocalFree_le_sum

/-- info: 'TopComb.maxOneSidedFocalFree_le_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxOneSidedFocalFree_le_sum

-- Corollary 5.3: the growth rate of the bound.
#check TopComb.tendsto_mul_sum_choose_div_choose_rpow

/-- info: 'TopComb.tendsto_mul_sum_choose_div_choose_rpow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_mul_sum_choose_div_choose_rpow

-- Corollary 5.3: the growth rate of the extremal function.
#check TopComb.eventually_maxOneSidedFocalFree_le

/-- info: 'TopComb.eventually_maxOneSidedFocalFree_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_maxOneSidedFocalFree_le

-- Theorem 6.2: uniform families with intersecting symmetric differences.
#check TopComb.exists_forall_ncard_le_pow

/-- info: 'TopComb.exists_forall_ncard_le_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_ncard_le_pow
