import TopComb.CubeIntersections.Gap

/-! # Axiom audit of the library: intersections of subspaces with the vertices of the cube

Source: N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
arXiv:1712.01763. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/CubeIntersections.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Section 1: the description of `H(n, k)` by linear subspaces.
#check TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule

/-- info: 'TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule

-- Section 1: the description of `H(n, k)` by linear maps.
#check TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap

/-- info: 'TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap

-- Section 1: `Ĥ(n, k) ⊆ H̃(n, k)`.
#check TopComb.CubeIntersections.isometrySizes_subset_contractionSizes

/-- info: 'TopComb.CubeIntersections.isometrySizes_subset_contractionSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isometrySizes_subset_contractionSizes

-- Section 1: `H̃(n, k) ⊆ H(n, k)`.
#check TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes

/-- info: 'TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes

-- The largest element of `H(∞, k)`.
#check TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes

/-- info: 'TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes

-- Theorem 3.1: the second largest element of `H(∞, k)`.
#check TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff

-- Theorem 3.1: the second largest element of `H(n, k)`, `n > k`.
#check TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff

-- Theorem 4.1: the second largest element of `H̃(∞, k)`.
#check TopComb.CubeIntersections.isGreatest_iUnion_contractionSizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_iUnion_contractionSizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_iUnion_contractionSizes_sdiff

-- Theorem 4.1: the second largest element of `H̃(n, k)`, `n > k`.
#check TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff

-- Theorem 4.1: the second largest element of `Ĥ(∞, k)`.
#check TopComb.CubeIntersections.isGreatest_iUnion_isometrySizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_iUnion_isometrySizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_iUnion_isometrySizes_sdiff

-- Theorem 4.1: the second largest element of `Ĥ(n, k)`, `n ≥ 2k`.
#check TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff

/-- info: 'TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff

-- Section 2: every positive number is an intersection number.
#check TopComb.CubeIntersections.mem_subspaceSizes_of_le

/-- info: 'TopComb.CubeIntersections.mem_subspaceSizes_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mem_subspaceSizes_of_le

-- Section 2: every positive number occurs.
#check TopComb.CubeIntersections.exists_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.exists_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.exists_mem_subspaceSizes

-- Section 2: powers of two for isometries.
#check TopComb.CubeIntersections.two_pow_mem_isometrySizes

/-- info: 'TopComb.CubeIntersections.two_pow_mem_isometrySizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_mem_isometrySizes

-- Section 1: powers of two for contractions.
#check TopComb.CubeIntersections.two_pow_mem_contractionSizes

/-- info: 'TopComb.CubeIntersections.two_pow_mem_contractionSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_mem_contractionSizes

-- Proposition 2.1: `k + 1`.
#check TopComb.CubeIntersections.add_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.add_one_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.add_one_mem_subspaceSizes

-- Proposition 2.1: `2k - 1`.
#check TopComb.CubeIntersections.two_mul_sub_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_mul_sub_one_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_mul_sub_one_mem_subspaceSizes

-- Proposition 2.1: `2^(k - 1) + 1`.
#check TopComb.CubeIntersections.two_pow_add_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_pow_add_one_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_add_one_mem_subspaceSizes

-- Proposition 2.2: monotonicity of `H(n, k)`.
#check TopComb.CubeIntersections.subspaceSizes_mono

/-- info: 'TopComb.CubeIntersections.subspaceSizes_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.subspaceSizes_mono

-- Proposition 2.2: monotonicity of `H̃(n, k)`.
#check TopComb.CubeIntersections.contractionSizes_mono

/-- info: 'TopComb.CubeIntersections.contractionSizes_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.contractionSizes_mono

-- Proposition 2.2: monotonicity of `Ĥ(n, k)`.
#check TopComb.CubeIntersections.isometrySizes_mono

/-- info: 'TopComb.CubeIntersections.isometrySizes_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isometrySizes_mono

-- Proposition 2.3: products.
#check TopComb.CubeIntersections.mul_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.mul_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mul_mem_subspaceSizes

-- Proposition 2.4: knapsack problems.
#check TopComb.CubeIntersections.knapsack_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.knapsack_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.knapsack_mem_subspaceSizes

-- Proposition 2.4: binomial coefficients.
#check TopComb.CubeIntersections.choose_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.choose_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.choose_mem_subspaceSizes

-- Proposition 2.5: binomial coefficients plus one.
#check TopComb.CubeIntersections.choose_add_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.choose_add_one_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.choose_add_one_mem_subspaceSizes

-- Proposition 2.6: sums of two powers of two.
#check TopComb.CubeIntersections.two_pow_add_two_pow_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_pow_add_two_pow_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_add_two_pow_mem_subspaceSizes

-- Proposition 2.6: sums of two powers of two plus one.
#check TopComb.CubeIntersections.two_pow_add_two_pow_add_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_pow_add_two_pow_add_one_mem_subspaceSizes'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_add_two_pow_add_one_mem_subspaceSizes

-- Proposition 2.7: sums of distinct powers of two.
#check TopComb.CubeIntersections.sum_two_pow_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.sum_two_pow_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.sum_two_pow_mem_subspaceSizes

-- Proposition 2.8: raising the number by one.
#check TopComb.CubeIntersections.exists_cubeCount_eq_add_one

/-- info: 'TopComb.CubeIntersections.exists_cubeCount_eq_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.exists_cubeCount_eq_add_one

-- Proposition 2.8: `t + 1 ∈ H(n + 1, k + 1)`.
#check TopComb.CubeIntersections.cubeCount_add_one_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.cubeCount_add_one_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.cubeCount_add_one_mem_subspaceSizes

-- Section 2: `H(∞, 3)`.
#check TopComb.CubeIntersections.iUnion_subspaceSizes_three

/-- info: 'TopComb.CubeIntersections.iUnion_subspaceSizes_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.iUnion_subspaceSizes_three

-- Section 4: `Ĥ(∞, 3)` and `H̃(∞, 3)`.
#check TopComb.CubeIntersections.isometrySizes_six_three

/-- info: 'TopComb.CubeIntersections.isometrySizes_six_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isometrySizes_six_three

-- Proposition 4.2: `k + 1 ∈ Ĥ(n, k)`.
#check TopComb.CubeIntersections.add_one_mem_isometrySizes

/-- info: 'TopComb.CubeIntersections.add_one_mem_isometrySizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.add_one_mem_isometrySizes

#check TopComb.CubeIntersections.subspaceSizes_self

/-- info: 'TopComb.CubeIntersections.subspaceSizes_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.subspaceSizes_self

#check TopComb.CubeIntersections.contractionSizes_self

/-- info: 'TopComb.CubeIntersections.contractionSizes_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.contractionSizes_self

#check TopComb.CubeIntersections.two_pow_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_pow_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_mem_subspaceSizes

#check TopComb.CubeIntersections.isGreatest_subspaceSizes

/-- info: 'TopComb.CubeIntersections.isGreatest_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.isGreatest_subspaceSizes

#check TopComb.CubeIntersections.mul_mem_contractionSizes

/-- info: 'TopComb.CubeIntersections.mul_mem_contractionSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mul_mem_contractionSizes

#check TopComb.CubeIntersections.mul_mem_isometrySizes

/-- info: 'TopComb.CubeIntersections.mul_mem_isometrySizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.mul_mem_isometrySizes

#check TopComb.CubeIntersections.iUnion_subspaceSizes_one

/-- info: 'TopComb.CubeIntersections.iUnion_subspaceSizes_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.iUnion_subspaceSizes_one

#check TopComb.CubeIntersections.iUnion_subspaceSizes_two

/-- info: 'TopComb.CubeIntersections.iUnion_subspaceSizes_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.iUnion_subspaceSizes_two

#check TopComb.CubeIntersections.three_mul_two_pow_mem_isometrySizes

/-- info: 'TopComb.CubeIntersections.three_mul_two_pow_mem_isometrySizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.three_mul_two_pow_mem_isometrySizes

#check TopComb.CubeIntersections.three_mul_two_pow_mem_contractionSizes

/-- info: 'TopComb.CubeIntersections.three_mul_two_pow_mem_contractionSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.three_mul_two_pow_mem_contractionSizes

#check TopComb.CubeIntersections.cubeCount_familyMap

/-- info: 'TopComb.CubeIntersections.cubeCount_familyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.cubeCount_familyMap

#check TopComb.CubeIntersections.two_pow_add_sum_mem_subspaceSizes

/-- info: 'TopComb.CubeIntersections.two_pow_add_sum_mem_subspaceSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeIntersections.two_pow_add_sum_mem_subspaceSizes
