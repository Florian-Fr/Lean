import TopComb.Polytopes.SignVectorHullBalls

/-! # Axiom audit of the library: the largest ball in the convex hull of the normalized sign vectors

Source: I. Bárány, N. Simányi, *A Note on the Size of the Largest Ball Inside a Convex Polytope*,
arXiv:math/0505301. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SignVectorHull.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Lemma 1: invariance under the symmetries of the cube, which are the signed permutations.
#check TopComb.mem_cubeSymmetries_iff

/-- info: 'TopComb.mem_cubeSymmetries_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cubeSymmetries_iff

#check TopComb.image_normalizedSignVectors

/-- info: 'TopComb.image_normalizedSignVectors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_normalizedSignVectors

#check TopComb.image_signVectorHull

/-- info: 'TopComb.image_signVectorHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_signVectorHull

-- Lemma 2: the vectors `(e₀ + ⋯ + e_k) / √(k + 1)` are linearly independent, the
-- maximum of `⟪u, ·⟫` on the normalized sign vectors is attained exactly there, and they span a
-- facet.
#check TopComb.linearIndependent_prefixVector

/-- info: 'TopComb.linearIndependent_prefixVector' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_prefixVector

#check TopComb.inner_prefixNormal_le_one

/-- info: 'TopComb.inner_prefixNormal_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_prefixNormal_le_one

#check TopComb.inner_prefixNormal_eq_one_iff

/-- info: 'TopComb.inner_prefixNormal_eq_one_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_prefixNormal_eq_one_iff

#check TopComb.prefixSimplex_eq

/-- info: 'TopComb.prefixSimplex_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prefixSimplex_eq

#check TopComb.prefixSimplex_mem_polytopeFacets

/-- info: 'TopComb.prefixSimplex_mem_polytopeFacets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prefixSimplex_mem_polytopeFacets

-- Lemma 3: the facets are the images of this facet under the symmetries of the cube.
#check TopComb.eq_sum_smul_prefixVector

/-- info: 'TopComb.eq_sum_smul_prefixVector' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_sum_smul_prefixVector

#check TopComb.mem_polytopeFacets_signVectorHull_iff

/-- info: 'TopComb.mem_polytopeFacets_signVectorHull_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_polytopeFacets_signVectorHull_iff

-- Theorem: the radius of the largest ball, over all centres.
#check TopComb.isGreatest_radius_signVectorHull

/-- info: 'TopComb.isGreatest_radius_signVectorHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGreatest_radius_signVectorHull

#check TopComb.signVectorHullRadius_eq

/-- info: 'TopComb.signVectorHullRadius_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signVectorHullRadius_eq

-- Introduction: the largest ball is centred at the origin.
#check TopComb.closedBall_signVectorHullRadius_subset

/-- info: 'TopComb.closedBall_signVectorHullRadius_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedBall_signVectorHullRadius_subset

#check TopComb.center_eq_zero_of_closedBall_subset

/-- info: 'TopComb.center_eq_zero_of_closedBall_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.center_eq_zero_of_closedBall_subset

-- Introduction: the bounds `log m / 4 < s_m⁻² < log m / 4 + 5 / 4`.
#check TopComb.log_div_four_lt_signVectorHullRadius

/-- info: 'TopComb.log_div_four_lt_signVectorHullRadius' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.log_div_four_lt_signVectorHullRadius

#check TopComb.signVectorHullRadius_lt_log_div_four_add

/-- info: 'TopComb.signVectorHullRadius_lt_log_div_four_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signVectorHullRadius_lt_log_div_four_add

-- Introduction: `s_m ~ 2 / √(log m)`.
#check TopComb.isEquivalent_signVectorHullRadius

/-- info: 'TopComb.isEquivalent_signVectorHullRadius' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivalent_signVectorHullRadius
