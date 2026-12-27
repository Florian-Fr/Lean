import TopComb.ColoredTverberg.BaranyLarmanPrime
import TopComb.ColoredTverberg.FourParts.Main

/-! # Axiom audit of the library: the topological Bárány–Larman theorem for prime numbers

Prints the main results of the formalization of P. Soberón, *The topological Bárány–Larman
conjecture for prime numbers*, arXiv:2609.37876. Each result is checked to depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/TopologicalBaranyLarman.lean`. The file imports only
the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1: continuous maps from the rainbow complex to `ℝ^d`.
#check TopComb.exists_rainbow_faces_of_prime

/-- info: 'TopComb.exists_rainbow_faces_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_faces_of_prime

-- Theorem 1 with a partition of the vertices into rainbow faces with all colors.
#check TopComb.exists_rainbow_partition_of_prime

/-- info: 'TopComb.exists_rainbow_partition_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_partition_of_prime

-- Convex hulls, points given by labels, at least `r` points of each color.
#check TopComb.exists_rainbow_simplices_of_prime

/-- info: 'TopComb.exists_rainbow_simplices_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_of_prime

-- Convex hulls, families of `r` points each.
#check TopComb.exists_rainbow_perm_of_prime

/-- info: 'TopComb.exists_rainbow_perm_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_perm_of_prime

-- Conjecture 1 for a prime number `r`, finite sets of points.
#check TopComb.exists_rainbow_partition_of_prime_finset

/-- info: 'TopComb.exists_rainbow_partition_of_prime_finset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_partition_of_prime_finset

-- Lemma 1: the optimal colored Tverberg theorem on the `d`-skeleton.
#check TopComb.optimal_colored_tverberg_skel

/-- info: 'TopComb.optimal_colored_tverberg_skel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.optimal_colored_tverberg_skel

-- Lemma 2: the map from the `d`-skeleton to the rainbow complex.
#check TopComb.exists_map_doubledColor_skel

/-- info: 'TopComb.exists_map_doubledColor_skel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_doubledColor_skel

-- Section 3.1: the 13 points in `ℝ³`.
#check TopComb.not_isTverbergTuple_thirteenPoints

/-- info: 'TopComb.not_isTverbergTuple_thirteenPoints' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isTverbergTuple_thirteenPoints

-- Lemma 3: `3d + 4` points in `ℝ^d` for every `d ≥ 3`.
#check TopComb.exists_points_forall_not_isTverbergTuple_four

/-- info: 'TopComb.exists_points_forall_not_isTverbergTuple_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_points_forall_not_isTverbergTuple_four

-- The optimal colored Tverberg theorem does not extend to four parts for `d ≥ 3`.
#check TopComb.not_optimal_colored_tverberg_four

/-- info: 'TopComb.not_optimal_colored_tverberg_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_optimal_colored_tverberg_four
