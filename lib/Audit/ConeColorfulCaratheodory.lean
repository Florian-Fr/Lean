import TopComb.Leray.NonContainment
import TopComb.ColorfulCaratheodory.SpanningSets
import TopComb.ColorfulCaratheodory.Vectors
import TopComb.ColorfulCaratheodory.Tverberg
import TopComb.ColorfulCaratheodory.CubeExample
import TopComb.ColorfulCaratheodory.OrientedMatroidTheorems
import TopComb.ColorfulCaratheodory.OrientedMatroidThreeClasses

/-! # Axiom audit of the library: Cone and constrained colorful Carathéodory theorems

Source: P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
theorems*, arXiv:2607.06172. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ConeColorfulCaratheodory.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Theorem 3.2, near-Leray complexes.
#check TopComb.Leray.IsNearPredLeray.exists_notMem

/-- info: 'TopComb.Leray.IsNearPredLeray.exists_notMem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsNearPredLeray.exists_notMem

-- Theorem 3.2, Leray complexes.
#check TopComb.Leray.IsPredLeray.exists_notMem

/-- info: 'TopComb.Leray.IsPredLeray.exists_notMem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsPredLeray.exists_notMem

-- Theorem 3.2 in the normalization of `IsLeray`.
#check TopComb.Leray.IsLeray.exists_notMem

/-- info: 'TopComb.Leray.IsLeray.exists_notMem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_notMem

-- Theorem 1.5.
#check TopComb.exists_indep_zero_mem_convexHull_of_spanning

/-- info: 'TopComb.exists_indep_zero_mem_convexHull_of_spanning' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_indep_zero_mem_convexHull_of_spanning

-- Theorem 1.6 for vectors.
#check TopComb.exists_indep_zero_mem_convexHull

/-- info: 'TopComb.exists_indep_zero_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_indep_zero_mem_convexHull

-- Theorem 1.7.
#check TopComb.exists_constrained_transversal_zero_mem_convexHull

/-- info: 'TopComb.exists_constrained_transversal_zero_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_constrained_transversal_zero_mem_convexHull

-- Theorem 1.8 for vectors.
#check TopComb.exists_indep_mem_span_nnreal

/-- info: 'TopComb.exists_indep_mem_span_nnreal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_indep_mem_span_nnreal

-- Theorem 1.10 for vectors.
#check TopComb.exists_transversal_mem_span_nnreal_of_pairwise

/-- info: 'TopComb.exists_transversal_mem_span_nnreal_of_pairwise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transversal_mem_span_nnreal_of_pairwise

-- Theorem 1.10 for sets of vectors.
#check TopComb.exists_mem_span_nnreal_range_of_pairwise

/-- info: 'TopComb.exists_mem_span_nnreal_range_of_pairwise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_span_nnreal_range_of_pairwise

-- Observation 2.5.
#check TopComb.not_exists_transversal_cubeGraph

/-- info: 'TopComb.not_exists_transversal_cubeGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_transversal_cubeGraph

-- Corollary 2.8.
#check TopComb.exists_constrained_tverberg_partition

/-- info: 'TopComb.exists_constrained_tverberg_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_constrained_tverberg_partition

-- Corollary 2.9.
#check TopComb.exists_tverberg_partition_ne

/-- info: 'TopComb.exists_tverberg_partition_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tverberg_partition_ne

-- The sets of vectors that avoid zero.
#check TopComb.isNearPredLeray_zeroAvoidingComplex

/-- info: 'TopComb.isNearPredLeray_zeroAvoidingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNearPredLeray_zeroAvoidingComplex

-- The sets of vectors that avoid a vector.
#check TopComb.isPredLeray_vectorAvoidingComplex

/-- info: 'TopComb.isPredLeray_vectorAvoidingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPredLeray_vectorAvoidingComplex

-- Corollary 5.7.
#check TopComb.OrientedMatroid.isNearPredLeray_supportComplex

/-- info: 'TopComb.OrientedMatroid.isNearPredLeray_supportComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.isNearPredLeray_supportComplex

-- Corollary 5.14.
#check TopComb.OrientedMatroid.isPredLeray_avoidingComplex

/-- info: 'TopComb.OrientedMatroid.isPredLeray_avoidingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.isPredLeray_avoidingComplex

-- Positive circuits and convex hulls of vectors.
#check TopComb.OrientedMatroid.containsPosCircuit_ofVectors_iff

/-- info: 'TopComb.OrientedMatroid.containsPosCircuit_ofVectors_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.containsPosCircuit_ofVectors_iff

-- Hulls in oriented matroids and convex cones of vectors.
#check TopComb.OrientedMatroid.mem_hull_ofVectors_iff

/-- info: 'TopComb.OrientedMatroid.mem_hull_ofVectors_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.mem_hull_ofVectors_iff

-- Theorem 1.1 for oriented matroids.
#check TopComb.OrientedMatroid.exists_transversal_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_transversal_containsPosCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_containsPosCircuit

-- Theorem 1.3 for oriented matroids.
#check TopComb.OrientedMatroid.exists_transversal_insert_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_transversal_insert_containsPosCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_insert_containsPosCircuit

-- Theorem 1.4 for oriented matroids.
#check TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise

/-- info: 'TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise

-- Theorem 1.6.
#check TopComb.OrientedMatroid.exists_indep_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_indep_containsPosCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_indep_containsPosCircuit

-- Theorem 1.7 for oriented matroids.
#check TopComb.OrientedMatroid.exists_transversal_adj_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_transversal_adj_containsPosCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_adj_containsPosCircuit

-- Theorem 1.8.
#check TopComb.OrientedMatroid.exists_indep_mem_hull

/-- info: 'TopComb.OrientedMatroid.exists_indep_mem_hull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_indep_mem_hull

-- Theorem 1.9.
#check TopComb.OrientedMatroid.exists_transversal_mem_hull

/-- info: 'TopComb.OrientedMatroid.exists_transversal_mem_hull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_mem_hull

-- Theorem 1.10.
#check TopComb.OrientedMatroid.exists_transversal_mem_hull_of_pairwise

/-- info: 'TopComb.OrientedMatroid.exists_transversal_mem_hull_of_pairwise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_transversal_mem_hull_of_pairwise

-- Theorem 2.6 for oriented matroids.
#check TopComb.OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit

/-- info: 'TopComb.OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit

-- Theorem 2.6.
#check TopComb.OrientedMatroid.exists_mem_threeClassComplex_zero_mem_convexHull

/-- info: 'TopComb.OrientedMatroid.exists_mem_threeClassComplex_zero_mem_convexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_mem_threeClassComplex_zero_mem_convexHull
