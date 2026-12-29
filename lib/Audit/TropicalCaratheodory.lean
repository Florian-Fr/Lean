import TopComb.ColorfulCaratheodory.BasesCocircuits
import TopComb.MatroidGeometry.BasisCoverings
import TopComb.MatroidGeometry.ClutterBlocker
import TopComb.MatroidGeometry.PartitionMatroid
import TopComb.TropicalConvexity.ColorfulProgram
import TopComb.TropicalConvexity.ColorfulProgramInstance
import TopComb.TropicalConvexity.ColorfulProgramNPComplete
import TopComb.TropicalConvexity.Hull
import TopComb.TropicalConvexity.MatroidCaratheodory
import TopComb.TropicalConvexity.RankCondition
import TopComb.TropicalConvexity.SupportComplex
import TopComb.TropicalConvexity.ZeroTropicalPrograms

/-! # Audit: tropical Carathéodory theorems for matroids -/

-- Lemma 2.2: independent extensions and cocircuits
#check TopComb.MatroidGeometry.indep_insert_iff_exists_isCocircuit

/-- info: 'TopComb.MatroidGeometry.indep_insert_iff_exists_isCocircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.indep_insert_iff_exists_isCocircuit

-- Bases that meet the sets of a family, from a condition on spanning sets
#check TopComb.MatroidGeometry.exists_isBase_mem_forall_exists_mem

/-- info: 'TopComb.MatroidGeometry.exists_isBase_mem_forall_exists_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_isBase_mem_forall_exists_mem

-- Bases that meet the sets of a family, from a condition on unions of cocircuits
#check TopComb.MatroidGeometry.exists_isBase_mem_of_union_isCocircuit

/-- info: 'TopComb.MatroidGeometry.exists_isBase_mem_of_union_isCocircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_isBase_mem_of_union_isCocircuit

-- Bases that meet the sets of a family, from a condition on pairs of cocircuits
#check TopComb.MatroidGeometry.exists_isBase_of_isCocircuit_union_isCocircuit

/-- info: 'TopComb.MatroidGeometry.exists_isBase_of_isCocircuit_union_isCocircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_isBase_of_isCocircuit_union_isCocircuit

-- Bases of partition matroids
#check TopComb.MatroidGeometry.isBase_partitionMatroid_iff

/-- info: 'TopComb.MatroidGeometry.isBase_partitionMatroid_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.isBase_partitionMatroid_iff

-- Cocircuits of partition matroids
#check TopComb.MatroidGeometry.isCocircuit_partitionMatroid_iff

/-- info: 'TopComb.MatroidGeometry.isCocircuit_partitionMatroid_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.isCocircuit_partitionMatroid_iff

-- The blocker of the bases consists of the cocircuits
#check TopComb.MatroidGeometry.blocker_isBase

/-- info: 'TopComb.MatroidGeometry.blocker_isBase'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.blocker_isBase

-- The blocker of the blocker
#check TopComb.MatroidGeometry.blocker_blocker

/-- info: 'TopComb.MatroidGeometry.blocker_blocker'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.blocker_blocker

-- Proposition 2.4: bases in terms of blockers
#check TopComb.MatroidGeometry.exists_isBase_iff_forall_insert_sdiff_mem

/-- info: 'TopComb.MatroidGeometry.exists_isBase_iff_forall_insert_sdiff_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_isBase_iff_forall_insert_sdiff_mem

-- Lemma 2.6: tropical convex hulls and sectors
#check TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_iff

/-- info: 'TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_iff

-- Lemma 2.6 for the origin
#check TopComb.TropicalConvexity.zero_mem_tropicalConvexHull_iff

/-- info: 'TopComb.TropicalConvexity.zero_mem_tropicalConvexHull_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.zero_mem_tropicalConvexHull_iff

-- Lemma 2.6 in terms of the covector graph
#check TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_range_iff_covectorGraph

/-- info: 'TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_range_iff_covectorGraph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_range_iff_covectorGraph

-- Theorem 1.3: tropical colorful Caratheodory theorem for matroids
#check TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull

/-- info: 'TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull

-- Theorem 1.3 with a condition on spanning sets, for every rank
#check TopComb.TropicalConvexity.exists_isBase_coe_mem_tropicalConvexHull_of_spanning

/-- info: 'TopComb.TropicalConvexity.exists_isBase_coe_mem_tropicalConvexHull_of_spanning'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_isBase_coe_mem_tropicalConvexHull_of_spanning

-- Corollary 2.7: a base with a prescribed element
#check TopComb.TropicalConvexity.exists_isBase_mem_zero_mem_tropicalConvexHull

/-- info: 'TopComb.TropicalConvexity.exists_isBase_mem_zero_mem_tropicalConvexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_isBase_mem_zero_mem_tropicalConvexHull

-- Theorem 2.11: unions of pairs of cocircuits
#check TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union

/-- info: 'TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union

-- The tropical colorful Caratheodory theorem of Gaubert and Meunier
#check TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull

/-- info: 'TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull

-- Tropical colorful theorem, unions of a color class and a transversal
#check TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal

/--
info: 'TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal

-- Tropical colorful theorem, unions of pairs of color classes
#check TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_pairwise

/-- info: 'TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_pairwise'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_pairwise

-- The rank condition, tropical version
#check TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_tropicalConvexHull

/-- info: 'TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_tropicalConvexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_tropicalConvexHull

-- The rank condition, convex version
#check TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull

/-- info: 'TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull

-- Proposition 2.12 with as many coordinates as facets
#check TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq

/-- info: 'TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq

-- Proposition 2.12 with one coordinate less
#check TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq_iff

/-- info: 'TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq_iff

-- Theorem 2.1: cocircuits and a prescribed base
#check TopComb.exists_isBase_zero_mem_convexHull_of_isCocircuit

/-- info: 'TopComb.exists_isBase_zero_mem_convexHull_of_isCocircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBase_zero_mem_convexHull_of_isCocircuit

-- Theorem 2.1 with a prescribed element
#check TopComb.exists_isBase_mem_zero_mem_convexHull_of_isCocircuit

/-- info: 'TopComb.exists_isBase_mem_zero_mem_convexHull_of_isCocircuit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBase_mem_zero_mem_convexHull_of_isCocircuit

-- Corollary 2.3
#check TopComb.exists_isBase_mem_zero_mem_convexHull_of_spanning

/-- info: 'TopComb.exists_isBase_mem_zero_mem_convexHull_of_spanning'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBase_mem_zero_mem_convexHull_of_spanning

-- Corollary 2.10
#check TopComb.exists_isBase_zero_mem_convexHull_of_two_le_encard_inter

/-- info: 'TopComb.exists_isBase_zero_mem_convexHull_of_two_le_encard_inter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBase_zero_mem_convexHull_of_two_le_encard_inter

-- Section 3: solutions of A x = 0 with a given support
#check TopComb.TropicalConvexity.exists_tropicalMulVec_eq_zero_iff

/-- info: 'TopComb.TropicalConvexity.exists_tropicalMulVec_eq_zero_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_tropicalMulVec_eq_zero_iff

-- Section 3: colorful solutions
#check TopComb.TropicalConvexity.exists_isColorfulSolution_iff

/-- info: 'TopComb.TropicalConvexity.exists_isColorfulSolution_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_isColorfulSolution_iff

-- Section 3: colorful solutions and tropical convex hulls
#check TopComb.TropicalConvexity.exists_isColorfulSolution_homogenize_iff

/-- info: 'TopComb.TropicalConvexity.exists_isColorfulSolution_homogenize_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.exists_isColorfulSolution_homogenize_iff

-- Section 3: the instance of a matrix with a partition of the columns
#check TopComb.TropicalConvexity.TropicalColorfulInstance.ofMatrix_mem_iff

/-- info: 'TopComb.TropicalConvexity.TropicalColorfulInstance.ofMatrix_mem_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.TropicalColorfulInstance.ofMatrix_mem_iff

-- Theorem 3.3: membership in NP
#check TopComb.TropicalConvexity.tropicalColorfulProgramming_mem_NP

/-- info: 'TopComb.TropicalConvexity.tropicalColorfulProgramming_mem_NP'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.tropicalColorfulProgramming_mem_NP

-- Theorem 3.3: tropical colorful linear programming is NP-complete
#check TopComb.TropicalConvexity.tropicalColorfulProgramming_npComplete

/-- info: 'TopComb.TropicalConvexity.tropicalColorfulProgramming_npComplete'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.tropicalColorfulProgramming_npComplete

-- Theorem 3.3 for entries 0 and -∞ and classes with two elements
#check TopComb.TropicalConvexity.zeroTropicalColorfulProgramming_npComplete

/-- info: 'TopComb.TropicalConvexity.zeroTropicalColorfulProgramming_npComplete'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.zeroTropicalColorfulProgramming_npComplete

-- Theorem 3.1: tropical programs with entries 0 and -∞ are in P
#check TopComb.TropicalConvexity.zeroTropicalPrograms_mem_P

/-- info: 'TopComb.TropicalConvexity.zeroTropicalPrograms_mem_P'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.zeroTropicalPrograms_mem_P

-- Theorem 3.1: the greatest solution
#check TopComb.TropicalConvexity.ZeroTropicalProgram.isSolution_greatestZeroSet

/-- info: 'TopComb.TropicalConvexity.ZeroTropicalProgram.isSolution_greatestZeroSet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.ZeroTropicalProgram.isSolution_greatestZeroSet

-- Theorem 3.1: the greatest solution is an upper bound
#check TopComb.TropicalConvexity.ZeroTropicalProgram.IsSolution.le_zeroVector

/-- info: 'TopComb.TropicalConvexity.ZeroTropicalProgram.IsSolution.le_zeroVector'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.ZeroTropicalProgram.IsSolution.le_zeroVector

-- Theorem 3.1: the greatest solution in polynomial time
#check TopComb.TropicalConvexity.ZeroTropicalProgram.computableInPolyTime_greatestZeroSet

/-- info: 'TopComb.TropicalConvexity.ZeroTropicalProgram.computableInPolyTime_greatestZeroSet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.ZeroTropicalProgram.computableInPolyTime_greatestZeroSet

-- Theorem 3.1: programs in matrix form
#check TopComb.TropicalConvexity.ZeroTropicalProgram.exists_isSolution_ofMatrix_iff

/-- info: 'TopComb.TropicalConvexity.ZeroTropicalProgram.exists_isSolution_ofMatrix_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TropicalConvexity.ZeroTropicalProgram.exists_isSolution_ofMatrix_iff

-- The colorful Carathéodory theorem with unions of a color class and a transversal
#check TopComb.exists_colorful_zero_mem_convexHull_of_union_transversal

/-- info: 'TopComb.exists_colorful_zero_mem_convexHull_of_union_transversal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.exists_colorful_zero_mem_convexHull_of_union_transversal
