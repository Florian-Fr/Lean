import TopComb.ManyMeasures.SphereEquipartition

/-! # Axiom audit of the library: balanced convex partitions of measures

The theorems of P. Soberón, *Balanced convex partitions of measures in `ℝ^d`*, Mathematika 58
(2012), 71–76 (arXiv:1010.6191). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/BalancedConvexPartitions.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1
#check TopComb.ManyMeasures.exists_isConvexPartition_measure_eq_one

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_measure_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_measure_eq_one

-- Theorem 1, for all total masses
#check TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq

-- Corollary 1
#check TopComb.ManyMeasures.exists_properCone_partition_sphere_eq_one

/-- info: 'TopComb.ManyMeasures.exists_properCone_partition_sphere_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_properCone_partition_sphere_eq_one

-- Corollary 1, for all total masses
#check TopComb.ManyMeasures.exists_properCone_partition_sphere

/-- info: 'TopComb.ManyMeasures.exists_properCone_partition_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_properCone_partition_sphere

-- Partitions into convex cones for measures on ℝ^(d+1)
#check TopComb.ManyMeasures.exists_properCone_partition

/-- info: 'TopComb.ManyMeasures.exists_properCone_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_properCone_partition

-- The separation of two parts by a hyperplane
#check TopComb.ManyMeasures.IsConvexPartition.exists_norm_eq_one_separation

/-- info: 'TopComb.ManyMeasures.IsConvexPartition.exists_norm_eq_one_separation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.IsConvexPartition.exists_norm_eq_one_separation
