module

import TopComb.MassPartition.FreeNonvanishing

/-!
# Axiom audit for nonvanishing on `Z_{d,k}` in degree `(d − 1)k + 1`

The manifold of unit tangent tuples, its top cohomology and its realization as a retract of the
free configuration space (arXiv:1502.02975, Section 6).
-/

#check @TopComb.MassPartition.TangentTuples.trivialization
#check @TopComb.MassPartition.TangentTuples.charts
#check @TopComb.MassPartition.TangentTuples.simplyConnectedSpace
#check @TopComb.MassPartition.TangentTuples.nontrivial_cohomology
#check @TopComb.MassPartition.TangentTuples.directions_atHeights
#check @TopComb.MassPartition.nontrivial_cohomology_freeOpens

/--
info: 'TopComb.MassPartition.TangentTuples.trivialization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.TangentTuples.trivialization

/--
info: 'TopComb.MassPartition.TangentTuples.charts' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.TangentTuples.charts

/--
info: 'TopComb.MassPartition.TangentTuples.simplyConnectedSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.TangentTuples.simplyConnectedSpace

/--
info: 'TopComb.MassPartition.TangentTuples.nontrivial_cohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.TangentTuples.nontrivial_cohomology

/--
info: 'TopComb.MassPartition.TangentTuples.directions_atHeights' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.TangentTuples.directions_atHeights

/--
info: 'TopComb.MassPartition.nontrivial_cohomology_freeOpens' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.nontrivial_cohomology_freeOpens
