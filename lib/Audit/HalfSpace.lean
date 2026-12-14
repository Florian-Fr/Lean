import TopComb.MassPartition.HalfSpace

/-!
# Axiom audit of half-space masses

The continuity and affine-hyperplane replacement results used in Section 5 of
arXiv:2309.14539 depend only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

#check TopComb.MassPartition.continuous_measureReal_setOf_forall_nonneg

/-- info: 'TopComb.MassPartition.continuous_measureReal_setOf_forall_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_measureReal_setOf_forall_nonneg

#check TopComb.MassPartition.continuous_measure_upperHalf

/-- info: 'TopComb.MassPartition.continuous_measure_upperHalf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_measure_upperHalf

#check TopComb.MassPartition.continuous_halfDiff

/-- info: 'TopComb.MassPartition.continuous_halfDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_halfDiff

#check TopComb.MassPartition.measure_upperHalf_add_lowerHalf

/-- info: 'TopComb.MassPartition.measure_upperHalf_add_lowerHalf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measure_upperHalf_add_lowerHalf

#check TopComb.MassPartition.exists_far_hyperplane

/-- info: 'TopComb.MassPartition.exists_far_hyperplane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_far_hyperplane

#check TopComb.MassPartition.exists_hyperplane_ae_eq

/-- info: 'TopComb.MassPartition.exists_hyperplane_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_ae_eq
