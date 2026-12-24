import TopComb.Trisp.ReducedCohomology

/-! Axiom audit of the reduced cohomology of trisps. -/

/--
info: 'TopComb.GluingData.constantCochain_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.constantCochain_apply

/--
info: 'TopComb.GluingData.coboundary_comp_constantCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coboundary_comp_constantCochain

/--
info: 'TopComb.GluingData.range_augmentedCochains_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.range_augmentedCochains_d

/--
info: 'TopComb.GluingData.ker_augmentedCochains_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ker_augmentedCochains_d

/--
info: 'TopComb.GluingData.nonempty_cohomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.nonempty_cohomology_zero_equiv

/--
info: 'TopComb.GluingData.reducedCohomology_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.reducedCohomology_succ
