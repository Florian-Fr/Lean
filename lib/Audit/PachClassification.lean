import TopComb.TopologicalPach.PachCompactCup
import TopComb.TopologicalPach.PachHomologySphere

/-! # Axiom audit for the compact-manifold cohomological and homotopy-sphere reductions. -/

#check TopComb.TopologicalPach.exists_nonzero_complementary_cup

/-- info: 'TopComb.TopologicalPach.exists_nonzero_complementary_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_nonzero_complementary_cup

#check TopComb.TopologicalPach.exists_smul_of_nonzero_top

/-- info: 'TopComb.TopologicalPach.exists_smul_of_nonzero_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_smul_of_nonzero_top

#check TopComb.TopologicalPach.pull_top_eq_zero_of_intermediate_cohomology

/-- info: 'TopComb.TopologicalPach.pull_top_eq_zero_of_intermediate_cohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.pull_top_eq_zero_of_intermediate_cohomology

#check TopComb.TopologicalPach.cech_subsingleton_of_singular

/-- info: 'TopComb.TopologicalPach.cech_subsingleton_of_singular' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.cech_subsingleton_of_singular

#check TopComb.TopologicalPach.cech_integral_intermediate_subsingleton

/-- info: 'TopComb.TopologicalPach.cech_integral_intermediate_subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.cech_integral_intermediate_subsingleton

#check TopComb.TopologicalPach.integral_homology_sphere_of_no_intermediate_field

/-- info: 'TopComb.TopologicalPach.integral_homology_sphere_of_no_intermediate_field' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.integral_homology_sphere_of_no_intermediate_field

#check TopComb.TopologicalPach.homotopy_sphere_of_no_intermediate_field

/-- info: 'TopComb.TopologicalPach.homotopy_sphere_of_no_intermediate_field' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.homotopy_sphere_of_no_intermediate_field

#check TopComb.TopologicalPach.exists_intermediate_field_of_not_homotopy_sphere

/-- info: 'TopComb.TopologicalPach.exists_intermediate_field_of_not_homotopy_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_intermediate_field_of_not_homotopy_sphere

#check TopComb.TopologicalPach.exists_intermediate_field_of_not_sphere_of_poincare

/-- info: 'TopComb.TopologicalPach.exists_intermediate_field_of_not_sphere_of_poincare' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_intermediate_field_of_not_sphere_of_poincare
