import TopComb.PolynomialPlanks.ZoneCorollaries

/-! # Axiom audit of the library: The zone theorem: the case of equality and corollaries

Source: Z. Jiang, A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, arXiv:1703.10550.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ZoneEquality.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

open TopComb.PolynomialPlanks

-- Theorem 1, the inequality
#check pi_le_sum_width_of_sphere_subset_zones

/-- info:
  'TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset_zones'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset_zones

-- Theorem 1, the case of equality
#check sphere_subset_zones_and_sum_width_eq_pi_iff

/-- info:
  'TopComb.PolynomialPlanks.sphere_subset_zones_and_sum_width_eq_pi_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.sphere_subset_zones_and_sum_width_eq_pi_iff

-- The angle between two of the lines
#check angle_planeVector

/-- info:
  'TopComb.PolynomialPlanks.angle_planeVector'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.angle_planeVector

-- The dual form
#check pi_div_two_le_sum_radius_of_forall_greatSphere

/-- info:
  'TopComb.PolynomialPlanks.pi_div_two_le_sum_radius_of_forall_greatSphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.pi_div_two_le_sum_radius_of_forall_greatSphere

-- Antipodal caps with a common point
#check exists_forall_mem_antipodal_cap

/-- info:
  'TopComb.PolynomialPlanks.exists_forall_mem_antipodal_cap'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_forall_mem_antipodal_cap

-- An open cap that avoids great spheres
#check exists_forall_pi_div_le_angle_greatSphere

/-- info:
  'TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle_greatSphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle_greatSphere

-- Centrally symmetric convex domains
#check exists_zone_of_centrallySymmetric

/-- info:
  'TopComb.PolynomialPlanks.exists_zone_of_centrallySymmetric'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_zone_of_centrallySymmetric

-- Zones that cover a cap
#check two_mul_radius_le_sum_width_of_cap_subset_zones

/-- info:
  'TopComb.PolynomialPlanks.two_mul_radius_le_sum_width_of_cap_subset_zones'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.two_mul_radius_le_sum_width_of_cap_subset_zones
