module

import TopComb.Smith.TopVanishing

/-!
# Axiom audit for vanishing above a degree on orbit complexes

Bredon's Exercise III.9 (*Introduction to Compact Transformation Groups*, p. 168) in mod `p`
homology and in integral cohomology, Lemma 6.4 of arXiv:1502.02975 (`Smith/TopVanishing.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.quotient_subsingleton_homology_ge_of_card_eq_prime
#check @TopComb.Smith.quotient_subsingleton_homology_ge_of_isPGroup
#check @TopComb.Smith.quotient_subsingleton_homology_ge
#check @TopComb.Smith.subsingleton_of_finite_of_surjective_smul
#check @TopComb.Smith.subsingleton_relCohomology_succ_iff
#check @TopComb.Smith.subsingleton_relCohomology_modP_iff
#check @TopComb.Smith.coeffShortComplex_shortExact
#check @TopComb.Smith.subsingleton_relCohomology_modPCoeff
#check @TopComb.Smith.surjective_smul_relCohomology_int
#check @TopComb.Smith.finite_relCohomology_int
#check @TopComb.Smith.subsingleton_homology_modP_of_int
#check @TopComb.Smith.subsingleton_cohomology_int_of_modP
#check @TopComb.Smith.quotient_subsingleton_cohomology_int_gt_of_isOrbitOrder
#check @TopComb.Smith.subsingleton_cohomology_order_switch
#check @TopComb.Smith.quotient_subsingleton_cohomology_int_gt

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_ge_of_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_ge_of_card_eq_prime

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_ge_of_isPGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_ge_of_isPGroup

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_ge

/--
info: 'TopComb.Smith.subsingleton_of_finite_of_surjective_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_of_finite_of_surjective_smul

/--
info: 'TopComb.Smith.subsingleton_relCohomology_succ_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_relCohomology_succ_iff

/--
info: 'TopComb.Smith.subsingleton_relCohomology_modP_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_relCohomology_modP_iff

/--
info: 'TopComb.Smith.coeffShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.coeffShortComplex_shortExact

/--
info: 'TopComb.Smith.subsingleton_relCohomology_modPCoeff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_relCohomology_modPCoeff

/--
info: 'TopComb.Smith.surjective_smul_relCohomology_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_smul_relCohomology_int

/--
info: 'TopComb.Smith.finite_relCohomology_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.finite_relCohomology_int

/--
info: 'TopComb.Smith.subsingleton_homology_modP_of_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_homology_modP_of_int

/--
info: 'TopComb.Smith.subsingleton_cohomology_int_of_modP' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_cohomology_int_of_modP

/--
info: 'TopComb.Smith.quotient_subsingleton_cohomology_int_gt_of_isOrbitOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_cohomology_int_gt_of_isOrbitOrder

/--
info: 'TopComb.Smith.subsingleton_cohomology_order_switch' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_cohomology_order_switch

/--
info: 'TopComb.Smith.quotient_subsingleton_cohomology_int_gt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_cohomology_int_gt
