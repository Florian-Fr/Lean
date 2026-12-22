module

import TopComb.Smith.AllCoefficients

/-!
# Axiom audit for vanishing above a degree with abelian coefficients

Cohomology for the obstruction argument of Theorem 6.3 of arXiv:1502.02975.
-/

#check @TopComb.Smith.exists_primitive_finsupp_of_int
#check @TopComb.Smith.exists_relChain_splitting_of_int
#check @TopComb.Smith.subsingleton_relCohomology_of_int

/--
info: 'TopComb.Smith.exists_primitive_finsupp_of_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_primitive_finsupp_of_int

/--
info: 'TopComb.Smith.exists_relChain_splitting_of_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_relChain_splitting_of_int

/--
info: 'TopComb.Smith.subsingleton_relCohomology_of_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_relCohomology_of_int
