module

import TopComb.Cohomology.OpenComplement

/-!
# Axiom audit for the homology of open subsets with highly connected complements

Section 6 of arXiv:1502.02975.
-/

#check @TopComb.OpenComplement.isNConnected_subtypeVal
#check @TopComb.OpenComplement.isZero_singularHomology_ofSubset
#check @TopComb.OpenComplement.isZero_singularCohomology_ofSubset
#check @TopComb.OpenComplement.subsingleton_compactSupportCohomology
#check @TopComb.OpenComplement.subsingleton_singularHomology_of_isOpen

/--
info: 'TopComb.OpenComplement.isNConnected_subtypeVal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenComplement.isNConnected_subtypeVal

/--
info: 'TopComb.OpenComplement.isZero_singularHomology_ofSubset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenComplement.isZero_singularHomology_ofSubset

/--
info: 'TopComb.OpenComplement.isZero_singularCohomology_ofSubset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenComplement.isZero_singularCohomology_ofSubset

/--
info: 'TopComb.OpenComplement.subsingleton_compactSupportCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenComplement.subsingleton_compactSupportCohomology

/--
info: 'TopComb.OpenComplement.subsingleton_singularHomology_of_isOpen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenComplement.subsingleton_singularHomology_of_isOpen
