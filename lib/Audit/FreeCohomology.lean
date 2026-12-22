module

import TopComb.MassPartition.FreeCohomology

/-!
# Axiom audit for the cohomological dimension bound on the free configuration space

Section 6 of arXiv:1502.02975.
-/

#check @TopComb.subsingleton_cohomology_of_homology_all
#check @TopComb.MassPartition.finiteCWType_freeOpens
#check @TopComb.MassPartition.subsingleton_cohomology_freeOpens_of_lt

/--
info: 'TopComb.subsingleton_cohomology_of_homology_all' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_of_homology_all

/--
info: 'TopComb.MassPartition.finiteCWType_freeOpens' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.finiteCWType_freeOpens

/--
info: 'TopComb.MassPartition.subsingleton_cohomology_freeOpens_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_cohomology_freeOpens_of_lt
