module

import TopComb.MassPartition.FreeMapsHigher

/-!
# Axiom audit for the spine cohomology and equivariant maps of Theorem 6.1 of arXiv:1502.02975
-/

#check @TopComb.MassPartition.subsingleton_spine_cohomology_of_lt
#check @TopComb.MassPartition.exists_wkMap_of_cohdim_lt

/--
info: 'TopComb.MassPartition.subsingleton_spine_cohomology_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_spine_cohomology_of_lt

/--
info: 'TopComb.MassPartition.exists_wkMap_of_cohdim_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_wkMap_of_cohdim_lt
