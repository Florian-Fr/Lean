module

import TopComb.MassPartition.FreeVanishing

/-!
# Axiom audit for vanishing above degree `(d − 1)k + 1` on `Z_{d,k}`

Section 6 of arXiv:1502.02975.
-/

#check @TopComb.MassPartition.subsingleton_homology_freeOpens_of_lt
#check @TopComb.MassPartition.subsingleton_homology_freeOpens_ring_of_lt

/--
info: 'TopComb.MassPartition.subsingleton_homology_freeOpens_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_homology_freeOpens_of_lt

/--
info: 'TopComb.MassPartition.subsingleton_homology_freeOpens_ring_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_homology_freeOpens_ring_of_lt
