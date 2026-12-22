module

import TopComb.TopObstruction.BoundaryCycle

/-!
# Axiom audit for the fundamental classes of facet boundaries

The relation on the boundaries of the facets of a simplex is used in the proof of the
obstruction cocycle property in arXiv:1502.02975, Theorem 6.3.
-/

#check @TopComb.TopObstruction.exists_boundaryCycle

/--
info: 'TopComb.TopObstruction.exists_boundaryCycle' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_boundaryCycle
