module

import TopComb.TopObstruction.Higher

/-!
# Axiom audit for the equivariant map to a punctured representation

The obstruction argument of Theorem 6.3 of arXiv:1502.02975.
-/

#check @TopComb.TopObstruction.simplyConnectedSpace_punctured
#check @TopComb.TopObstruction.exists_punctured_homotopy
#check @TopComb.TopObstruction.exists_equivariant_of_skeleton
#check @TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge

/--
info: 'TopComb.TopObstruction.simplyConnectedSpace_punctured' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.simplyConnectedSpace_punctured

/--
info: 'TopComb.TopObstruction.exists_punctured_homotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_punctured_homotopy

/--
info: 'TopComb.TopObstruction.exists_equivariant_of_skeleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_equivariant_of_skeleton

/--
info: 'TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge
