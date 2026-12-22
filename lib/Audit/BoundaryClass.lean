module

import TopComb.TopObstruction.BoundaryClass

/-!
# Axiom audit for obstruction classes of simplex boundaries

The boundary class takes values in the homotopy group of the target, as in
arXiv:1502.02975, Theorem 6.3.
-/

#check @TopComb.TopObstruction.layerHomeomorph_coface
#check @TopComb.TopObstruction.isConnBelow_simplex_skeleton
#check @TopComb.TopObstruction.nonempty_obBoundary_homeomorph_sphere
#check @TopComb.TopObstruction.exists_boundaryClass

/--
info: 'TopComb.TopObstruction.layerHomeomorph_coface' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.layerHomeomorph_coface

/--
info: 'TopComb.TopObstruction.isConnBelow_simplex_skeleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.isConnBelow_simplex_skeleton

/--
info: 'TopComb.TopObstruction.nonempty_obBoundary_homeomorph_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.nonempty_obBoundary_homeomorph_sphere

/--
info: 'TopComb.TopObstruction.exists_boundaryClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_boundaryClass
