module

import TopComb.TopObstruction.RestrictStep

/-!
# Axiom audit for the obstruction cocycle on a skeleton

The cochain step of Theorem 6.3 of arXiv:1502.02975.
-/

#check @TopComb.TopObstruction.restrictFace_comp
#check @TopComb.TopObstruction.exists_correction

/--
info: 'TopComb.TopObstruction.restrictFace_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.restrictFace_comp

/--
info: 'TopComb.TopObstruction.exists_correction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_correction
