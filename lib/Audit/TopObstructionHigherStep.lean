module

import TopComb.TopObstruction.HigherStep

/-!
# Axiom audit for changing and extending equivariant maps over a skeleton

The difference formula and extension step for Theorem 6.3 of arXiv:1502.02975.
-/

#check @TopComb.TopObstruction.Layer.exists_change
#check @TopComb.TopObstruction.Layer.change_one
#check @TopComb.TopObstruction.Layer.difference
#check @TopComb.TopObstruction.higher_step

/--
info: 'TopComb.TopObstruction.Layer.exists_change' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.Layer.exists_change

/--
info: 'TopComb.TopObstruction.Layer.change_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.Layer.change_one

/--
info: 'TopComb.TopObstruction.Layer.difference' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.Layer.difference

/--
info: 'TopComb.TopObstruction.higher_step' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.higher_step
