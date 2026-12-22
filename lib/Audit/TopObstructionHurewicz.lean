module

import TopComb.TopObstruction.Hurewicz

/-!
# Axiom audit for the map from homology of the source to homotopy of the target

Theorem 6.3 of arXiv:1502.02975 uses these maps for the skeleta of simplices.
-/

#check @TopComb.TopObstruction.liftClass
#check @TopComb.TopObstruction.liftClass_hurewiczIntHom
#check @TopComb.TopObstruction.liftClass_comp
#check @TopComb.TopObstruction.liftClass_homotopic
#check @TopComb.TopObstruction.liftClass_of_nullhomotopic
#check @TopComb.TopObstruction.liftClass_eq_zero_iff
#check @TopComb.TopObstruction.surjective_liftClass

/--
info: 'TopComb.TopObstruction.liftClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass

/--
info: 'TopComb.TopObstruction.liftClass_hurewiczIntHom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass_hurewiczIntHom

/--
info: 'TopComb.TopObstruction.liftClass_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass_comp

/--
info: 'TopComb.TopObstruction.liftClass_homotopic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass_homotopic

/--
info: 'TopComb.TopObstruction.liftClass_of_nullhomotopic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass_of_nullhomotopic

/--
info: 'TopComb.TopObstruction.liftClass_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.liftClass_eq_zero_iff

/--
info: 'TopComb.TopObstruction.surjective_liftClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.surjective_liftClass
