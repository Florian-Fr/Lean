module

import TopComb.TransformationGroups.TwistedMotion

/-! Transport of numerable twisted bundles, tom Dieck I(8.13) and I(8.15). -/

#check @TopComb.IsTwistedBundle.motion_of_translation
/--
info: 'TopComb.IsTwistedBundle.motion_of_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.motion_of_translation

#check @TopComb.TwistedMotion.follow
/--
info: 'TopComb.TwistedMotion.follow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedMotion.follow

#check @TopComb.TwistedMotion.liftEnd
/--
info: 'TopComb.TwistedMotion.liftEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedMotion.liftEnd

#check @TopComb.IsTwistedBundle.exists_motion
/--
info: 'TopComb.IsTwistedBundle.exists_motion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_motion
