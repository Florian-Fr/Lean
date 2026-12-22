module

import TopComb.TransformationGroups.TwistedClassification

/-! Classifying maps for numerable twisted bundles, tom Dieck I §8, pp. 59–60. -/

#check @TopComb.TwistedBundle.exists_iso_join_pullback
/--
info: 'TopComb.TwistedBundle.exists_iso_join_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_iso_join_pullback

#check @TopComb.TwistedBundle.homotopy_of_pullbacksIso
/--
info: 'TopComb.TwistedBundle.homotopy_of_pullbacksIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.homotopy_of_pullbacksIso

#check @TopComb.TwistedBundle.numerable_join_pullback
/--
info: 'TopComb.TwistedBundle.numerable_join_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.numerable_join_pullback

#check @TopComb.TwistedBundle.pullbacksIso_iff
/--
info: 'TopComb.TwistedBundle.pullbacksIso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.pullbacksIso_iff
