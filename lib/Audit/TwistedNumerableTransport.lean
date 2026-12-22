module

import TopComb.TransformationGroups.TwistedNumerableTransport

/-! Transport of numerable twisted bundles, tom Dieck I(8.13) and I(8.15). -/

#check @TopComb.IsTwistedBundle.liftEnd_of_map
/--
info: 'TopComb.IsTwistedBundle.liftEnd_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.liftEnd_of_map

#check @TopComb.IsTwistedBundle.liftEnd_of_numerable
/--
info: 'TopComb.IsTwistedBundle.liftEnd_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.liftEnd_of_numerable

#check @TopComb.IsTwistedBundle.hasTransport_of_numerable
/--
info: 'TopComb.IsTwistedBundle.hasTransport_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.hasTransport_of_numerable

#check @TopComb.IsTwistedBundle.pullbacksIso_of_numerable
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_numerable
