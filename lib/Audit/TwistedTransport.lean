module

import TopComb.TransformationGroups.TwistedTransportFinite

/-! Axiom audit for twisted bundle pullbacks, transport along a cylinder,
and isomorphisms induced by homotopies. -/

#check @TopComb.IsTwistedBundle.pullback
/--
info: 'TopComb.IsTwistedBundle.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullback

#check @TopComb.IsTwistedBundle.pullbacksIso_of_map
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_map

#check @TopComb.IsTwistedBundle.pullbacksIso_of_transport
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_transport

#check @TopComb.IsTwistedBundle.isCoveringMap
/--
info: 'TopComb.IsTwistedBundle.isCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isCoveringMap

#check @TopComb.IsTwistedBundle.hasTransport_of_discrete
/--
info: 'TopComb.IsTwistedBundle.hasTransport_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.hasTransport_of_discrete

#check @TopComb.IsTwistedBundle.pullbacksIso_of_discrete
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_discrete

#check @TopComb.IsTwistedBundle.isLocallyTrivial_pullback
/--
info: 'TopComb.IsTwistedBundle.isLocallyTrivial_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isLocallyTrivial_pullback

#check @TopComb.IsTwistedBundle.hasTransport_of_finite
/--
info: 'TopComb.IsTwistedBundle.hasTransport_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.hasTransport_of_finite

#check @TopComb.IsTwistedBundle.pullbacksIso_of_finite
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_finite
