module

import TopComb.TransformationGroups.UniversalTwistedQuotient

/-! Classifying spaces and the Borel construction, tom Dieck I(8.15.1), (8.17), (8.18). -/

#check @TopComb.MilnorJoin.Base
/--
info: 'TopComb.MilnorJoin.Base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.Base

#check @TopComb.MilnorJoin.proj
/--
info: 'TopComb.MilnorJoin.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.proj

#check @TopComb.MilnorJoin.exists_map_of_numeration
/--
info: 'TopComb.MilnorJoin.exists_map_of_numeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.exists_map_of_numeration

#check @TopComb.MilnorJoin.exists_map_of_charts
/--
info: 'TopComb.MilnorJoin.exists_map_of_charts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.exists_map_of_charts

#check @TopComb.MilnorJoin.exists_map
/--
info: 'TopComb.MilnorJoin.exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.exists_map

#check @TopComb.MilnorJoin.projection_equiv
/--
info: 'TopComb.MilnorJoin.projection_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.projection_equiv

#check @TopComb.MilnorJoin.entry
/--
info: 'TopComb.MilnorJoin.entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.entry

#check @TopComb.MilnorJoin.entry_pos
/--
info: 'TopComb.MilnorJoin.entry_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.entry_pos

#check @TopComb.MilnorJoin.pairWeight
/--
info: 'TopComb.MilnorJoin.pairWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.pairWeight

#check @TopComb.MilnorJoin.pairWeight_finite
/--
info: 'TopComb.MilnorJoin.pairWeight_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.pairWeight_finite

#check @TopComb.MilnorJoin.pairWeight_sum
/--
info: 'TopComb.MilnorJoin.pairWeight_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.pairWeight_sum

#check @TopComb.MilnorJoin.continuous_entry
/--
info: 'TopComb.MilnorJoin.continuous_entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.continuous_entry

#check @TopComb.MilnorJoin.continuous_pairWeight
/--
info: 'TopComb.MilnorJoin.continuous_pairWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.continuous_pairWeight

#check @TopComb.MilnorJoin.pairWeight_pos
/--
info: 'TopComb.MilnorJoin.pairWeight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.pairWeight_pos

#check @TopComb.MilnorJoin.bind
/--
info: 'TopComb.MilnorJoin.bind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.bind

#check @TopComb.MilnorJoin.bind_smul
/--
info: 'TopComb.MilnorJoin.bind_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.bind_smul

#check @TopComb.MilnorJoin.onOrbits
/--
info: 'TopComb.MilnorJoin.onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.onOrbits

#check @TopComb.MilnorJoin.homotopy_onOrbits
/--
info: 'TopComb.MilnorJoin.homotopy_onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.homotopy_onOrbits

#check @TopComb.MilnorJoin.orbitEquiv
/--
info: 'TopComb.MilnorJoin.orbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.orbitEquiv

#check @TopComb.TwistedBundle.forget_map
/--
info: 'TopComb.TwistedBundle.forget_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.forget_map

#check @TopComb.TwistedBundle.exists_fixed_map
/--
info: 'TopComb.TwistedBundle.exists_fixed_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_fixed_map

#check @TopComb.TwistedBundle.comparison_equiv
/--
info: 'TopComb.TwistedBundle.comparison_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.comparison_equiv

#check @TopComb.TwistedBundle.exists_comparison
/--
info: 'TopComb.TwistedBundle.exists_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_comparison

#check @TopComb.MilnorJoin.numeration
/--
info: 'TopComb.MilnorJoin.numeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.numeration

#check @TopComb.MilnorJoin.borelMap
/--
info: 'TopComb.MilnorJoin.borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.borelMap

#check @TopComb.MilnorJoin.borel_projection
/--
info: 'TopComb.MilnorJoin.borel_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.borel_projection

#check @TopComb.MilnorJoin.trivialAction
/--
info: 'TopComb.MilnorJoin.trivialAction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.trivialAction

#check @TopComb.TwistedBundle.comparison_join_map
/--
info: 'TopComb.TwistedBundle.comparison_join_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.comparison_join_map

#check @TopComb.TwistedBundle.comparison_square
/--
info: 'TopComb.TwistedBundle.comparison_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.comparison_square

#check @TopComb.MilnorJoin.principal
/--
info: 'TopComb.MilnorJoin.principal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.principal

#check @TopComb.MilnorJoin.orbit_fibration
/--
info: 'TopComb.MilnorJoin.orbit_fibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.orbit_fibration

#check @TopComb.MilnorJoin.division
/--
info: 'TopComb.MilnorJoin.division' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.division

#check @TopComb.MilnorJoin.lift_homotopy
/--
info: 'TopComb.MilnorJoin.lift_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.lift_homotopy

#check @TopComb.MilnorJoin.IsNumerablePrincipal
/--
info: 'TopComb.MilnorJoin.IsNumerablePrincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsNumerablePrincipal

#check @TopComb.MilnorJoin.isNumerablePrincipal_iff
/--
info: 'TopComb.MilnorJoin.isNumerablePrincipal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.isNumerablePrincipal_iff

#check @TopComb.MilnorJoin.IsEquivariantHomotopyEquiv
/--
info: 'TopComb.MilnorJoin.IsEquivariantHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsEquivariantHomotopyEquiv

#check @TopComb.MilnorJoin.snd_equiv
/--
info: 'TopComb.MilnorJoin.snd_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.snd_equiv

#check @TopComb.MilnorJoin.equiv_of_orbits
/--
info: 'TopComb.MilnorJoin.equiv_of_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.equiv_of_orbits

#check @TopComb.MilnorJoin.prod_equiv
/--
info: 'TopComb.MilnorJoin.prod_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.prod_equiv

#check @TopComb.TwistedBundle.exists_comparisons
/--
info: 'TopComb.TwistedBundle.exists_comparisons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_comparisons

#check @TopComb.TwistedBundle.normalize_join
/--
info: 'TopComb.TwistedBundle.normalize_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.normalize_join

#check @TopComb.TwistedBundle.quotient_classifying_map
/--
info: 'TopComb.TwistedBundle.quotient_classifying_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.quotient_classifying_map

#check @TopComb.TwistedBundle.quotientAction
/--
info: 'TopComb.TwistedBundle.quotientAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.quotientAction

#check @TopComb.TwistedBundle.continuous_quotientAction
/--
info: 'TopComb.TwistedBundle.continuous_quotientAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_quotientAction

#check @TopComb.TwistedBundle.quotientBase
/--
info: 'TopComb.TwistedBundle.quotientBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.quotientBase

#check @TopComb.TwistedBundle.quotient_numerable
/--
info: 'TopComb.TwistedBundle.quotient_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.quotient_numerable

#check @TopComb.MilnorJoin.trivialBorel
/--
info: 'TopComb.MilnorJoin.trivialBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.trivialBorel

#check @TopComb.MilnorJoin.trivialBorel_mk
/--
info: 'TopComb.MilnorJoin.trivialBorel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.trivialBorel_mk
