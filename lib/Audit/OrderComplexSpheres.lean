module

import TopComb.Examples.OrderComplexSpheres

/-!
# Axiom audit: posets whose order complexes are spheres

The statements of the results on posets whose order complexes are spheres,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.CrossPoset
/--
info: 'TopComb.CrossPoset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossPoset

#check TopComb.CrossPoset.le_iff_reflTransGen
/--
info: 'TopComb.CrossPoset.le_iff_reflTransGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossPoset.le_iff_reflTransGen

#check TopComb.CrossPoset.equivProd
/--
info: 'TopComb.CrossPoset.equivProd' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossPoset.equivProd

#check TopComb.orderComplex_crossPoset
/--
info: 'TopComb.orderComplex_crossPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplex_crossPoset

#check TopComb.nonempty_homeomorph_orderComplex_crossPoset
/--
info: 'TopComb.nonempty_homeomorph_orderComplex_crossPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_orderComplex_crossPoset

#check TopComb.ProperSubset
/--
info: 'TopComb.ProperSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSubset

#check TopComb.properSubsetOrderIso
/--
info: 'TopComb.properSubsetOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSubsetOrderIso

#check TopComb.orderComplexProperSubsetHomeomorph
/--
info: 'TopComb.orderComplexProperSubsetHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplexProperSubsetHomeomorph

#check TopComb.nonempty_homeomorph_orderComplex_properSubset
/--
info: 'TopComb.nonempty_homeomorph_orderComplex_properSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_orderComplex_properSubset
