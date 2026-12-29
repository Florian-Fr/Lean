module

import TopComb.Shelling.SkeletaNotExtendablyShellable

/-! # Audit of the skeleta of simplices that are not extendably shellable

The statements and the axioms of the main results of `TopComb.Shelling.ShellingCompletion`,
`TopComb.Shelling.EchoComplexes` and `TopComb.Shelling.SkeletaNotExtendablyShellable`
(arXiv:2605.24732).
-/

namespace TopComb

#check @TopComb.exists_not_isShellingCompletable
/--
info: 'TopComb.exists_not_isShellingCompletable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_not_isShellingCompletable

#check @TopComb.not_isExtendablyShellable_skeleton
/--
info: 'TopComb.not_isExtendablyShellable_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isExtendablyShellable_skeleton

#check @TopComb.isAustere_echo
/--
info: 'TopComb.isAustere_echo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAustere_echo

#check @TopComb.isShellable_echo
/--
info: 'TopComb.isShellable_echo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_echo

#check @TopComb.exists_isShellingOrder_echo
/--
info: 'TopComb.exists_isShellingOrder_echo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isShellingOrder_echo

#check @TopComb.faceCount_echo
/--
info: 'TopComb.faceCount_echo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceCount_echo

#check @TopComb.not_isShellingCompletable_of_isAustere
/--
info: 'TopComb.not_isShellingCompletable_of_isAustere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellingCompletable_of_isAustere

#check @TopComb.contractible_not_isShellingCompletable_nonSpanningComplex
/--
info: 'TopComb.contractible_not_isShellingCompletable_nonSpanningComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractible_not_isShellingCompletable_nonSpanningComplex

#check @TopComb.exists_contractible_not_isShellingCompletable
/--
info: 'TopComb.exists_contractible_not_isShellingCompletable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_not_isShellingCompletable

#check @TopComb.not_isShellingCompletable_simplexJoin
/--
info: 'TopComb.not_isShellingCompletable_simplexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellingCompletable_simplexJoin

#check @TopComb.isShellingOrder_quietTriangles
/--
info: 'TopComb.isShellingOrder_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellingOrder_quietTriangles

#check @TopComb.isQuiet_quietTriangles
/--
info: 'TopComb.isQuiet_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuiet_quietTriangles

#check @TopComb.contractibleSpace_quietTriangles
/--
info: 'TopComb.contractibleSpace_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_quietTriangles

#check @TopComb.isAustere_echo_quietTriangles
/--
info: 'TopComb.isAustere_echo_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAustere_echo_quietTriangles

#check @TopComb.isShellable_echo_quietTriangles
/--
info: 'TopComb.isShellable_echo_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_echo_quietTriangles

#check @TopComb.not_isShellingCompletable_echo_quietTriangles
/--
info: 'TopComb.not_isShellingCompletable_echo_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellingCompletable_echo_quietTriangles

#check @TopComb.faceCount_echo_quietTriangles
/--
info: 'TopComb.faceCount_echo_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceCount_echo_quietTriangles

#check @TopComb.CellShelling.isShelling_ofFn
/--
info: 'TopComb.CellShelling.isShelling_ofFn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.isShelling_ofFn

#check @TopComb.CellShelling.IsShelling.eq_filter_of_minimal
/--
info: 'TopComb.CellShelling.IsShelling.eq_filter_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.eq_filter_of_minimal

end TopComb
