module

import TopComb.CellPosets.Overview

/-! # Axiom audit of the library: regular CW complexes from posets

Prints the principal statements of `TopComb/CellPosets` (the theorem of A. Björner on CW posets and
its applications) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CellPosets.lean`. -/

#check TopComb.CellPosets.BallFamily.isRegularCW
/--
info: 'TopComb.CellPosets.BallFamily.isRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.BallFamily.isRegularCW

#check TopComb.CellPosets.BallFamily.facePosetIso
/--
info: 'TopComb.CellPosets.BallFamily.facePosetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.BallFamily.facePosetIso

#check TopComb.CellPosets.sphereDim_lt
/--
info: 'TopComb.CellPosets.sphereDim_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.sphereDim_lt

#check TopComb.CellPosets.exists_isRegularCW
/--
info: 'TopComb.CellPosets.exists_isRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.exists_isRegularCW

#check TopComb.CellPosets.hasSphericalLowerIntervals_iff
/--
info: 'TopComb.CellPosets.hasSphericalLowerIntervals_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.hasSphericalLowerIntervals_iff

#check TopComb.CellPosets.lowerFrontierHomeomorph
/--
info: 'TopComb.CellPosets.lowerFrontierHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.lowerFrontierHomeomorph

#check TopComb.CellPosets.hasSphericalLowerIntervals_facePoset
/--
info: 'TopComb.CellPosets.hasSphericalLowerIntervals_facePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.hasSphericalLowerIntervals_facePoset

#check TopComb.CellPosets.isCWPoset_iff
/--
info: 'TopComb.CellPosets.isCWPoset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.isCWPoset_iff

#check TopComb.CellPosets.hasSphericalLowerIntervals_of_isThinPoset
/--
info: 'TopComb.CellPosets.hasSphericalLowerIntervals_of_isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.hasSphericalLowerIntervals_of_isThinPoset

#check TopComb.CellPosets.exists_regular_sphere_of_isThinPoset
/--
info: 'TopComb.CellPosets.exists_regular_sphere_of_isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.exists_regular_sphere_of_isThinPoset

#check TopComb.CellPosets.exists_regular_sphere_of_hasImprovements
/--
info: 'TopComb.CellPosets.exists_regular_sphere_of_hasImprovements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.exists_regular_sphere_of_hasImprovements

#check TopComb.CellPosets.hasSphericalLowerIntervals_bruhat
/--
info: 'TopComb.CellPosets.hasSphericalLowerIntervals_bruhat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.hasSphericalLowerIntervals_bruhat

#check TopComb.CellPosets.isCWPoset_bruhat
/--
info: 'TopComb.CellPosets.isCWPoset_bruhat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.isCWPoset_bruhat

#check TopComb.CellPosets.exists_regular_sphere_bruhat
/--
info: 'TopComb.CellPosets.exists_regular_sphere_bruhat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPosets.exists_regular_sphere_bruhat
