module

import TopComb.FaceNumbers.CohenMacaulay
import TopComb.FaceNumbers.Cyclic

/-! The h-vectors and face numbers of shellable and Cohen–Macaulay complexes; the upper bound theorems for
simplicial polytopes and for simplicial spheres. -/

#check TopComb.FaceNumbers.hNumber_le_of_isShellable
/--
info: 'TopComb.FaceNumbers.hNumber_le_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_le_of_isShellable

#check TopComb.FaceNumbers.isShellable_boundaryComplex
/--
info: 'TopComb.FaceNumbers.isShellable_boundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isShellable_boundaryComplex

#check TopComb.FaceNumbers.hNumber_sub_eq_boundaryComplex
/--
info: 'TopComb.FaceNumbers.hNumber_sub_eq_boundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_sub_eq_boundaryComplex

#check TopComb.FaceNumbers.augFaceCount_le_cyclicFaceNumber
/--
info: 'TopComb.FaceNumbers.augFaceCount_le_cyclicFaceNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.augFaceCount_le_cyclicFaceNumber

#check TopComb.FaceNumbers.faceCount_le_of_isShellable
/--
info: 'TopComb.FaceNumbers.faceCount_le_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_le_of_isShellable

#check TopComb.FaceNumbers.faceCount_le_of_isEulerianSphere
/--
info: 'TopComb.FaceNumbers.faceCount_le_of_isEulerianSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_le_of_isEulerianSphere

#check TopComb.FaceNumbers.faceCount_boundaryComplex_le
/--
info: 'TopComb.FaceNumbers.faceCount_boundaryComplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_boundaryComplex_le

#check TopComb.FaceNumbers.hNumber_boundaryComplex_le
/--
info: 'TopComb.FaceNumbers.hNumber_boundaryComplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_boundaryComplex_le

#check TopComb.FaceNumbers.hNumber_cyclic
/--
info: 'TopComb.FaceNumbers.hNumber_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_cyclic

#check TopComb.FaceNumbers.faceCount_cyclic
/--
info: 'TopComb.FaceNumbers.faceCount_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_cyclic

#check TopComb.FaceNumbers.faceCount_boundaryComplex_le_cyclic
/--
info: 'TopComb.FaceNumbers.faceCount_boundaryComplex_le_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_boundaryComplex_le_cyclic

#check TopComb.FaceNumbers.finrank_cyclesOfCard_zmod_two
/--
info: 'TopComb.FaceNumbers.finrank_cyclesOfCard_zmod_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.finrank_cyclesOfCard_zmod_two

#check TopComb.FaceNumbers.isEulerianSphere_of_isCohenMacaulay_zmod_two
/--
info: 'TopComb.FaceNumbers.isEulerianSphere_of_isCohenMacaulay_zmod_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isEulerianSphere_of_isCohenMacaulay_zmod_two

#check TopComb.FaceNumbers.contractibleSpace_faceDeletion
/--
info: 'TopComb.FaceNumbers.contractibleSpace_faceDeletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.contractibleSpace_faceDeletion

#check TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere
/--
info: 'TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere

#check TopComb.FaceNumbers.isEulerianSphere_of_homeomorph_sphere
/--
info: 'TopComb.FaceNumbers.isEulerianSphere_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isEulerianSphere_of_homeomorph_sphere

#check TopComb.FaceNumbers.isEulerianSphere_of_isCombinatorialSphere
/--
info: 'TopComb.FaceNumbers.isEulerianSphere_of_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isEulerianSphere_of_isCombinatorialSphere

#check TopComb.FaceNumbers.hNumber_nonneg_of_isCohenMacaulay
/--
info: 'TopComb.FaceNumbers.hNumber_nonneg_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_nonneg_of_isCohenMacaulay

#check TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay
/--
info: 'TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay

#check TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay
/--
info: 'TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay

#check TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere
/--
info: 'TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere

#check TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay_zmod_two
/--
info: 'TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay_zmod_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.faceCount_le_of_isCohenMacaulay_zmod_two
