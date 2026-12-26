module

import TopComb.EmbeddedComplexes.Overview

/-! Complexes embedded in spheres: Fáry's theorem in higher dimensions, the bound of Grünbaum, Kalai
and Sarkaria for embedded complexes, the crossing number inequality. -/

#check TopComb.EmbeddedComplexes.stellarEquivalent_edgeContraction
/--
info: 'TopComb.EmbeddedComplexes.stellarEquivalent_edgeContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.stellarEquivalent_edgeContraction

#check TopComb.EmbeddedComplexes.isCombinatorialSphere_edgeContraction
/--
info: 'TopComb.EmbeddedComplexes.isCombinatorialSphere_edgeContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isCombinatorialSphere_edgeContraction

#check TopComb.EmbeddedComplexes.isClosedManifold_edgeContraction
/--
info: 'TopComb.EmbeddedComplexes.isClosedManifold_edgeContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isClosedManifold_edgeContraction

#check TopComb.EmbeddedComplexes.exists_isClosedManifold_of_plHomeomorphic
/--
info: 'TopComb.EmbeddedComplexes.exists_isClosedManifold_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.exists_isClosedManifold_of_plHomeomorphic

#check TopComb.EmbeddedComplexes.isSphereSubcomplex_iff_of_plHomeomorphic
/--
info: 'TopComb.EmbeddedComplexes.isSphereSubcomplex_iff_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isSphereSubcomplex_iff_of_plHomeomorphic

#check TopComb.EmbeddedComplexes.isSphereSubcomplex_of_triangulates
/--
info: 'TopComb.EmbeddedComplexes.isSphereSubcomplex_of_triangulates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isSphereSubcomplex_of_triangulates

#check TopComb.EmbeddedComplexes.isSphereSubcomplex_of_isPLOn
/--
info: 'TopComb.EmbeddedComplexes.isSphereSubcomplex_of_isPLOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isSphereSubcomplex_of_isPLOn

#check TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plEmbeds
/--
info: 'TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plEmbeds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plEmbeds

#check TopComb.EmbeddedComplexes.IsSphereSubcomplex.faceCount_le
/--
info: 'TopComb.EmbeddedComplexes.IsSphereSubcomplex.faceCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.IsSphereSubcomplex.faceCount_le

#check TopComb.EmbeddedComplexes.faceCount_le_of_isPLOn
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_of_isPLOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_of_isPLOn

#check TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_isPLOn
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_isPLOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_isPLOn

#check TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds

#check TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_plEmbeds
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_plEmbeds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_plEmbeds

#check TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs

#check TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs_affMap
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs_affMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs_affMap

#check TopComb.EmbeddedComplexes.faceCount_le_of_disjoint_images
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_of_disjoint_images' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_of_disjoint_images

#check TopComb.EmbeddedComplexes.faceCount_le_of_injective
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_of_injective

#check TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_injective
/--
info: 'TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_le_mul_choose_of_injective

#check TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs
/--
info: 'TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs

#check TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs
/--
info: 'TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs

#check TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs_affMap
/--
info: 'TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs_affMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs_affMap

#check TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap
/--
info: 'TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap

#check TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_three
/--
info: 'TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_three

#check TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_two
/--
info: 'TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_two
