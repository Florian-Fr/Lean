module

import TopComb.StellarMoves.Overview

/-! Stellar and bistellar moves of simplicial complexes: face numbers, preserved properties, and the
theorems of Alexander and Pachner. Each `#print axioms` is guarded to list at most Lean's three
standard axioms. -/

#check @TopComb.StellarMoves.stellarSubdivision_disjJoin_left
/--
info: 'TopComb.StellarMoves.stellarSubdivision_disjJoin_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarSubdivision_disjJoin_left

#check @TopComb.StellarMoves.link_stellarSubdivision_insert_eq
/--
info: 'TopComb.StellarMoves.link_stellarSubdivision_insert_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.link_stellarSubdivision_insert_eq

#check @TopComb.StellarMoves.stellarSubdivision_stellarSubdivision_union
/--
info: 'TopComb.StellarMoves.stellarSubdivision_stellarSubdivision_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarSubdivision_stellarSubdivision_union

#check @TopComb.StellarMoves.stellarSubdivision_comm_of_disjoint
/--
info: 'TopComb.StellarMoves.stellarSubdivision_comm_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarSubdivision_comm_of_disjoint

#check @TopComb.StellarMoves.link_disjJoin_left
/--
info: 'TopComb.StellarMoves.link_disjJoin_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.link_disjJoin_left

#check @TopComb.StellarMoves.IsExchangeable.stellarSubdivision_stellarExchange
/--
info: 'TopComb.StellarMoves.IsExchangeable.stellarSubdivision_stellarExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsExchangeable.stellarSubdivision_stellarExchange

#check @TopComb.StellarMoves.hPolynomial_stellarSubdivision
/--
info: 'TopComb.StellarMoves.hPolynomial_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hPolynomial_stellarSubdivision

#check @TopComb.StellarMoves.fPolynomial_stellarSubdivision
/--
info: 'TopComb.StellarMoves.fPolynomial_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.fPolynomial_stellarSubdivision

#check @TopComb.StellarMoves.hNumber_stellarSubdivision
/--
info: 'TopComb.StellarMoves.hNumber_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_stellarSubdivision

#check @TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision
/--
info: 'TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision

#check @TopComb.StellarMoves.fPolynomial_bistellarMove
/--
info: 'TopComb.StellarMoves.fPolynomial_bistellarMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.fPolynomial_bistellarMove

#check @TopComb.StellarMoves.faceCount_bistellarMove
/--
info: 'TopComb.StellarMoves.faceCount_bistellarMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.faceCount_bistellarMove

#check @TopComb.StellarMoves.hPolynomial_bistellarMove
/--
info: 'TopComb.StellarMoves.hPolynomial_bistellarMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hPolynomial_bistellarMove

#check @TopComb.StellarMoves.hNumber_bistellarMove
/--
info: 'TopComb.StellarMoves.hNumber_bistellarMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_bistellarMove

#check @TopComb.StellarMoves.hNumber_sub_sub_eq_of_plHomeomorphic
/--
info: 'TopComb.StellarMoves.hNumber_sub_sub_eq_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_sub_sub_eq_of_plHomeomorphic

#check @TopComb.StellarMoves.hNumber_sub_eq_of_isCombinatorialSphere
/--
info: 'TopComb.StellarMoves.hNumber_sub_eq_of_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_sub_eq_of_isCombinatorialSphere

#check @TopComb.StellarMoves.isShellable_stellarSubdivision
/--
info: 'TopComb.StellarMoves.isShellable_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isShellable_stellarSubdivision

#check @TopComb.StellarMoves.isVertexDecomposable_stellarSubdivision
/--
info: 'TopComb.StellarMoves.isVertexDecomposable_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isVertexDecomposable_stellarSubdivision

#check @TopComb.StellarMoves.isVertexDecomposable_link
/--
info: 'TopComb.StellarMoves.isVertexDecomposable_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isVertexDecomposable_link

#check @TopComb.StellarMoves.isVertexDecomposable_simplexJoin
/--
info: 'TopComb.StellarMoves.isVertexDecomposable_simplexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isVertexDecomposable_simplexJoin

#check @TopComb.StellarMoves.isVertexDecomposable_simplexBoundary
/--
info: 'TopComb.StellarMoves.isVertexDecomposable_simplexBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isVertexDecomposable_simplexBoundary

#check @TopComb.StellarMoves.isCohenMacaulay_stellarSubdivision_iff
/--
info: 'TopComb.StellarMoves.isCohenMacaulay_stellarSubdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCohenMacaulay_stellarSubdivision_iff

#check @TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision_of_isCohenMacaulay
/--
info: 'TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision_of_isCohenMacaulay

#check @TopComb.StellarMoves.isFlag_stellarSubdivision_pair
/--
info: 'TopComb.StellarMoves.isFlag_stellarSubdivision_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isFlag_stellarSubdivision_pair

#check @TopComb.StellarMoves.card_le_two_of_isFlag_stellarSubdivision
/--
info: 'TopComb.StellarMoves.card_le_two_of_isFlag_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.card_le_two_of_isFlag_stellarSubdivision

#check @TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic
/--
info: 'TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic

#check @TopComb.StellarMoves.stellarEquivalentUpToRelabeling_iff_plHomeomorphic
/--
info: 'TopComb.StellarMoves.stellarEquivalentUpToRelabeling_iff_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarEquivalentUpToRelabeling_iff_plHomeomorphic

#check @TopComb.StellarMoves.sameStellarType_of_space_eq
/--
info: 'TopComb.StellarMoves.sameStellarType_of_space_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.sameStellarType_of_space_eq

#check @TopComb.StellarMoves.isCombinatorialBall_iff_isPLBall
/--
info: 'TopComb.StellarMoves.isCombinatorialBall_iff_isPLBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialBall_iff_isPLBall

#check @TopComb.StellarMoves.isCombinatorialSphere_iff_isPLSphere
/--
info: 'TopComb.StellarMoves.isCombinatorialSphere_iff_isPLSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_iff_isPLSphere

#check @TopComb.StellarMoves.isCombinatorialBall_iff_of_triangulates
/--
info: 'TopComb.StellarMoves.isCombinatorialBall_iff_of_triangulates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialBall_iff_of_triangulates

#check @TopComb.StellarMoves.isCombinatorialSphere_iff_of_triangulates
/--
info: 'TopComb.StellarMoves.isCombinatorialSphere_iff_of_triangulates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_iff_of_triangulates

#check @TopComb.StellarMoves.isCombinatorialManifold_iff_of_triangulates
/--
info: 'TopComb.StellarMoves.isCombinatorialManifold_iff_of_triangulates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialManifold_iff_of_triangulates

#check @TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold
/--
info: 'TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold

#check @TopComb.StellarMoves.isCombinatorialManifold_iff_of_plHomeomorphic
/--
info: 'TopComb.StellarMoves.isCombinatorialManifold_iff_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialManifold_iff_of_plHomeomorphic

#check @TopComb.StellarMoves.isCombinatorialSphere_iff_of_plHomeomorphic
/--
info: 'TopComb.StellarMoves.isCombinatorialSphere_iff_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_iff_of_plHomeomorphic

#check @TopComb.StellarMoves.isCombinatorialBall_iff_of_plHomeomorphic
/--
info: 'TopComb.StellarMoves.isCombinatorialBall_iff_of_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialBall_iff_of_plHomeomorphic

#check @TopComb.StellarMoves.IsTwoSidedShellable.bistellarEquivalentRel
/--
info: 'TopComb.StellarMoves.IsTwoSidedShellable.bistellarEquivalentRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsTwoSidedShellable.bistellarEquivalentRel

#check @TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link
/--
info: 'TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link

#check @TopComb.StellarMoves.IsClosedManifold.bistellarEquivalent
/--
info: 'TopComb.StellarMoves.IsClosedManifold.bistellarEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsClosedManifold.bistellarEquivalent

#check @TopComb.StellarMoves.BistellarEquivalent.stellarEquivalent
/--
info: 'TopComb.StellarMoves.BistellarEquivalent.stellarEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.BistellarEquivalent.stellarEquivalent

#check @TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic
/--
info: 'TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic

#check @TopComb.StellarMoves.exists_bistellarEquivalent_map_iff_plHomeomorphic
/--
info: 'TopComb.StellarMoves.exists_bistellarEquivalent_map_iff_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.exists_bistellarEquivalent_map_iff_plHomeomorphic

#check @TopComb.StellarMoves.sameBistellarType_simplexBoundary
/--
info: 'TopComb.StellarMoves.sameBistellarType_simplexBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.sameBistellarType_simplexBoundary

#check @TopComb.StellarMoves.bistellarEquivalentRel_stellarSubdivision_of_link
/--
info: 'TopComb.StellarMoves.bistellarEquivalentRel_stellarSubdivision_of_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.bistellarEquivalentRel_stellarSubdivision_of_link

#check @TopComb.StellarMoves.IsElementaryShelling.isCombinatorialManifold
/--
info: 'TopComb.StellarMoves.IsElementaryShelling.isCombinatorialManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsElementaryShelling.isCombinatorialManifold

#check @TopComb.StellarMoves.IsElementaryShelling.stellarEquivalent
/--
info: 'TopComb.StellarMoves.IsElementaryShelling.stellarEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsElementaryShelling.stellarEquivalent

#check @TopComb.StellarMoves.manifoldMoveEquivalent_iff_stellarEquivalent
/--
info: 'TopComb.StellarMoves.manifoldMoveEquivalent_iff_stellarEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.manifoldMoveEquivalent_iff_stellarEquivalent

#check @TopComb.StellarMoves.exists_manifoldMoveEquivalent_iff_plHomeomorphic
/--
info: 'TopComb.StellarMoves.exists_manifoldMoveEquivalent_iff_plHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.exists_manifoldMoveEquivalent_iff_plHomeomorphic

#check @TopComb.StellarMoves.isCombinatorialSphere_bipyramidBoundary
/--
info: 'TopComb.StellarMoves.isCombinatorialSphere_bipyramidBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_bipyramidBoundary

#check @TopComb.StellarMoves.faceCount_bipyramidBoundary
/--
info: 'TopComb.StellarMoves.faceCount_bipyramidBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.faceCount_bipyramidBoundary

#check @TopComb.StellarMoves.hNumber_bipyramidBoundary
/--
info: 'TopComb.StellarMoves.hNumber_bipyramidBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.hNumber_bipyramidBoundary

#check @TopComb.StellarMoves.coe_augFaceFinset
/--
info: 'TopComb.StellarMoves.coe_augFaceFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.coe_augFaceFinset
