module

import TopComb.GrunbaumColoring.Counterexamples
import TopComb.GrunbaumColoring.SuccessiveDotProducts
import TopComb.GrunbaumColoring.SurfaceDuality

/-! Counterexamples to Grünbaum's conjecture on edge colourings of triangulated surfaces. -/

#check TopComb.GrunbaumColoring.IsTaitColoring.parity
/--
info: 'TopComb.GrunbaumColoring.IsTaitColoring.parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsTaitColoring.parity

#check TopComb.GrunbaumColoring.edgeColorable_three_iff
/--
info: 'TopComb.GrunbaumColoring.edgeColorable_three_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.edgeColorable_three_iff

#check TopComb.GrunbaumColoring.two_mul_card_edgeSet
/--
info: 'TopComb.GrunbaumColoring.two_mul_card_edgeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.two_mul_card_edgeSet

#check TopComb.GrunbaumColoring.RotationSystem.isPolyhedral_iff_of_isCubic
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.isPolyhedral_iff_of_isCubic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.isPolyhedral_iff_of_isCubic

#check TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next
/--
info: 'TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next

#check TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four
/--
info: 'TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four

#check TopComb.GrunbaumColoring.IsDotProduct.isCubic
/--
info: 'TopComb.GrunbaumColoring.IsDotProduct.isCubic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsDotProduct.isCubic

#check TopComb.GrunbaumColoring.IsDotProduct.not_edgeColorable
/--
info: 'TopComb.GrunbaumColoring.IsDotProduct.not_edgeColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsDotProduct.not_edgeColorable

#check TopComb.GrunbaumColoring.IsStepMap.isSimpleContraction
/--
info: 'TopComb.GrunbaumColoring.IsStepMap.isSimpleContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsStepMap.isSimpleContraction

#check TopComb.GrunbaumColoring.IsStepMap.alternatesAt_iff
/--
info: 'TopComb.GrunbaumColoring.IsStepMap.alternatesAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsStepMap.alternatesAt_iff

#check TopComb.GrunbaumColoring.IsIteratedDotProduct.not_edgeColorable
/--
info: 'TopComb.GrunbaumColoring.IsIteratedDotProduct.not_edgeColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsIteratedDotProduct.not_edgeColorable

#check TopComb.GrunbaumColoring.exists_isIteratedDotProduct
/--
info: 'TopComb.GrunbaumColoring.exists_isIteratedDotProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_isIteratedDotProduct

#check TopComb.GrunbaumColoring.IsStarProduct.hasPolyhedralEmbedding
/--
info: 'TopComb.GrunbaumColoring.IsStarProduct.hasPolyhedralEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsStarProduct.hasPolyhedralEmbedding

#check TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff
/--
info: 'TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff

#check TopComb.GrunbaumColoring.exists_isStarProduct
/--
info: 'TopComb.GrunbaumColoring.exists_isStarProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_isStarProduct

#check TopComb.GrunbaumColoring.CubicTable.IsValid.hasPolyhedralEmbedding
/--
info: 'TopComb.GrunbaumColoring.CubicTable.IsValid.hasPolyhedralEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.CubicTable.IsValid.hasPolyhedralEmbedding

#check TopComb.GrunbaumColoring.not_edgeColorable_of_noTaitColoring
/--
info: 'TopComb.GrunbaumColoring.not_edgeColorable_of_noTaitColoring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.not_edgeColorable_of_noTaitColoring

#check TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark
/--
info: 'TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark

#check TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty
/--
info: 'TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty

#check TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph
/--
info: 'TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph

#check TopComb.GrunbaumColoring.isDotProduct_dotGraph
/--
info: 'TopComb.GrunbaumColoring.isDotProduct_dotGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.isDotProduct_dotGraph

#check TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph
/--
info: 'TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph

#check TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph
/--
info: 'TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph

#check TopComb.GrunbaumColoring.not_edgeColorable_genusThreeGraph
/--
info: 'TopComb.GrunbaumColoring.not_edgeColorable_genusThreeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.not_edgeColorable_genusThreeGraph

#check TopComb.GrunbaumColoring.isStarProduct_genusFourGraph
/--
info: 'TopComb.GrunbaumColoring.isStarProduct_genusFourGraph' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.isStarProduct_genusFourGraph

#check TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusFourGraph
/--
info: 'TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusFourGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusFourGraph

#check TopComb.GrunbaumColoring.not_edgeColorable_genusFourGraph
/--
info: 'TopComb.GrunbaumColoring.not_edgeColorable_genusFourGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.not_edgeColorable_genusFourGraph

#check TopComb.GrunbaumColoring.exists_genus_three_and_four
/--
info: 'TopComb.GrunbaumColoring.exists_genus_three_and_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_genus_three_and_four

#check TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le
/--
info: 'TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le

#check TopComb.GrunbaumColoring.RotationSystem.isTriangulatedSurface_dualComplex
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.isTriangulatedSurface_dualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.isTriangulatedSurface_dualComplex

#check TopComb.GrunbaumColoring.RotationSystem.isConnectedComplex_dualComplex
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.isConnectedComplex_dualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.isConnectedComplex_dualComplex

#check TopComb.GrunbaumColoring.RotationSystem.isOrientable_dualComplex
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.isOrientable_dualComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.isOrientable_dualComplex

#check TopComb.GrunbaumColoring.RotationSystem.exists_isGrunbaumColoring_dualComplex_iff
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.exists_isGrunbaumColoring_dualComplex_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.exists_isGrunbaumColoring_dualComplex_iff

#check TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph
/--
info: 'TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph

#check TopComb.GrunbaumColoring.isCubic_dualGraph
/--
info: 'TopComb.GrunbaumColoring.isCubic_dualGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.isCubic_dualGraph

#check TopComb.GrunbaumColoring.Flag.sameFace_iff
/--
info: 'TopComb.GrunbaumColoring.Flag.sameFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.Flag.sameFace_iff

#check TopComb.GrunbaumColoring.Flag.isPolyhedral_rotationSystem
/--
info: 'TopComb.GrunbaumColoring.Flag.isPolyhedral_rotationSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.Flag.isPolyhedral_rotationSystem

#check TopComb.GrunbaumColoring.Flag.hasGenus_rotationSystem
/--
info: 'TopComb.GrunbaumColoring.Flag.hasGenus_rotationSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.Flag.hasGenus_rotationSystem

#check TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph
/--
info: 'TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph

#check TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff
/--
info: 'TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff

#check TopComb.GrunbaumColoring.exists_triangulation_genus_three
/--
info: 'TopComb.GrunbaumColoring.exists_triangulation_genus_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_triangulation_genus_three

#check TopComb.GrunbaumColoring.exists_triangulation_genus_four
/--
info: 'TopComb.GrunbaumColoring.exists_triangulation_genus_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_triangulation_genus_four

#check TopComb.GrunbaumColoring.exists_triangulation_of_three_le
/--
info: 'TopComb.GrunbaumColoring.exists_triangulation_of_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrunbaumColoring.exists_triangulation_of_three_le
