module

import TopComb.Coupled.Basic
import TopComb.Coupled.Constructions
import TopComb.Coupled.Biskew
import TopComb.Coupled.TestMap
import TopComb.Coupled.Coindex
import TopComb.Combinatorics.Binary

/-!
# Axiom audit of coupled embeddings

Checks the results of `TopComb/Coupled/` formalized for arXiv:2107.09816, and the two
binary-shift lemmas of `Combinatorics/Binary.lean` used for its Theorem 1.9. Each guard records
the actual transitive axiom list: Lean's three standard logical axioms, or fewer.

Run with `lake env lean -DwarningAsError=true Audit/Coupled.lean` from `lib/`.
-/

#check TopComb.Coupled.rectangularDifference
#check TopComb.Coupled.IsCoupledEmbedding
#check TopComb.Coupled.IsCoupledAlmostEmbedding
#check TopComb.Coupled.CoupledEmbeddable
#check TopComb.Coupled.CoupledAlmostEmbeddable
#check TopComb.Coupled.IsAxisAlignedParallelogram
#check TopComb.Coupled.IsDecompositionCoupledEmbedding
#check TopComb.Coupled.IsDecompositionCoupledAlmostEmbedding
#check TopComb.Coupled.bilinearComposition
#check TopComb.Coupled.IsBiskew
#check TopComb.Coupled.IsCoupledZ2Embedding
#check TopComb.Coupled.CoupledZ2Embeddable
#check TopComb.Coupled.antipodalDifference
#check TopComb.Coupled.configurationDifference
#check TopComb.Coupled.IsCoupledAlmostEmbeddingSphere
#check TopComb.Coupled.CoupledAlmostEmbeddableSphere

/-! ## Rectangular differences, coupled conditions and target dimensions -/

#check TopComb.Coupled.rectangularDifference_eq_zero_iff

/--
info: 'TopComb.Coupled.rectangularDifference_eq_zero_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_eq_zero_iff

#check TopComb.Coupled.rectangularDifference_swap_left

/--
info: 'TopComb.Coupled.rectangularDifference_swap_left' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_swap_left

#check TopComb.Coupled.rectangularDifference_swap_right

/--
info: 'TopComb.Coupled.rectangularDifference_swap_right' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_swap_right

#check TopComb.Coupled.IsCoupledEmbedding.comp

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.comp' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.comp

#check TopComb.Coupled.ne_of_disjoint_supports

/--
info: 'TopComb.Coupled.ne_of_disjoint_supports' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.ne_of_disjoint_supports

#check TopComb.Coupled.IsCoupledEmbedding.isCoupledAlmostEmbedding

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.isCoupledAlmostEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.isCoupledAlmostEmbedding

#check TopComb.Coupled.rectangularDifference_map

/--
info: 'TopComb.Coupled.rectangularDifference_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_map

#check TopComb.Coupled.IsCoupledEmbedding.map

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.map

#check TopComb.Coupled.IsCoupledAlmostEmbedding.map

/--
info: 'TopComb.Coupled.IsCoupledAlmostEmbedding.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledAlmostEmbedding.map

#check TopComb.Coupled.IsCoupledEmbedding.injective_sub_left

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.injective_sub_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.injective_sub_left

#check TopComb.Coupled.IsCoupledEmbedding.injective_sub_right

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.injective_sub_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.injective_sub_right

#check TopComb.Coupled.CoupledEmbeddable.coupledAlmostEmbeddable

/--
info: 'TopComb.Coupled.CoupledEmbeddable.coupledAlmostEmbeddable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledEmbeddable.coupledAlmostEmbeddable

#check TopComb.Coupled.CoupledEmbeddable.mono

/--
info: 'TopComb.Coupled.CoupledEmbeddable.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledEmbeddable.mono

#check TopComb.Coupled.CoupledAlmostEmbeddable.mono

/--
info: 'TopComb.Coupled.CoupledAlmostEmbeddable.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledAlmostEmbeddable.mono

/-! ## The printed decomposition of Definition 1.1 -/

#check TopComb.Coupled.IsAxisAlignedParallelogram.rectangularDifference_eq_zero

/--
info: 'TopComb.Coupled.IsAxisAlignedParallelogram.rectangularDifference_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsAxisAlignedParallelogram.rectangularDifference_eq_zero

#check TopComb.Coupled.IsCoupledEmbedding.isDecompositionCoupledEmbedding

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.isDecompositionCoupledEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.isDecompositionCoupledEmbedding

#check TopComb.Coupled.IsCoupledAlmostEmbedding.isDecompositionCoupledAlmostEmbedding

/--
info: 'TopComb.Coupled.IsCoupledAlmostEmbedding.isDecompositionCoupledAlmostEmbedding'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledAlmostEmbedding.isDecompositionCoupledAlmostEmbedding

#check TopComb.Coupled.CoupledEmbeddable.exists_decomposition

/--
info: 'TopComb.Coupled.CoupledEmbeddable.exists_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledEmbeddable.exists_decomposition

#check TopComb.Coupled.CoupledAlmostEmbeddable.exists_decomposition

/--
info: 'TopComb.Coupled.CoupledAlmostEmbeddable.exists_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledAlmostEmbeddable.exists_decomposition

#check TopComb.Coupled.CoupledAlmostEmbeddableSphere.exists_decomposition

/--
info: 'TopComb.Coupled.CoupledAlmostEmbeddableSphere.exists_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledAlmostEmbeddableSphere.exists_decomposition

/-! ## Bilinear and polynomial constructions -/

#check TopComb.Coupled.rectangularDifference_bilinear

/--
info: 'TopComb.Coupled.rectangularDifference_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_bilinear

#check TopComb.Coupled.isCoupledEmbedding_bilinear_iff

/--
info: 'TopComb.Coupled.isCoupledEmbedding_bilinear_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.isCoupledEmbedding_bilinear_iff

#check TopComb.Coupled.coupledEmbeddable_of_nonsingular

/--
info: 'TopComb.Coupled.coupledEmbeddable_of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledEmbeddable_of_nonsingular

#check TopComb.Coupled.coupledEmbeddable_polynomial

/--
info: 'TopComb.Coupled.coupledEmbeddable_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledEmbeddable_polynomial

#check TopComb.Coupled.coupledEmbeddable_complexPolynomial

/--
info: 'TopComb.Coupled.coupledEmbeddable_complexPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledEmbeddable_complexPolynomial

#check TopComb.Coupled.rectangularDifference_bilinearComposition

/--
info: 'TopComb.Coupled.rectangularDifference_bilinearComposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.rectangularDifference_bilinearComposition

#check TopComb.Coupled.coupledAlmostEmbeddable_of_nonsingular

/--
info: 'TopComb.Coupled.coupledAlmostEmbeddable_of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledAlmostEmbeddable_of_nonsingular

#check TopComb.Coupled.coupledEmbeddable_of_face_card_le

/--
info: 'TopComb.Coupled.coupledEmbeddable_of_face_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledEmbeddable_of_face_card_le

#check TopComb.Coupled.coupledAlmostEmbeddable_of_face_card_le

/--
info: 'TopComb.Coupled.coupledAlmostEmbeddable_of_face_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledAlmostEmbeddable_of_face_card_le

#check TopComb.Coupled.coupledEmbeddable_with_sphere

/--
info: 'TopComb.Coupled.coupledEmbeddable_with_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledEmbeddable_with_sphere

/-! ## Biskew maps and configuration spaces -/

#check TopComb.Coupled.antipodalDifference_biskew

/--
info: 'TopComb.Coupled.antipodalDifference_biskew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.antipodalDifference_biskew

#check TopComb.Coupled.antipodalDifference_eq_four_smul

/--
info: 'TopComb.Coupled.antipodalDifference_eq_four_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.antipodalDifference_eq_four_smul

#check TopComb.Coupled.isCoupledZ2Embedding_of_biskew_nonzero

/--
info: 'TopComb.Coupled.isCoupledZ2Embedding_of_biskew_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.isCoupledZ2Embedding_of_biskew_nonzero

#check TopComb.Coupled.coupledZ2Embeddable_iff

/--
info: 'TopComb.Coupled.coupledZ2Embeddable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledZ2Embeddable_iff

#check TopComb.Coupled.not_coupledZ2Embeddable_of_disjointBits

/--
info: 'TopComb.Coupled.not_coupledZ2Embeddable_of_disjointBits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.not_coupledZ2Embeddable_of_disjointBits

#check TopComb.Coupled.coupledZ2Embeddable_of_nonsingular

/--
info: 'TopComb.Coupled.coupledZ2Embeddable_of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledZ2Embeddable_of_nonsingular

#check TopComb.Coupled.coupledZ2Embeddable_complex

/--
info: 'TopComb.Coupled.coupledZ2Embeddable_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledZ2Embeddable_complex

#check TopComb.Coupled.configurationDifference_swap_left

/--
info: 'TopComb.Coupled.configurationDifference_swap_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.configurationDifference_swap_left

#check TopComb.Coupled.configurationDifference_swap_right

/--
info: 'TopComb.Coupled.configurationDifference_swap_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.configurationDifference_swap_right

#check TopComb.Coupled.configurationDifference_ne_zero

/--
info: 'TopComb.Coupled.configurationDifference_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.configurationDifference_ne_zero

#check TopComb.Coupled.exists_configuration_difference

/--
info: 'TopComb.Coupled.exists_configuration_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.exists_configuration_difference

#check TopComb.Coupled.biskew_of_configuration_coindices

/--
info: 'TopComb.Coupled.biskew_of_configuration_coindices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.biskew_of_configuration_coindices

/-! ## Constraint and rectangular test maps -/

#check TopComb.Coupled.exists_product_extension

/--
info: 'TopComb.Coupled.exists_product_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.exists_product_extension

#check TopComb.Coupled.exists_rectangular_testMap

/--
info: 'TopComb.Coupled.exists_rectangular_testMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.exists_rectangular_testMap

#check TopComb.Coupled.exists_discrete_parallelogram_of_coloring

/--
info: 'TopComb.Coupled.exists_discrete_parallelogram_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.exists_discrete_parallelogram_of_coloring

#check TopComb.Coupled.not_coupledAlmostEmbeddable_of_coloring

/--
info: 'TopComb.Coupled.not_coupledAlmostEmbeddable_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.not_coupledAlmostEmbeddable_of_coloring

/-! ## Embedding-space coindex and sphere factors -/

#check TopComb.Coupled.sphere_ne_neg

/--
info: 'TopComb.Coupled.sphere_ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.sphere_ne_neg

#check TopComb.Coupled.IsCoupledEmbedding.almostSphere

/--
info: 'TopComb.Coupled.IsCoupledEmbedding.almostSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.IsCoupledEmbedding.almostSphere

#check TopComb.Coupled.CoupledEmbeddable.almostSphere

/--
info: 'TopComb.Coupled.CoupledEmbeddable.almostSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledEmbeddable.almostSphere

#check TopComb.Coupled.CoupledAlmostEmbeddableSphere.mono

/--
info: 'TopComb.Coupled.CoupledAlmostEmbeddableSphere.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.CoupledAlmostEmbeddableSphere.mono

#check TopComb.Coupled.coindexGE_emb_of_coupled

/--
info: 'TopComb.Coupled.coindexGE_emb_of_coupled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coindexGE_emb_of_coupled

#check TopComb.Coupled.coindexGE_aemb_of_coupled

/--
info: 'TopComb.Coupled.coindexGE_aemb_of_coupled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coindexGE_aemb_of_coupled

#check TopComb.Coupled.coupledAlmostEmbeddableSphere_of_nonsingular

/--
info: 'TopComb.Coupled.coupledAlmostEmbeddableSphere_of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.coupledAlmostEmbeddableSphere_of_nonsingular

#check TopComb.Coupled.not_coupledAlmostEmbeddableSphere_of_coloring

/--
info: 'TopComb.Coupled.not_coupledAlmostEmbeddableSphere_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.not_coupledAlmostEmbeddableSphere_of_coloring

#check TopComb.Coupled.not_coupledAlmostEmbeddableSphere

/--
info: 'TopComb.Coupled.not_coupledAlmostEmbeddableSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coupled.not_coupledAlmostEmbeddableSphere

/-! ## Binary shifts -/

#check TopComb.DisjointBits.mul_two_pow

/--
info: 'TopComb.DisjointBits.mul_two_pow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointBits.mul_two_pow

#check TopComb.DisjointBits.two_mul

/--
info: 'TopComb.DisjointBits.two_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointBits.two_mul
