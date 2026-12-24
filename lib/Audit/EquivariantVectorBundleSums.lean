module

import TopComb.TransformationGroups.VectorBundleSum.FixedPoints
import TopComb.TransformationGroups.VectorBundleSum.Grassmannian
import TopComb.TransformationGroups.VectorBundleSum.RealIsotypicBundle

/-! Axiom audit of the modules `TopComb.TransformationGroups.VectorBundleSum.*`: Whitney sums,
inner products, inverse bundles, the isotypic decomposition over the real numbers and fixed point
sets of equivariant vector bundles (T. tom Dieck, *Transformation Groups*, I.9, (9.6), (9.7) and
(9.10)). -/

/-! ### Whitney sums and idempotents -/

#check @TopComb.TopVectorBundle.whitneySum
/--
info: 'TopComb.TopVectorBundle.whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.whitneySum

#check @TopComb.TopVectorBundle.continuous_whitneySum_iff
/--
info: 'TopComb.TopVectorBundle.continuous_whitneySum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.continuous_whitneySum_iff

#check @TopComb.TopVectorBundle.Hom.range
/--
info: 'TopComb.TopVectorBundle.Hom.range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Hom.range

#check @TopComb.TopVectorBundle.Hom.isEmbedding_rangeIncl
/--
info: 'TopComb.TopVectorBundle.Hom.isEmbedding_rangeIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Hom.isEmbedding_rangeIncl

#check @TopComb.EquivariantVectorBundle.whitneySum
/--
info: 'TopComb.EquivariantVectorBundle.whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySum

#check @TopComb.EquivariantVectorBundle.sum_ext
/--
info: 'TopComb.EquivariantVectorBundle.sum_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.sum_ext

#check @TopComb.EquivariantVectorBundle.continuous_sum_iff
/--
info: 'TopComb.EquivariantVectorBundle.continuous_sum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_sum_iff

#check @TopComb.EquivariantVectorBundle.whitneySumDesc
/--
info: 'TopComb.EquivariantVectorBundle.whitneySumDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySumDesc

#check @TopComb.EquivariantVectorBundle.whitneySumIso
/--
info: 'TopComb.EquivariantVectorBundle.whitneySumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySumIso

#check @TopComb.EquivariantVectorBundle.whitneySumCongr
/--
info: 'TopComb.EquivariantVectorBundle.whitneySumCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySumCongr

#check @TopComb.EquivariantVectorBundle.whitneySumComm
/--
info: 'TopComb.EquivariantVectorBundle.whitneySumComm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySumComm

#check @TopComb.EquivariantVectorBundle.rangeBundle
/--
info: 'TopComb.EquivariantVectorBundle.rangeBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.rangeBundle

#check @TopComb.EquivariantVectorBundle.isEmbedding_rangeBundleIncl
/--
info: 'TopComb.EquivariantVectorBundle.isEmbedding_rangeBundleIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEmbedding_rangeBundleIncl

#check @TopComb.EquivariantVectorBundle.rangeBundleSumIso
/--
info: 'TopComb.EquivariantVectorBundle.rangeBundleSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.rangeBundleSumIso

/-! ### Inner products, orthogonal complements, sections -/

#check @TopComb.TopVectorBundle.InnerProduct
/--
info: 'TopComb.TopVectorBundle.InnerProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.InnerProduct

#check @TopComb.TopVectorBundle.InnerProduct.exists_orthogonalProjection
/--
info: 'TopComb.TopVectorBundle.InnerProduct.exists_orthogonalProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.InnerProduct.exists_orthogonalProjection

#check @TopComb.EquivariantVectorBundle.InvariantInnerProduct
/--
info: 'TopComb.EquivariantVectorBundle.InvariantInnerProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.InvariantInnerProduct

#check @TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalProjection
/--
info: 'TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalProjection'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalProjection

#check @TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalComplement
/--
info: 'TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalComplement'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.InvariantInnerProduct.orthogonalComplement

#check @TopComb.EquivariantVectorBundle.InvariantInnerProduct.complementIso
/--
info: 'TopComb.EquivariantVectorBundle.InvariantInnerProduct.complementIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.InvariantInnerProduct.complementIso

#check @TopComb.EquivariantVectorBundle.InvariantInnerProduct.exists_section
/--
info: 'TopComb.EquivariantVectorBundle.InvariantInnerProduct.exists_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.InvariantInnerProduct.exists_section

#check @TopComb.EquivariantVectorBundle.invariantInnerProductOfMaps
/--
info: 'TopComb.EquivariantVectorBundle.invariantInnerProductOfMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantInnerProductOfMaps

#check @TopComb.EquivariantVectorBundle.IsNumerable.exists_invariantInnerProduct
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerable.exists_invariantInnerProduct'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerable.exists_invariantInnerProduct

#check @TopComb.EquivariantVectorBundle.IsNumerable.exists_section
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerable.exists_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerable.exists_section

/-! ### Maps to representations -/

#check @TopComb.exists_unitary_model
/--
info: 'TopComb.exists_unitary_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_model

#check @TopComb.exists_equivariant_embedding_unitary
/--
info: 'TopComb.exists_equivariant_embedding_unitary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_embedding_unitary

#check @TopComb.EquivariantVectorBundle.RepresentationMap
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap

#check @TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.compMap
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.compMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.compMap

#check @TopComb.EquivariantVectorBundle.RepresentationMap.pi
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap.pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap.pi

#check @TopComb.EquivariantVectorBundle.RepresentationMap.cutoff
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap.cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap.cutoff

#check @TopComb.EquivariantVectorBundle.exists_representationMap_cosets
/--
info: 'TopComb.EquivariantVectorBundle.exists_representationMap_cosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_representationMap_cosets

#check @TopComb.EquivariantVectorBundle.IsTrivialOver.exists_representationMap
/--
info: 'TopComb.EquivariantVectorBundle.IsTrivialOver.exists_representationMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsTrivialOver.exists_representationMap

#check @TopComb.EquivariantVectorBundle.exists_representationMaps_of_partition
/--
info: 'TopComb.EquivariantVectorBundle.exists_representationMaps_of_partition'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_representationMaps_of_partition

/-! ### Numerable bundles of finite type and inverse bundles -/

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isNumerable
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isNumerable

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType.isFiniteType

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType.induced
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType.induced

#check @TopComb.EquivariantVectorBundle.isNumerableFiniteType_iff_isFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.isNumerableFiniteType_iff_isFiniteType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isNumerableFiniteType_iff_isFiniteType

#check @TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerable
/--
info: 'TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerable

#check @TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerableFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerableFiniteType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsLocallyTrivial.isNumerableFiniteType

#check @TopComb.EquivariantVectorBundle.IsInverse
/--
info: 'TopComb.EquivariantVectorBundle.IsInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsInverse

#check @TopComb.EquivariantVectorBundle.IsInverse.symm
/--
info: 'TopComb.EquivariantVectorBundle.IsInverse.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsInverse.symm

#check @TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.isInverse
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.isInverse'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.isInverse

#check @TopComb.EquivariantVectorBundle.exists_isInverse_iff_exists_representationMap
/--
info: 'TopComb.EquivariantVectorBundle.exists_isInverse_iff_exists_representationMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_isInverse_iff_exists_representationMap

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_representationMap
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_representationMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_representationMap

#check @TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_isInverse
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_isInverse'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerableFiniteType.exists_isInverse

/-! ### Canonical bundles over Grassmannians -/

#check @TopComb.RepresentationGrassmannian
/--
info: 'TopComb.RepresentationGrassmannian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationGrassmannian

#check @TopComb.RepresentationGrassmannian.equivSubspaces
/--
info: 'TopComb.RepresentationGrassmannian.equivSubspaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationGrassmannian.equivSubspaces

#check @TopComb.EquivariantVectorBundle.canonicalBundle
/--
info: 'TopComb.EquivariantVectorBundle.canonicalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.canonicalBundle

#check @TopComb.EquivariantVectorBundle.isEmbedding_canonicalBundle
/--
info: 'TopComb.EquivariantVectorBundle.isEmbedding_canonicalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEmbedding_canonicalBundle

#check @TopComb.EquivariantVectorBundle.range_canonicalBundle
/--
info: 'TopComb.EquivariantVectorBundle.range_canonicalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.range_canonicalBundle

#check @TopComb.EquivariantVectorBundle.canonicalPlanes
/--
info: 'TopComb.EquivariantVectorBundle.canonicalPlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.canonicalPlanes

#check @TopComb.EquivariantVectorBundle.finrank_canonicalPlanes
/--
info: 'TopComb.EquivariantVectorBundle.finrank_canonicalPlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.finrank_canonicalPlanes

#check @TopComb.EquivariantVectorBundle.isEmbedding_canonicalPlanes
/--
info: 'TopComb.EquivariantVectorBundle.isEmbedding_canonicalPlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEmbedding_canonicalPlanes

#check @TopComb.EquivariantVectorBundle.range_canonicalPlanes
/--
info: 'TopComb.EquivariantVectorBundle.range_canonicalPlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.range_canonicalPlanes

#check @TopComb.EquivariantVectorBundle.planesHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.planesHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.planesHomeomorph

#check @TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.classifyingMap
/--
info: 'TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.classifyingMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.RepresentationMap.IsFibrewiseInjective.classifyingMap

#check @TopComb.EquivariantVectorBundle.isNumerableFiniteType_of_compactSpace
/--
info: 'TopComb.EquivariantVectorBundle.isNumerableFiniteType_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isNumerableFiniteType_of_compactSpace

#check @TopComb.EquivariantVectorBundle.isNumerable_of_paracompactSpace
/--
info: 'TopComb.EquivariantVectorBundle.isNumerable_of_paracompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isNumerable_of_paracompactSpace

#check @TopComb.EquivariantVectorBundle.exists_isInverse_iff_isNumerableFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.exists_isInverse_iff_isNumerableFiniteType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_isInverse_iff_isNumerableFiniteType

#check @TopComb.EquivariantVectorBundle.exists_isInverse_of_compactSpace
/--
info: 'TopComb.EquivariantVectorBundle.exists_isInverse_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_isInverse_of_compactSpace

/-! ### The isotypic decomposition over the real numbers -/

#check @DivisionRing.nonempty_algEquiv_real_or_complex_or_quaternion
/--
info: 'DivisionRing.nonempty_algEquiv_real_or_complex_or_quaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DivisionRing.nonempty_algEquiv_real_or_complex_or_quaternion

#check @Representation.BalancedTensor
/--
info: 'Representation.BalancedTensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.BalancedTensor

#check @Representation.existsUnique_balanced_lift
/--
info: 'Representation.existsUnique_balanced_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.existsUnique_balanced_lift

#check @Representation.injective_balancedEval
/--
info: 'Representation.injective_balancedEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.injective_balancedEval

#check @Representation.balancedSum
/--
info: 'Representation.balancedSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.balancedSum

#check @Representation.iSupIndep_range_balancedEval
/--
info: 'Representation.iSupIndep_range_balancedEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.iSupIndep_range_balancedEval

#check @Representation.nonempty_algEquiv_intertwiningMap_real
/--
info: 'Representation.nonempty_algEquiv_intertwiningMap_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.nonempty_algEquiv_intertwiningMap_real

#check @Representation.exists_equiv_irrepModel_rclike
/--
info: 'Representation.exists_equiv_irrepModel_rclike' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.exists_equiv_irrepModel_rclike

#check @Representation.bijective_balancedSum
/--
info: 'Representation.bijective_balancedSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.bijective_balancedSum

#check @Representation.finite_nontrivial_intertwiningMap_rclike
/--
info: 'Representation.finite_nontrivial_intertwiningMap_rclike' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.finite_nontrivial_intertwiningMap_rclike

#check @TopComb.EquivariantVectorBundle.continuous_homBundleComp
/--
info: 'TopComb.EquivariantVectorBundle.continuous_homBundleComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_homBundleComp

#check @TopComb.EquivariantVectorBundle.balancedPart
/--
info: 'TopComb.EquivariantVectorBundle.balancedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedPart

#check @TopComb.EquivariantVectorBundle.isOpenQuotientMap_balancedProj
/--
info: 'TopComb.EquivariantVectorBundle.isOpenQuotientMap_balancedProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isOpenQuotientMap_balancedProj

#check @TopComb.EquivariantVectorBundle.isLocallyFinite_balancedPart
/--
info: 'TopComb.EquivariantVectorBundle.isLocallyFinite_balancedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isLocallyFinite_balancedPart

#check @TopComb.EquivariantVectorBundle.balancedBundle
/--
info: 'TopComb.EquivariantVectorBundle.balancedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedBundle

#check @TopComb.EquivariantVectorBundle.balancedTotal
/--
info: 'TopComb.EquivariantVectorBundle.balancedTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedTotal

#check @TopComb.EquivariantVectorBundle.balancedTotal_smul
/--
info: 'TopComb.EquivariantVectorBundle.balancedTotal_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedTotal_smul

#check @TopComb.EquivariantVectorBundle.linearEquivAt_balancedTotal
/--
info: 'TopComb.EquivariantVectorBundle.linearEquivAt_balancedTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.linearEquivAt_balancedTotal

#check @TopComb.EquivariantVectorBundle.balancedHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.balancedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedHomeomorph

#check @TopComb.EquivariantVectorBundle.balancedIso
/--
info: 'TopComb.EquivariantVectorBundle.balancedIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.balancedIso

/-! ### Fixed point sets -/

#check @Representation.isCompl_invariants_coinvariantsKer
/--
info: 'Representation.isCompl_invariants_coinvariantsKer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.isCompl_invariants_coinvariantsKer

#check @Representation.map_invariantProjection
/--
info: 'Representation.map_invariantProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.map_invariantProjection

#check @TopComb.EquivariantVectorBundle.invariantHom
/--
info: 'TopComb.EquivariantVectorBundle.invariantHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantHom

#check @TopComb.EquivariantVectorBundle.invariantBundle
/--
info: 'TopComb.EquivariantVectorBundle.invariantBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantBundle

#check @TopComb.EquivariantVectorBundle.range_invariantBundleIncl
/--
info: 'TopComb.EquivariantVectorBundle.range_invariantBundleIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.range_invariantBundleIncl

#check @TopComb.EquivariantVectorBundle.invariantSumIso
/--
info: 'TopComb.EquivariantVectorBundle.invariantSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantSumIso

#check @TopComb.EquivariantVectorBundle.quotientBundle
/--
info: 'TopComb.EquivariantVectorBundle.quotientBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.quotientBundle

#check @TopComb.EquivariantVectorBundle.fixedBundle
/--
info: 'TopComb.EquivariantVectorBundle.fixedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedBundle

#check @TopComb.EquivariantVectorBundle.isEmbedding_fixedBundleTo
/--
info: 'TopComb.EquivariantVectorBundle.isEmbedding_fixedBundleTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEmbedding_fixedBundleTo

#check @TopComb.EquivariantVectorBundle.range_fixedBundleTo
/--
info: 'TopComb.EquivariantVectorBundle.range_fixedBundleTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.range_fixedBundleTo

#check @TopComb.EquivariantVectorBundle.linearAt_fixedBundleTo
/--
info: 'TopComb.EquivariantVectorBundle.linearAt_fixedBundleTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.linearAt_fixedBundleTo

#check @TopComb.EquivariantVectorBundle.fixedBundleTo_smul
/--
info: 'TopComb.EquivariantVectorBundle.fixedBundleTo_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedBundleTo_smul

#check @TopComb.EquivariantVectorBundle.fixedSummandIso
/--
info: 'TopComb.EquivariantVectorBundle.fixedSummandIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedSummandIso

#check @TopComb.EquivariantVectorBundle.whitneySumInl_comp_fixedSummandIso
/--
info: 'TopComb.EquivariantVectorBundle.whitneySumInl_comp_fixedSummandIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.whitneySumInl_comp_fixedSummandIso
