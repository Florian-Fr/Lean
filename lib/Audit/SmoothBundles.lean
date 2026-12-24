module

import TopComb.TransformationGroups.SmoothBundles.AssociatedBundleMaps
import TopComb.TransformationGroups.SmoothBundles.AssociatedOrbitBundle
import TopComb.TransformationGroups.SmoothBundles.AssociatedVectorBundle
import TopComb.TransformationGroups.SmoothBundles.ClassifyingFixedPoints
import TopComb.TransformationGroups.SmoothBundles.EmbeddingNormalBundle
import TopComb.TransformationGroups.SmoothBundles.ExternalSum
import TopComb.TransformationGroups.SmoothBundles.FixedPointBundle
import TopComb.TransformationGroups.SmoothBundles.FixedPointSplitting
import TopComb.TransformationGroups.SmoothBundles.HomogeneousBundle
import TopComb.TransformationGroups.SmoothBundles.InvariantSplitting
import TopComb.TransformationGroups.SmoothBundles.InverseSquareRoot
import TopComb.TransformationGroups.SmoothBundles.InverseTangentBundle
import TopComb.TransformationGroups.SmoothBundles.NormalizerQuotient
import TopComb.TransformationGroups.SmoothBundles.OrbitNormalBundle
import TopComb.TransformationGroups.SmoothBundles.OrthonormalFrames
import TopComb.TransformationGroups.SmoothBundles.PrincipalFrameBundle
import TopComb.TransformationGroups.SmoothBundles.RepresentationClasses
import TopComb.TransformationGroups.SmoothBundles.StratumPrincipalBundle
import TopComb.TransformationGroups.SmoothBundles.TangentBundle
import TopComb.TransformationGroups.SmoothBundles.UnitaryRepresentations
import TopComb.TransformationGroups.SmoothBundles.VectorBundleClassification
import TopComb.TransformationGroups.SmoothBundles.WhitneySum

/-! Smooth equivariant vector bundles, and the classification of complex equivariant vector bundles:
`TopComb/TransformationGroups/SmoothBundles/`. -/

#check @TopComb.IsSmoothEquivariantVectorBundle
/--
info: 'TopComb.IsSmoothEquivariantVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothEquivariantVectorBundle

#check @TopComb.fibreExtensionDiffeomorph
/--
info: 'TopComb.fibreExtensionDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreExtensionDiffeomorph

#check @TopComb.fibreExtensionDiffeomorph_apply
/--
info: 'TopComb.fibreExtensionDiffeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreExtensionDiffeomorph_apply

#check @TopComb.isSmoothEquivariantVectorBundle_tangent
/--
info: 'TopComb.isSmoothEquivariantVectorBundle_tangent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEquivariantVectorBundle_tangent

#check @TopComb.tangentCosetDiffeomorph
/--
info: 'TopComb.tangentCosetDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentCosetDiffeomorph

#check @TopComb.eq_zero_of_fixed_cosetIsotropy_normalizer
/--
info: 'TopComb.eq_zero_of_fixed_cosetIsotropy_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_fixed_cosetIsotropy_normalizer

#check @TopComb.isSmoothEquivariantVectorBundle_normal
/--
info: 'TopComb.isSmoothEquivariantVectorBundle_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEquivariantVectorBundle_normal

#check @TopComb.exists_diffeomorph_orbitNormal_of_equiv
/--
info: 'TopComb.exists_diffeomorph_orbitNormal_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_orbitNormal_of_equiv

#check @TopComb.exists_diffeomorph_orbitNormal
/--
info: 'TopComb.exists_diffeomorph_orbitNormal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_orbitNormal

#check @TopComb.isSmoothEquivariantVectorBundle_whitneySum
/--
info: 'TopComb.isSmoothEquivariantVectorBundle_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEquivariantVectorBundle_whitneySum

#check @TopComb.tangentNormalDiffeomorph
/--
info: 'TopComb.tangentNormalDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentNormalDiffeomorph

#check @TopComb.exists_tangent_whitneySum_normal
/--
info: 'TopComb.exists_tangent_whitneySum_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tangent_whitneySum_normal

#check @TopComb.lieGroup_normalizerQuotient
/--
info: 'TopComb.lieGroup_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieGroup_normalizerQuotient

#check @TopComb.contMDiffSMul_normalizerQuotient_coset
/--
info: 'TopComb.contMDiffSMul_normalizerQuotient_coset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_normalizerQuotient_coset

#check @TopComb.isSmoothEmbedding_normalizerQuotientToCoset
/--
info: 'TopComb.isSmoothEmbedding_normalizerQuotientToCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEmbedding_normalizerQuotientToCoset

#check @TopComb.IsCosetAtlas.contMDiffSMul_fixedPoint
/--
info: 'TopComb.IsCosetAtlas.contMDiffSMul_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCosetAtlas.contMDiffSMul_fixedPoint

#check @TopComb.IsCosetAtlas.exists_trivialization_fixedPoint
/--
info: 'TopComb.IsCosetAtlas.exists_trivialization_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCosetAtlas.exists_trivialization_fixedPoint

#check @TopComb.IsCosetAtlas.isManifold_balanced
/--
info: 'TopComb.IsCosetAtlas.isManifold_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCosetAtlas.isManifold_balanced

#check @TopComb.IsCosetAtlas.balancedDiffeomorph
/--
info: 'TopComb.IsCosetAtlas.balancedDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCosetAtlas.balancedDiffeomorph

#check @TopComb.IsCosetAtlas.balancedDiffeomorph_mk
/--
info: 'TopComb.IsCosetAtlas.balancedDiffeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCosetAtlas.balancedDiffeomorph_mk

#check @TopComb.isCosetAtlas_normalStratum
/--
info: 'TopComb.isCosetAtlas_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCosetAtlas_normalStratum

#check @TopComb.exists_diffeomorph_balanced_normalStratum
/--
info: 'TopComb.exists_diffeomorph_balanced_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_balanced_normalStratum

#check @TopComb.continuous_inverseSqrt
/--
info: 'TopComb.continuous_inverseSqrt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_inverseSqrt

#check @TopComb.IsTwistedBundle.vectorBundle
/--
info: 'TopComb.IsTwistedBundle.vectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.vectorBundle

#check @TopComb.IsTwistedBundle.isOpenQuotientMap_vectorPoint
/--
info: 'TopComb.IsTwistedBundle.isOpenQuotientMap_vectorPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isOpenQuotientMap_vectorPoint

#check @TopComb.OrthonormalFrame.isTwistedBundle
/--
info: 'TopComb.OrthonormalFrame.isTwistedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthonormalFrame.isTwistedBundle

#check @TopComb.OrthonormalFrame.isNumerable
/--
info: 'TopComb.OrthonormalFrame.isNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthonormalFrame.isNumerable

#check @TopComb.IsTwistedBundle.exists_vectorBundleMap
/--
info: 'TopComb.IsTwistedBundle.exists_vectorBundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_vectorBundleMap

#check @TopComb.IsTwistedBundle.IsNumerable.vectorBundle
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.vectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.vectorBundle

#check @TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap

#check @TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap

#check @TopComb.nonempty_unitaryHomRep_equiv_iff
/--
info: 'TopComb.nonempty_unitaryHomRep_equiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_unitaryHomRep_equiv_iff

#check @TopComb.exists_unitaryHomRep_equiv
/--
info: 'TopComb.exists_unitaryHomRep_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitaryHomRep_equiv

#check @TopComb.IsTwistedBundle.IsUniversal.joined_iff_fiberRep
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.joined_iff_fiberRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.joined_iff_fiberRep

#check @TopComb.IsTwistedBundle.IsUniversal.exists_fiberRep_equiv
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_fiberRep_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_fiberRep_equiv

#check @TopComb.IsTwistedBundle.IsUniversal.exists_componentsEquiv_representations
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_componentsEquiv_representations'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_componentsEquiv_representations

#check @TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_normalFixedSubspace
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_normalFixedSubspace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_normalFixedSubspace

#check @TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap_normalFixedSubspace
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap_normalFixedSubspace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap_normalFixedSubspace

#check @TopComb.IsBundleMap.exists_splitPart
/--
info: 'TopComb.IsBundleMap.exists_splitPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBundleMap.exists_splitPart

#check @TopComb.EquivariantVectorBundle.IsNumerable.splitPart
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerable.splitPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerable.splitPart

#check @TopComb.IsTwistedBundle.IsNumerable.exists_externalSum
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.exists_externalSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.exists_externalSum

#check @TopComb.IsTwistedBundle.IsUniversal.isClopen_classSubspace
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.isClopen_classSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.isClopen_classSubspace

#check @TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_classSubspace
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_classSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_isBundleMap_classSubspace

#check @TopComb.IsTwistedBundle.IsUniversal.homotopic_classSubspace
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.homotopic_classSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.homotopic_classSubspace

#check @TopComb.IsTwistedBundle.IsUniversal.nonempty_classSubspace_equiv_prod
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_classSubspace_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_classSubspace_equiv_prod
