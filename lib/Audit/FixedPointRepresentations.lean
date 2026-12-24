module

import TopComb.TransformationGroups.FixedPointRepresentationsFamilies
import TopComb.TransformationGroups.FixedPointRepresentationsExtension
import TopComb.TransformationGroups.FixedPointRepresentationsForget
import TopComb.TransformationGroups.FixedPointRepresentationsStable
import TopComb.TransformationGroups.FixedPointRepresentationsTransfer
import TopComb.TransformationGroups.FixedPointRepresentationsDivisibility
import TopComb.TransformationGroups.FixedPointRepresentationsUnderlying
import TopComb.TransformationGroups.FixedPointRepresentationsSkeleton
import TopComb.TransformationGroups.FixedPointRepresentationsCircle
import TopComb.TransformationGroups.FixedPointRepresentationsProducts
import TopComb.TransformationGroups.FixedPointRepresentationsSemifree
import TopComb.TransformationGroups.SmoothBundles.EquivariantBundleIff
import TopComb.KTheory.FixedPointRepresentations.InvolutionSeparation
import TopComb.KTheory.FixedPointRepresentations.InvolutionStiefel
import TopComb.KTheory.FixedPointRepresentations.SphereTwists
import TopComb.KTheory.FixedPointRepresentations.CliffordMatrices
import TopComb.KTheory.FixedPointRepresentations.CliffordTwists
import TopComb.KTheory.FixedPointRepresentations.CyclicActions

/-! # Axiom audit of the library: representations at two fixed points

The bundles underlying equivariant vector bundles over the suspension of a sphere or of a skeleton
of the universal space, the divisibility of the difference of the representations at two fixed
points (G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.11.2, Theorem
VI.11.3 and the second halves of Corollaries VI.11.4, VI.11.5 and of Theorem VI.11.8), actions on
products of spheres (Exercises VI.8, VI.9 and VI.13), involutions with an isolated fixed point on
Stiefel manifolds (Exercise VI.10), and the comparison of two definitions of smooth equivariant
vector bundles.
Each `#print axioms` is guarded to list only Lean's three standard axioms.
Run with `lake env lean -DwarningAsError=true Audit/FixedPointRepresentations.lean`. -/

#check TopComb.IsContinuousFamily.continuous
/-- info: 'TopComb.IsContinuousFamily.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.continuous

#check TopComb.IsContinuousFamily.trans
/-- info: 'TopComb.IsContinuousFamily.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.trans

#check TopComb.IsContinuousFamily.comp
/-- info: 'TopComb.IsContinuousFamily.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.comp

#check TopComb.IsContinuousFamily.symm
/-- info: 'TopComb.IsContinuousFamily.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.symm

#check TopComb.EquivariantVectorBundle.fixedFiber_smul
/-- info: 'TopComb.EquivariantVectorBundle.fixedFiber_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedFiber_smul

#check TopComb.EquivariantVectorBundle.exists_transport
/-- info: 'TopComb.EquivariantVectorBundle.exists_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_transport

#check TopComb.norm_radialPoint
/-- info: 'TopComb.norm_radialPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialPoint

#check TopComb.continuous_radialPoint
/-- info: 'TopComb.continuous_radialPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialPoint

#check TopComb.radialPoint_one
/-- info: 'TopComb.radialPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPoint_one

#check TopComb.surjective_radialPoint
/-- info: 'TopComb.surjective_radialPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_radialPoint

#check TopComb.radialPoint_injective
/-- info: 'TopComb.radialPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialPoint_injective

#check TopComb.continuous_skeletonPoint
/-- info: 'TopComb.continuous_skeletonPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_skeletonPoint

#check TopComb.surjective_skeletonPoint
/-- info: 'TopComb.surjective_skeletonPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_skeletonPoint

#check TopComb.skeletonPoint_smul
/-- info: 'TopComb.skeletonPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletonPoint_smul

#check TopComb.smul_disk_injective
/-- info: 'TopComb.smul_disk_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_disk_injective

#check TopComb.eq_of_skeletonPoint_eq
/-- info: 'TopComb.eq_of_skeletonPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_skeletonPoint_eq

#check TopComb.nonempty_skeletonIso_of_family
/-- info: 'TopComb.nonempty_skeletonIso_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_skeletonIso_of_family

#check TopComb.TopVectorBundle.mk_symm_app_trivialization
/-- info: 'TopComb.TopVectorBundle.mk_symm_app_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.mk_symm_app_trivialization

#check TopComb.nonempty_trivial_iso_cyclicSkeleton
/-- info: 'TopComb.nonempty_trivial_iso_cyclicSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_trivial_iso_cyclicSkeleton

#check TopComb.TopVectorBundle.lieGroup_punit
/-- info: 'TopComb.TopVectorBundle.lieGroup_punit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.lieGroup_punit

#check TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic_of_compactSpace
/-- info: 'TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic_of_compactSpace

#check TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic
/-- info: 'TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.nonempty_pullback_iso_of_homotopic

#check TopComb.TopVectorBundle.cls_pullback_whitneySum_product
/-- info: 'TopComb.TopVectorBundle.cls_pullback_whitneySum_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_pullback_whitneySum_product

#check TopComb.TopVectorBundle.cls_product
/-- info: 'TopComb.TopVectorBundle.cls_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_product

#check TopComb.TopVectorBundle.exists_whitneySum_iso_product
/-- info: 'TopComb.TopVectorBundle.exists_whitneySum_iso_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_whitneySum_iso_product

#check TopComb.TopVectorBundle.exists_retraction
/-- info: 'TopComb.TopVectorBundle.exists_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_retraction

#check TopComb.TopVectorBundle.IsStablyDivisible.pullback
/-- info: 'TopComb.TopVectorBundle.IsStablyDivisible.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyDivisible.pullback

#check TopComb.TopVectorBundle.IsStablyTrivial.pullback
/-- info: 'TopComb.TopVectorBundle.IsStablyTrivial.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyTrivial.pullback

#check TopComb.TopVectorBundle.IsStablyDivisible.of_iso
/-- info: 'TopComb.TopVectorBundle.IsStablyDivisible.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyDivisible.of_iso

#check TopComb.TopVectorBundle.IsStablyDivisible.exists_of_eq
/-- info: 'TopComb.TopVectorBundle.IsStablyDivisible.exists_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyDivisible.exists_of_eq

#check TopComb.TopVectorBundle.IsStablyTrivial.of_iso
/-- info: 'TopComb.TopVectorBundle.IsStablyTrivial.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyTrivial.of_iso

#check TopComb.TopVectorBundle.of_eq_of_iff
/-- info: 'TopComb.TopVectorBundle.of_eq_of_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.of_eq_of_iff

#check TopComb.TopVectorBundle.exists_of_eq_zsmul_iff
/-- info: 'TopComb.TopVectorBundle.exists_of_eq_zsmul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_of_eq_zsmul_iff

#check TopComb.EquivariantVectorBundle.forgetGroup_of
/-- info: 'TopComb.EquivariantVectorBundle.forgetGroup_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.forgetGroup_of

#check TopComb.EquivariantVectorBundle.forgetGroup_pointPullback
/-- info: 'TopComb.EquivariantVectorBundle.forgetGroup_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.forgetGroup_pointPullback

#check TopComb.EquivariantVectorBundle.cls_eq_of_pointEquiv
/-- info: 'TopComb.EquivariantVectorBundle.cls_eq_of_pointEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_eq_of_pointEquiv

#check TopComb.EquivariantVectorBundle.pointPullback_trivial
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback_trivial

#check TopComb.EquivariantVectorBundle.pointFiber_smul_fst
/-- info: 'TopComb.EquivariantVectorBundle.pointFiber_smul_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointFiber_smul_fst

#check TopComb.EquivariantVectorBundle.pointFiber_smul_snd
/-- info: 'TopComb.EquivariantVectorBundle.pointFiber_smul_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointFiber_smul_snd

#check TopComb.EquivariantVectorBundle.complexifiedProd_fst
/-- info: 'TopComb.EquivariantVectorBundle.complexifiedProd_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.complexifiedProd_fst

#check TopComb.EquivariantVectorBundle.complexifiedProd_snd
/-- info: 'TopComb.EquivariantVectorBundle.complexifiedProd_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.complexifiedProd_snd

#check TopComb.EquivariantVectorBundle.cls_complexRep_whitneySum
/-- info: 'TopComb.EquivariantVectorBundle.cls_complexRep_whitneySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_complexRep_whitneySum

#check TopComb.EquivariantVectorBundle.complexGroup_of
/-- info: 'TopComb.EquivariantVectorBundle.complexGroup_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.complexGroup_of

#check TopComb.EquivariantVectorBundle.star_traceHom_complexGroup
/-- info: 'TopComb.EquivariantVectorBundle.star_traceHom_complexGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.star_traceHom_complexGroup

#check TopComb.EquivariantVectorBundle.pointPullback_complexGroup_eq_zero
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback_complexGroup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback_complexGroup_eq_zero

#check TopComb.pointPullback_suspensionBeta_skeleton_eq_zero
/-- info: 'TopComb.pointPullback_suspensionBeta_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_suspensionBeta_skeleton_eq_zero

#check TopComb.TopVectorBundle.exists_directSum
/-- info: 'TopComb.TopVectorBundle.exists_directSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_directSum

#check TopComb.TopVectorBundle.cls_eq_sum
/-- info: 'TopComb.TopVectorBundle.cls_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_eq_sum

#check TopComb.EquivariantVectorBundle.continuous_retractProj
/-- info: 'TopComb.EquivariantVectorBundle.continuous_retractProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_retractProj

#check TopComb.EquivariantVectorBundle.continuous_retractIncl
/-- info: 'TopComb.EquivariantVectorBundle.continuous_retractIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_retractIncl

#check TopComb.EquivariantVectorBundle.fiberMap_permutationIdempotent
/-- info: 'TopComb.EquivariantVectorBundle.fiberMap_permutationIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_permutationIdempotent

#check TopComb.EquivariantVectorBundle.retractProj_retractIncl
/-- info: 'TopComb.EquivariantVectorBundle.retractProj_retractIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.retractProj_retractIncl

#check TopComb.EquivariantVectorBundle.permutationIdempotent_comp_self
/-- info: 'TopComb.EquivariantVectorBundle.permutationIdempotent_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.permutationIdempotent_comp_self

#check TopComb.EquivariantVectorBundle.exists_permutationBundle
/-- info: 'TopComb.EquivariantVectorBundle.exists_permutationBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_permutationBundle

#check TopComb.EquivariantVectorBundle.exists_forgetGroup_eq_card_smul
/-- info: 'TopComb.EquivariantVectorBundle.exists_forgetGroup_eq_card_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_forgetGroup_eq_card_smul

#check TopComb.homotopic_translation_suspension
/-- info: 'TopComb.homotopic_translation_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_translation_suspension

#check TopComb.fiberRank_of
/-- info: 'TopComb.fiberRank_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberRank_of

#check TopComb.traceHom_one_eq_zero_of_pointPullback
/-- info: 'TopComb.traceHom_one_eq_zero_of_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_one_eq_zero_of_pointPullback

#check TopComb.one_sub_pow_dvd_of_pointPullback_skeleton
/-- info: 'TopComb.one_sub_pow_dvd_of_pointPullback_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_pointPullback_skeleton

#check TopComb.conj_complexGroup
/-- info: 'TopComb.conj_complexGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_complexGroup

#check TopComb.one_sub_pow_dvd_complexGroup
/-- info: 'TopComb.one_sub_pow_dvd_complexGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_complexGroup

#check TopComb.one_sub_pow_dvd_suspensionBeta_sphere
/-- info: 'TopComb.one_sub_pow_dvd_suspensionBeta_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_suspensionBeta_sphere

#check TopComb.one_sub_pow_dvd_suspensionBeta_skeleton
/-- info: 'TopComb.one_sub_pow_dvd_suspensionBeta_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_suspensionBeta_skeleton

#check TopComb.TopVectorBundle.rankHom_of
/-- info: 'TopComb.TopVectorBundle.rankHom_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.rankHom_of

#check TopComb.TopVectorBundle.rankHom_lineClass
/-- info: 'TopComb.TopVectorBundle.rankHom_lineClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.rankHom_lineClass

#check TopComb.rankHom_forgetGroup
/-- info: 'TopComb.rankHom_forgetGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankHom_forgetGroup

#check TopComb.isStablyTrivial_of_translates
/-- info: 'TopComb.isStablyTrivial_of_translates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_of_translates

#check TopComb.nonempty_iso_product_suspension_cDisk
/-- info: 'TopComb.nonempty_iso_product_suspension_cDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_iso_product_suspension_cDisk

#check TopComb.continuous_diskToSkeleton
/-- info: 'TopComb.continuous_diskToSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskToSkeleton

#check TopComb.coe_smul_diskToSkeleton
/-- info: 'TopComb.coe_smul_diskToSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smul_diskToSkeleton

#check TopComb.exists_smul_diskToSkeleton
/-- info: 'TopComb.exists_smul_diskToSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_diskToSkeleton

#check TopComb.smul_diskToSkeleton_eq
/-- info: 'TopComb.smul_diskToSkeleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_diskToSkeleton_eq

#check TopComb.isStablyTrivial_underlying_skeleton
/-- info: 'TopComb.isStablyTrivial_underlying_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_underlying_skeleton

#check TopComb.exists_forgetGroup_eq_zsmul_skeleton
/-- info: 'TopComb.exists_forgetGroup_eq_zsmul_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forgetGroup_eq_zsmul_skeleton

#check TopComb.forgetGroup_eq_zero_skeleton
/-- info: 'TopComb.forgetGroup_eq_zero_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetGroup_eq_zero_skeleton

#check TopComb.nonempty_suspension_cSphere_homeomorph
/-- info: 'TopComb.nonempty_suspension_cSphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_suspension_cSphere_homeomorph

#check TopComb.exists_homotopic_mapsTo_skeleton_suspension
/-- info: 'TopComb.exists_homotopic_mapsTo_skeleton_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_mapsTo_skeleton_suspension

#check TopComb.exists_suspension_class
/-- info: 'TopComb.exists_suspension_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_suspension_class

#check TopComb.one_sub_pow_dvd_of_pullback_isStablyDivisible
/-- info: 'TopComb.one_sub_pow_dvd_of_pullback_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_pullback_isStablyDivisible

#check TopComb.one_sub_pow_dvd_of_isStablyDivisible
/-- info: 'TopComb.one_sub_pow_dvd_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_isStablyDivisible

#check TopComb.prime_pow_dvd_of_isStablyDivisible
/-- info: 'TopComb.prime_pow_dvd_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prime_pow_dvd_of_isStablyDivisible

#check TopComb.surjective_cyclicSkeletonIncl
/-- info: 'TopComb.surjective_cyclicSkeletonIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cyclicSkeletonIncl

#check TopComb.one_sub_pow_dvd_of_joinedOverSphere_of_isStablyTrivial
/-- info: 'TopComb.one_sub_pow_dvd_of_joinedOverSphere_of_isStablyTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_joinedOverSphere_of_isStablyTrivial

#check TopComb.one_sub_pow_dvd_of_pullback_isStablyTrivial
/-- info: 'TopComb.one_sub_pow_dvd_of_pullback_isStablyTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_pullback_isStablyTrivial

#check TopComb.one_sub_pow_dvd_of_isStablyTrivial
/-- info: 'TopComb.one_sub_pow_dvd_of_isStablyTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_isStablyTrivial

#check TopComb.TopVectorBundle.IsStablyTrivial.isStablyDivisible
/-- info: 'TopComb.TopVectorBundle.IsStablyTrivial.isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsStablyTrivial.isStablyDivisible

#check TopComb.isStablyTrivial_tangentBundleOf
/-- info: 'TopComb.isStablyTrivial_tangentBundleOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_tangentBundleOf

#check TopComb.bijective_mfderiv_sphere_add
/-- info: 'TopComb.bijective_mfderiv_sphere_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_mfderiv_sphere_add

#check TopComb.isStablyTrivial_tangentBundleOf_sphere_prod
/-- info: 'TopComb.isStablyTrivial_tangentBundleOf_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_tangentBundleOf_sphere_prod

#check TopComb.KTheory.CyclicRepRing.charEval_conj_eq
/-- info: 'TopComb.KTheory.CyclicRepRing.charEval_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.charEval_conj_eq

#check TopComb.exists_injective_character
/-- info: 'TopComb.exists_injective_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_character

#check TopComb.traceHom_inv_tangentDifference
/-- info: 'TopComb.traceHom_inv_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_inv_tangentDifference

#check TopComb.nonempty_tangentRep_iso_of_traceHom
/-- info: 'TopComb.nonempty_tangentRep_iso_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_traceHom

#check TopComb.nonempty_tangentRep_iso_of_card_eq_three
/-- info: 'TopComb.nonempty_tangentRep_iso_of_card_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_card_eq_three

#check TopComb.two_mul_prime_pow_dvd_finrank_sub_of_dvd
/-- info: 'TopComb.two_mul_prime_pow_dvd_finrank_sub_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_prime_pow_dvd_finrank_sub_of_dvd

#check TopComb.subsingleton_groupCohomology_homotopyRep
/-- info: 'TopComb.subsingleton_groupCohomology_homotopyRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_groupCohomology_homotopyRep

#check TopComb.nonempty_tangentRep_iso_of_isStablyDivisible
/-- info: 'TopComb.nonempty_tangentRep_iso_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_isStablyDivisible

#check TopComb.nonempty_tangentRep_iso_sphere_prod
/-- info: 'TopComb.nonempty_tangentRep_iso_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_sphere_prod

#check TopComb.laurentWeight_eq_sum
/-- info: 'TopComb.laurentWeight_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.laurentWeight_eq_sum

#check TopComb.laurentWeight_T
/-- info: 'TopComb.laurentWeight_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.laurentWeight_T

#check TopComb.laurentWeight_pow_eq_zero
/-- info: 'TopComb.laurentWeight_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.laurentWeight_pow_eq_zero

#check TopComb.eq_zero_of_sum_dvd_eq
/-- info: 'TopComb.eq_zero_of_sum_dvd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_sum_dvd_eq

#check TopComb.eq_zero_of_laurentWeight_dvd
/-- info: 'TopComb.eq_zero_of_laurentWeight_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_laurentWeight_dvd

#check TopComb.sum_zpowers_traceHom_laurentRep
/-- info: 'TopComb.sum_zpowers_traceHom_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_zpowers_traceHom_laurentRep

#check TopComb.exists_orderOf_eq_of_bijective
/-- info: 'TopComb.exists_orderOf_eq_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orderOf_eq_of_bijective

#check TopComb.smul_eq_of_semifree
/-- info: 'TopComb.smul_eq_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_semifree

#check TopComb.sum_zpowers_traceHom_tangentRep
/-- info: 'TopComb.sum_zpowers_traceHom_tangentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_zpowers_traceHom_tangentRep

#check TopComb.finrank_fixedTangentSubspace_eq_of_semifree
/-- info: 'TopComb.finrank_fixedTangentSubspace_eq_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_eq_of_semifree

#check TopComb.boundaryless_modelWithCorners_pi
/-- info: 'TopComb.boundaryless_modelWithCorners_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryless_modelWithCorners_pi

#check TopComb.isStablyTrivial_tangentBundleOf_sphere_pi
/-- info: 'TopComb.isStablyTrivial_tangentBundleOf_sphere_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_tangentBundleOf_sphere_pi

#check TopComb.finrank_fixedTangentSubspace_eq_sphere_pi
/-- info: 'TopComb.finrank_fixedTangentSubspace_eq_sphere_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_eq_sphere_pi

#check TopComb.isSmoothGVectorBundle_iff_isSmoothEquivariantVectorBundle
/-- info: 'TopComb.isSmoothGVectorBundle_iff_isSmoothEquivariantVectorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothGVectorBundle_iff_isSmoothEquivariantVectorBundle

#check TopComb.isPreconnected_compl_of_involution
/-- info: 'TopComb.isPreconnected_compl_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_compl_of_involution

#check TopComb.finrank_fixedTangentSubspace_ne_of_isolated
/-- info: 'TopComb.finrank_fixedTangentSubspace_ne_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_ne_of_isolated

#check TopComb.exists_linear_chart
/-- info: 'TopComb.exists_linear_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linear_chart

#check TopComb.isPreconnected_compl_fixedPoints_of_isolated
/-- info: 'TopComb.isPreconnected_compl_fixedPoints_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_compl_fixedPoints_of_isolated

#check TopComb.image_symm_mem_nhds
/-- info: 'TopComb.image_symm_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_symm_mem_nhds

#check TopComb.eq_compl_of_invariant
/-- info: 'TopComb.eq_compl_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_compl_of_invariant

#check TopComb.mem_fixedPoints_iff_of_card_two
/-- info: 'TopComb.mem_fixedPoints_iff_of_card_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_iff_of_card_two

#check TopComb.interior_fixedPoints_eq_empty_or
/-- info: 'TopComb.interior_fixedPoints_eq_empty_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interior_fixedPoints_eq_empty_or

#check TopComb.subsingleton_cohomology_mod_two_of_simplyConnected
/-- info: 'TopComb.subsingleton_cohomology_mod_two_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_mod_two_of_simplyConnected

#check TopComb.exists_segments_of_fixed
/-- info: 'TopComb.exists_segments_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_segments_of_fixed

#check TopComb.forall_segment_ne_or
/-- info: 'TopComb.forall_segment_ne_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_segment_ne_or

#check TopComb.isZero_singularHomology_one_of_simplyConnected
/-- info: 'TopComb.isZero_singularHomology_one_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_one_of_simplyConnected

#check TopComb.isolated_fixedPoints_stiefel_two
/-- info: 'TopComb.isolated_fixedPoints_stiefel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isolated_fixedPoints_stiefel_two

#check TopComb.isStablyTrivial_tangentBundleOf_stiefel_two
/-- info: 'TopComb.isStablyTrivial_tangentBundleOf_stiefel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_tangentBundleOf_stiefel_two

#check TopComb.isolated_fixedPoints_of_involution
/-- info: 'TopComb.isolated_fixedPoints_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isolated_fixedPoints_of_involution

#check TopComb.isolated_fixedPoints_of_diffeomorph_stiefel_two
/-- info: 'TopComb.isolated_fixedPoints_of_diffeomorph_stiefel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isolated_fixedPoints_of_diffeomorph_stiefel_two

#check TopComb.exists_lieGroup_units_int
/-- info: 'TopComb.exists_lieGroup_units_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lieGroup_units_int

#check TopComb.simplyConnectedSpace_stiefel_two
/-- info: 'TopComb.simplyConnectedSpace_stiefel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_stiefel_two

#check TopComb.isLocallyEuclideanAt_zero_of_isOpen_singleton
/-- info: 'TopComb.isLocallyEuclideanAt_zero_of_isOpen_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_zero_of_isOpen_singleton

#check TopComb.subsingleton_homotopyGroup_stiefel_two
/-- info: 'TopComb.subsingleton_homotopyGroup_stiefel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_stiefel_two

#check TopComb.coeSphereProd
/-- info: 'TopComb.coeSphereProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeSphereProd

#check TopComb.SphereTwist.trace_mfderiv
/-- info: 'TopComb.SphereTwist.trace_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.trace_mfderiv

#check TopComb.trace_eq_sub_of_comp_eq
/-- info: 'TopComb.trace_eq_sub_of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_sub_of_comp_eq

#check TopComb.mfderiv_coeSphereProd
/-- info: 'TopComb.mfderiv_coeSphereProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_coeSphereProd

#check TopComb.SphereTwist.contMDiff_smul
/-- info: 'TopComb.SphereTwist.contMDiff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.contMDiff_smul

#check TopComb.SphereTwist.contDiff_ambient
/-- info: 'TopComb.SphereTwist.contDiff_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.contDiff_ambient

#check TopComb.trace_mfderiv_sphere_prod
/-- info: 'TopComb.trace_mfderiv_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_mfderiv_sphere_prod

#check TopComb.SphereTwist.fixedSubspace
/-- info: 'TopComb.SphereTwist.fixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.fixedSubspace

#check TopComb.SphereTwist.traceHom_tangentDifference
/-- info: 'TopComb.SphereTwist.traceHom_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.traceHom_tangentDifference

#check TopComb.mfderiv_coe_sphere_complement
/-- info: 'TopComb.mfderiv_coe_sphere_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_coe_sphere_complement

#check TopComb.SphereTwist.contMDiffSMul
/-- info: 'TopComb.SphereTwist.contMDiffSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.contMDiffSMul

#check TopComb.SphereTwist.card_mul_finrank_sub
/-- info: 'TopComb.SphereTwist.card_mul_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.card_mul_finrank_sub

#check TopComb.SphereTwist.action
/-- info: 'TopComb.SphereTwist.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.action

#check TopComb.SphereTwist.exists_homeomorph_fixedPoints
/-- info: 'TopComb.SphereTwist.exists_homeomorph_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.exists_homeomorph_fixedPoints

#check TopComb.SphereTwist.ambient
/-- info: 'TopComb.SphereTwist.ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.ambient

#check TopComb.SphereTwist.coe_smul_fst
/-- info: 'TopComb.SphereTwist.coe_smul_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.coe_smul_fst

#check TopComb.SphereTwist.mem_fixedPoints_iff
/-- info: 'TopComb.SphereTwist.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.mem_fixedPoints_iff

#check TopComb.contMDiff_coeSphereProd
/-- info: 'TopComb.contMDiff_coeSphereProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_coeSphereProd

#check TopComb.SphereTwist.coe_smul_snd
/-- info: 'TopComb.SphereTwist.coe_smul_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwist.coe_smul_snd

#check TopComb.CliffordMatrices.trace_step
/-- info: 'TopComb.CliffordMatrices.trace_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.trace_step

#check TopComb.CliffordMatrices.diag
/-- info: 'TopComb.CliffordMatrices.diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.diag

#check TopComb.CliffordMatrices.conjTranspose_diag_mul
/-- info: 'TopComb.CliffordMatrices.conjTranspose_diag_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.conjTranspose_diag_mul

#check TopComb.exists_signed_powers
/-- info: 'TopComb.exists_signed_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_signed_powers

#check TopComb.CliffordMatrices.circle_conj_mul
/-- info: 'TopComb.CliffordMatrices.circle_conj_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.circle_conj_mul

#check TopComb.CliffordMatrices.conjTranspose_cocycle_mul
/-- info: 'TopComb.CliffordMatrices.conjTranspose_cocycle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.conjTranspose_cocycle_mul

#check TopComb.CliffordMatrices.diag_mul
/-- info: 'TopComb.CliffordMatrices.diag_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.diag_mul

#check TopComb.CliffordMatrices.linear_mul_linear
/-- info: 'TopComb.CliffordMatrices.linear_mul_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.linear_mul_linear

#check TopComb.CliffordMatrices.step
/-- info: 'TopComb.CliffordMatrices.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.step

#check TopComb.CliffordMatrices.diag_one
/-- info: 'TopComb.CliffordMatrices.diag_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.diag_one

#check TopComb.CliffordMatrices.cocycle
/-- info: 'TopComb.CliffordMatrices.cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.cocycle

#check TopComb.CliffordMatrices.cocycle_one
/-- info: 'TopComb.CliffordMatrices.cocycle_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.cocycle_one

#check TopComb.CliffordMatrices.cocycle_mul
/-- info: 'TopComb.CliffordMatrices.cocycle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.cocycle_mul

#check TopComb.CliffordMatrices.contDiff_cocycle
/-- info: 'TopComb.CliffordMatrices.contDiff_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.contDiff_cocycle

#check TopComb.CliffordMatrices.base
/-- info: 'TopComb.CliffordMatrices.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.base

#check TopComb.CliffordMatrices.circle_mul_conj
/-- info: 'TopComb.CliffordMatrices.circle_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.circle_mul_conj

#check TopComb.CliffordMatrices.trace_cocycle_sub
/-- info: 'TopComb.CliffordMatrices.trace_cocycle_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.trace_cocycle_sub

#check TopComb.exists_cliffordMatrices
/-- info: 'TopComb.exists_cliffordMatrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cliffordMatrices

#check TopComb.CliffordMatrices.diagonal_elim
/-- info: 'TopComb.CliffordMatrices.diagonal_elim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordMatrices.diagonal_elim

#check TopComb.norm_extendOp
/-- info: 'TopComb.norm_extendOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_extendOp

#check TopComb.trace_realMatrixOp
/-- info: 'TopComb.trace_realMatrixOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_realMatrixOp

#check TopComb.RotationCoordinates.norm_pole
/-- info: 'TopComb.RotationCoordinates.norm_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCoordinates.norm_pole

#check TopComb.coproj_apply
/-- info: 'TopComb.coproj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coproj_apply

#check TopComb.exists_sphereTwist
/-- info: 'TopComb.exists_sphereTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereTwist

#check TopComb.extendOp_one
/-- info: 'TopComb.extendOp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendOp_one

#check TopComb.realMatrixOp_mul
/-- info: 'TopComb.realMatrixOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realMatrixOp_mul

#check TopComb.extendOp_apply
/-- info: 'TopComb.extendOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendOp_apply

#check TopComb.nonempty_rotationCoordinates
/-- info: 'TopComb.nonempty_rotationCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_rotationCoordinates

#check TopComb.realMatrixOp
/-- info: 'TopComb.realMatrixOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realMatrixOp

#check TopComb.RotationCoordinates.norm_rotation
/-- info: 'TopComb.RotationCoordinates.norm_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCoordinates.norm_rotation

#check TopComb.nonempty_linearIsometryEquiv_of_finrank_eq
/-- info: 'TopComb.nonempty_linearIsometryEquiv_of_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_linearIsometryEquiv_of_finrank_eq

#check TopComb.coproj
/-- info: 'TopComb.coproj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coproj

#check TopComb.RotationCoordinates.rotation_eq_iff
/-- info: 'TopComb.RotationCoordinates.rotation_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCoordinates.rotation_eq_iff

#check TopComb.trace_extendOp
/-- info: 'TopComb.trace_extendOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_extendOp

#check TopComb.RotationCoordinates.rot
/-- info: 'TopComb.RotationCoordinates.rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCoordinates.rot

#check TopComb.norm_realMatrixOp
/-- info: 'TopComb.norm_realMatrixOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_realMatrixOp

#check TopComb.realMatrixOp_one
/-- info: 'TopComb.realMatrixOp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realMatrixOp_one

#check TopComb.contDiff_extendOp
/-- info: 'TopComb.contDiff_extendOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_extendOp

#check TopComb.RotationCoordinates.sum_eq_one
/-- info: 'TopComb.RotationCoordinates.sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCoordinates.sum_eq_one

#check TopComb.extendOp
/-- info: 'TopComb.extendOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendOp

#check TopComb.coproj_extendOp
/-- info: 'TopComb.coproj_extendOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coproj_extendOp

#check TopComb.extendOp_mul
/-- info: 'TopComb.extendOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendOp_mul

#check TopComb.realMatrixOp_sub
/-- info: 'TopComb.realMatrixOp_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realMatrixOp_sub

#check TopComb.cliffordTwist
/-- info: 'TopComb.cliffordTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cliffordTwist

#check TopComb.halfTwoSub_add_conj
/-- info: 'TopComb.halfTwoSub_add_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTwoSub_add_conj

#check TopComb.characterSum_halfTwoSub
/-- info: 'TopComb.characterSum_halfTwoSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_halfTwoSub

#check TopComb.not_five_cube_dvd_two_sub
/-- info: 'TopComb.not_five_cube_dvd_two_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_five_cube_dvd_two_sub

#check TopComb.characterSum_gen_pow
/-- info: 'TopComb.characterSum_gen_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_gen_pow

#check TopComb.dvd_of_characterSum
/-- info: 'TopComb.dvd_of_characterSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_of_characterSum

#check TopComb.character_pow_card
/-- info: 'TopComb.character_pow_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_pow_card

#check TopComb.tangentDifference_ne_two_sub
/-- info: 'TopComb.tangentDifference_ne_two_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentDifference_ne_two_sub

#check TopComb.one_sub_pow_eq_sum
/-- info: 'TopComb.one_sub_pow_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_eq_sum

#check TopComb.characterSum_natCast_mul
/-- info: 'TopComb.characterSum_natCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_natCast_mul

#check TopComb.exists_action_tangentDifference
/-- info: 'TopComb.exists_action_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_action_tangentDifference

#check TopComb.one_sub_pow_dvd_prime_pow_mul_pow
/-- info: 'TopComb.one_sub_pow_dvd_prime_pow_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_prime_pow_mul_pow

#check TopComb.halfTwoSub
/-- info: 'TopComb.halfTwoSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTwoSub

#check TopComb.characterSum_conj
/-- info: 'TopComb.characterSum_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_conj

#check TopComb.characterSum_one_sub_gen_pow
/-- info: 'TopComb.characterSum_one_sub_gen_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_one_sub_gen_pow

#check TopComb.characterSum_one
/-- info: 'TopComb.characterSum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum_one

#check TopComb.one_sub_pow_dvd_halfTwoSub
/-- info: 'TopComb.one_sub_pow_dvd_halfTwoSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_halfTwoSub

#check TopComb.subsingleton_homotopyGroup_sphere_prod
/-- info: 'TopComb.subsingleton_homotopyGroup_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_sphere_prod

#check TopComb.exists_action_prime_pow_mul
/-- info: 'TopComb.exists_action_prime_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_action_prime_pow_mul

#check TopComb.characterSum
/-- info: 'TopComb.characterSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterSum

#check TopComb.gen_mul_gen_pow_pred
/-- info: 'TopComb.gen_mul_gen_pow_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gen_mul_gen_pow_pred
