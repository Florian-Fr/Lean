module

import TopComb.GCW.HopfTheorem.SkeletalClass
import TopComb.GCW.HopfTheorem.CochainNorm
import TopComb.GCW.HopfTheorem.Transfer
import TopComb.GCW.HopfTheorem.MapDegree
import TopComb.GCW.HopfTheorem.FreePair
import TopComb.GCW.HopfTheorem.WeylPair
import TopComb.GCW.HopfTheorem.Gluing
import TopComb.GCW.HopfTheorem.Extension
import TopComb.GCW.HopfTheorem.OrbitStep
import TopComb.GCW.HopfTheorem.Classification
import TopComb.GCW.HopfTheorem.TopDegree
import TopComb.GCW.HopfTheorem.Conjugation
import TopComb.GCW.HopfTheorem.CohomologySum
import TopComb.GCW.HopfTheorem.TriangularIndex
import TopComb.GCW.HopfTheorem.Pointed
import TopComb.GCW.HopfTheorem.GSuspension
import TopComb.GCW.HopfTheorem.SuspensionDegree
import TopComb.GCW.HopfTheorem.DegreeImage
import TopComb.GCW.HopfTheorem.DegreePullback

/-! Axiom audit for the equivariant Hopf theorem for finite groups: every `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check @TopComb.Fundamental.onSkeleton_add
/--
info: 'TopComb.Fundamental.onSkeleton_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_add

#check @TopComb.Fundamental.skeletalClass
/--
info: 'TopComb.Fundamental.skeletalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.skeletalClass

#check @TopComb.Fundamental.skeletalClass_apply
/--
info: 'TopComb.Fundamental.skeletalClass_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.skeletalClass_apply

#check @TopComb.Fundamental.skeletalClass_boundary
/--
info: 'TopComb.Fundamental.skeletalClass_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.skeletalClass_boundary

#check @TopComb.Fundamental.skeletalClass_surjective
/--
info: 'TopComb.Fundamental.skeletalClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.skeletalClass_surjective

#check @TopComb.Fundamental.exists_boundary_of_skeletalClass_eq_zero
/--
info: 'TopComb.Fundamental.exists_boundary_of_skeletalClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.exists_boundary_of_skeletalClass_eq_zero

#check @TopComb.Fundamental.onSkeleton_map
/--
info: 'TopComb.Fundamental.onSkeleton_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_map

#check @TopComb.Fundamental.skeletalClass_map
/--
info: 'TopComb.Fundamental.skeletalClass_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.skeletalClass_map

#check @TopComb.repAction
/--
info: 'TopComb.repAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repAction

#check @TopComb.intLinear
/--
info: 'TopComb.intLinear' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intLinear

#check @TopComb.exists_int_basis
/--
info: 'TopComb.exists_int_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_int_basis

#check @TopComb.repNorm
/--
info: 'TopComb.repNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repNorm

#check @TopComb.repNorm_apply
/--
info: 'TopComb.repNorm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repNorm_apply

#check @TopComb.repNorm_surjective
/--
info: 'TopComb.repNorm_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repNorm_surjective

#check @TopComb.RelGCWComplex.conjCochain
/--
info: 'TopComb.RelGCWComplex.conjCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.conjCochain

#check @TopComb.RelGCWComplex.cochainNorm
/--
info: 'TopComb.RelGCWComplex.cochainNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm

#check @TopComb.RelGCWComplex.cochainNorm_apply
/--
info: 'TopComb.RelGCWComplex.cochainNorm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm_apply

#check @TopComb.RelGCWComplex.forgetCochain_cochainNorm
/--
info: 'TopComb.RelGCWComplex.forgetCochain_cochainNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain_cochainNorm

#check @TopComb.RelGCWComplex.cochainNorm_add
/--
info: 'TopComb.RelGCWComplex.cochainNorm_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm_add

#check @TopComb.RelGCWComplex.cochainNorm_forgetCochain
/--
info: 'TopComb.RelGCWComplex.cochainNorm_forgetCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm_forgetCochain

#check @TopComb.RelGCWComplex.cochainNorm_boundary
/--
info: 'TopComb.RelGCWComplex.cochainNorm_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm_boundary

#check @TopComb.RelGCWComplex.cochainNorm_surjective
/--
info: 'TopComb.RelGCWComplex.cochainNorm_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainNorm_surjective

#check @TopComb.RelGCWComplex.equivariantClass
/--
info: 'TopComb.RelGCWComplex.equivariantClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.equivariantClass

#check @TopComb.RelGCWComplex.equivariantClass_sub
/--
info: 'TopComb.RelGCWComplex.equivariantClass_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.equivariantClass_sub

#check @TopComb.RelGCWComplex.absoluteComparison_π
/--
info: 'TopComb.RelGCWComplex.absoluteComparison_π' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteComparison_π

#check @TopComb.RelGCWComplex.SameSigns
/--
info: 'TopComb.RelGCWComplex.SameSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns

#check @TopComb.RelGCWComplex.SameSigns.coefficient
/--
info: 'TopComb.RelGCWComplex.SameSigns.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.coefficient

#check @TopComb.RelGCWComplex.SameSigns.cohomology
/--
info: 'TopComb.RelGCWComplex.SameSigns.cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.cohomology

#check @TopComb.RelGCWComplex.SameSigns.skeletalClass_conj
/--
info: 'TopComb.RelGCWComplex.SameSigns.skeletalClass_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.skeletalClass_conj

#check @TopComb.RelGCWComplex.SameSigns.equivariantClass_norm
/--
info: 'TopComb.RelGCWComplex.SameSigns.equivariantClass_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.equivariantClass_norm

#check @TopComb.RelGCWComplex.SameSigns.equivariantClass_dvd
/--
info: 'TopComb.RelGCWComplex.SameSigns.equivariantClass_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.equivariantClass_dvd

#check @TopComb.RelGCWComplex.SameSigns.exists_equivariantClass_eq
/--
info: 'TopComb.RelGCWComplex.SameSigns.exists_equivariantClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.exists_equivariantClass_eq

#check @TopComb.RelGCWComplex.SameSigns.exists_boundary_of_equivariantClass_eq_zero
/--
info: 'TopComb.RelGCWComplex.SameSigns.exists_boundary_of_equivariantClass_eq_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.exists_boundary_of_equivariantClass_eq_zero

#check @TopComb.RelGCWComplex.SameSigns.absoluteComparison_dvd
/--
info: 'TopComb.RelGCWComplex.SameSigns.absoluteComparison_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.absoluteComparison_dvd

#check @TopComb.RelGCWComplex.SameSigns.exists_absoluteComparison_eq
/--
info: 'TopComb.RelGCWComplex.SameSigns.exists_absoluteComparison_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.exists_absoluteComparison_eq

#check @TopComb.RelGCWComplex.SameSigns.absoluteComparison_injective_of_free
/--
info: 'TopComb.RelGCWComplex.SameSigns.absoluteComparison_injective_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SameSigns.absoluteComparison_injective_of_free

#check @TopComb.integralCohomology
/--
info: 'TopComb.integralCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralCohomology

#check @TopComb.integralPullback
/--
info: 'TopComb.integralPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback

#check @TopComb.CohomologyOrientation
/--
info: 'TopComb.CohomologyOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation

#check @TopComb.CohomologyOrientation.generator
/--
info: 'TopComb.CohomologyOrientation.generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation.generator

#check @TopComb.CohomologyOrientation.eq_smul_generator
/--
info: 'TopComb.CohomologyOrientation.eq_smul_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation.eq_smul_generator

#check @TopComb.integralPullback_id
/--
info: 'TopComb.integralPullback_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_id

#check @TopComb.integralPullback_comp
/--
info: 'TopComb.integralPullback_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_comp

#check @TopComb.integralPullback_eq_of_homotopic
/--
info: 'TopComb.integralPullback_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_eq_of_homotopic

#check @TopComb.mapDegree
/--
info: 'TopComb.mapDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree

#check @TopComb.mapDegree_spec
/--
info: 'TopComb.mapDegree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_spec

#check @TopComb.mapDegree_eq_iff
/--
info: 'TopComb.mapDegree_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_eq_iff

#check @TopComb.mapDegree_eq_of_homotopic
/--
info: 'TopComb.mapDegree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_eq_of_homotopic

#check @TopComb.mapDegree_id
/--
info: 'TopComb.mapDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_id

#check @TopComb.mapDegree_comp
/--
info: 'TopComb.mapDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_comp

#check @TopComb.CohomologyOrientation.congr
/--
info: 'TopComb.CohomologyOrientation.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation.congr

#check @TopComb.CohomologyOrientation.congr_apply
/--
info: 'TopComb.CohomologyOrientation.congr_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation.congr_apply

#check @TopComb.translation
/--
info: 'TopComb.translation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translation

#check @TopComb.orientationSign
/--
info: 'TopComb.orientationSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orientationSign

#check @TopComb.orientationSign_apply
/--
info: 'TopComb.orientationSign_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orientationSign_apply

#check @TopComb.integralPullback_translation
/--
info: 'TopComb.integralPullback_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_translation

#check @TopComb.orientationSign_eq_of_equivariant
/--
info: 'TopComb.orientationSign_eq_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orientationSign_eq_of_equivariant

#check @TopComb.orientationEvaluation
/--
info: 'TopComb.orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orientationEvaluation

#check @TopComb.classOf_orientationEvaluation
/--
info: 'TopComb.classOf_orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOf_orientationEvaluation

#check @TopComb.pull_orientationEvaluation
/--
info: 'TopComb.pull_orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_orientationEvaluation

#check @TopComb.isIso_orientationEvaluation
/--
info: 'TopComb.isIso_orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_orientationEvaluation

#check @TopComb.nonempty_homEquiv
/--
info: 'TopComb.nonempty_homEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homEquiv

#check @TopComb.bijective_singularKronecker
/--
info: 'TopComb.bijective_singularKronecker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularKronecker

#check @TopComb.nonempty_cohomologyOrientation
/--
info: 'TopComb.nonempty_cohomologyOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomologyOrientation

#check @TopComb.RelGCWComplex.ofWhole
/--
info: 'TopComb.RelGCWComplex.ofWhole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.ofWhole

#check @TopComb.RelGCWComplex.ofWhole_extendable
/--
info: 'TopComb.RelGCWComplex.ofWhole_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.ofWhole_extendable

#check @TopComb.baseHomotopy
/--
info: 'TopComb.baseHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseHomotopy

#check @TopComb.RelGCWComplex.exists_homotopy_of_connected
/--
info: 'TopComb.RelGCWComplex.exists_homotopy_of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_of_connected

#check @TopComb.RelGCWComplex.skeletonIncl
/--
info: 'TopComb.RelGCWComplex.skeletonIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletonIncl

#check @TopComb.RelGCWComplex.ofWhole_top
/--
info: 'TopComb.RelGCWComplex.ofWhole_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.ofWhole_top

#check @TopComb.RelGCWComplex.isIso_skeletonIncl
/--
info: 'TopComb.RelGCWComplex.isIso_skeletonIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIso_skeletonIncl

#check @TopComb.RelGCWComplex.skeletonIncl_bijective
/--
info: 'TopComb.RelGCWComplex.skeletonIncl_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletonIncl_bijective

#check @TopComb.RelGCWComplex.skeletonMap_smul
/--
info: 'TopComb.RelGCWComplex.skeletonMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletonMap_smul

#check @TopComb.RelGCWComplex.isZero_skeletonObj_zero
/--
info: 'TopComb.RelGCWComplex.isZero_skeletonObj_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_skeletonObj_zero

#check @TopComb.HopfPair
/--
info: 'TopComb.HopfPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair

#check @TopComb.HopfPair.dim_le
/--
info: 'TopComb.HopfPair.dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.dim_le

#check @TopComb.HopfPair.free
/--
info: 'TopComb.HopfPair.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.free

#check @TopComb.HopfPair.nonempty
/--
info: 'TopComb.HopfPair.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.nonempty

#check @TopComb.HopfPair.connected
/--
info: 'TopComb.HopfPair.connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.connected

#check @TopComb.HopfPair.homotopy_equiv
/--
info: 'TopComb.HopfPair.homotopy_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.homotopy_equiv

#check @TopComb.HopfPair.source
/--
info: 'TopComb.HopfPair.source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.source

#check @TopComb.HopfPair.target
/--
info: 'TopComb.HopfPair.target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.target

#check @TopComb.HopfPair.sign_eq
/--
info: 'TopComb.HopfPair.sign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.sign_eq

#check @TopComb.HopfPair.evaluation
/--
info: 'TopComb.HopfPair.evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.evaluation

#check @TopComb.HopfPair.isIso_evaluation
/--
info: 'TopComb.HopfPair.isIso_evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.isIso_evaluation

#check @TopComb.HopfPair.sameSigns
/--
info: 'TopComb.HopfPair.sameSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.sameSigns

#check @TopComb.HopfPair.degree
/--
info: 'TopComb.HopfPair.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.degree

#check @TopComb.HopfPair.absolute_gamma
/--
info: 'TopComb.HopfPair.absolute_gamma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.absolute_gamma

#check @TopComb.HopfPair.isEmpty_cell
/--
info: 'TopComb.HopfPair.isEmpty_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.isEmpty_cell

#check @TopComb.HopfPair.eq_zero_of_card_zsmul
/--
info: 'TopComb.HopfPair.eq_zero_of_card_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.eq_zero_of_card_zsmul

#check @TopComb.HopfPair.degree_modEq
/--
info: 'TopComb.HopfPair.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.degree_modEq

#check @TopComb.HopfPair.exists_degree_eq
/--
info: 'TopComb.HopfPair.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.exists_degree_eq

#check @TopComb.HopfPair.exists_homotopy
/--
info: 'TopComb.HopfPair.exists_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfPair.exists_homotopy

#check @TopComb.IsClosedFamily
/--
info: 'TopComb.IsClosedFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily

#check @TopComb.IsClosedFamily.conj
/--
info: 'TopComb.IsClosedFamily.conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily.conj

#check @TopComb.IsClosedFamily.mono
/--
info: 'TopComb.IsClosedFamily.mono' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily.mono

#check @TopComb.stabilizer_eq_of_notMem
/--
info: 'TopComb.stabilizer_eq_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_notMem

#check @TopComb.fixedAbove
/--
info: 'TopComb.fixedAbove' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedAbove

#check @TopComb.isotropyIn_inter_fixedPoints
/--
info: 'TopComb.isotropyIn_inter_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyIn_inter_fixedPoints

#check @TopComb.weyl_stabilizer_eq_bot
/--
info: 'TopComb.weyl_stabilizer_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weyl_stabilizer_eq_bot

#check @TopComb.RelGCWComplex.weylPair
/--
info: 'TopComb.RelGCWComplex.weylPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.weylPair

#check @TopComb.RelGCWComplex.mem_weylPair_skeletonLT
/--
info: 'TopComb.RelGCWComplex.mem_weylPair_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.mem_weylPair_skeletonLT

#check @TopComb.RelGCWComplex.isZero_integralCohomology
/--
info: 'TopComb.RelGCWComplex.isZero_integralCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_integralCohomology

#check @TopComb.RelGCWComplex.IsSubcomplex.weylRel
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.weylRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.weylRel

#check @TopComb.RelGCWComplex.IsSubcomplex.mem_weylRel_skeletonLT
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.mem_weylRel_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.mem_weylRel_skeletonLT

#check @TopComb.RelGCWComplex.IsSubcomplex.univ_subset_weylRel
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.univ_subset_weylRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.univ_subset_weylRel

#check @TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology

#check @TopComb.RelGCWComplex.isSubcomplex_of_isClosedFamily
/--
info: 'TopComb.RelGCWComplex.isSubcomplex_of_isClosedFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isSubcomplex_of_isClosedFamily

#check @TopComb.fixedPointsMap
/--
info: 'TopComb.fixedPointsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsMap

#check @TopComb.coe_fixedPointsMap
/--
info: 'TopComb.coe_fixedPointsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedPointsMap

#check @TopComb.fixedPointsMap_smul
/--
info: 'TopComb.fixedPointsMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsMap_smul

#check @TopComb.mapConjSubgroup
/--
info: 'TopComb.mapConjSubgroup' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup

#check @TopComb.mapConjSubgroup_mul
/--
info: 'TopComb.mapConjSubgroup_mul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_mul

#check @TopComb.mapConjSubgroup_one
/--
info: 'TopComb.mapConjSubgroup_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_one

#check @TopComb.mapConjSubgroup_inv_mapConjSubgroup
/--
info: 'TopComb.mapConjSubgroup_inv_mapConjSubgroup' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_inv_mapConjSubgroup

#check @TopComb.mapConjSubgroup_mapConjSubgroup_inv
/--
info: 'TopComb.mapConjSubgroup_mapConjSubgroup_inv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_mapConjSubgroup_inv

#check @TopComb.mapConjSubgroup_mono
/--
info: 'TopComb.mapConjSubgroup_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_mono

#check @TopComb.mapConjSubgroup_lt
/--
info: 'TopComb.mapConjSubgroup_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_lt

#check @TopComb.addClass
/--
info: 'TopComb.addClass' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addClass

#check @TopComb.mem_addClass_self
/--
info: 'TopComb.mem_addClass_self' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_addClass_self

#check @TopComb.IsClosedFamily.of_conj
/--
info: 'TopComb.IsClosedFamily.of_conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily.of_conj

#check @TopComb.IsClosedFamily.addClass
/--
info: 'TopComb.IsClosedFamily.addClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily.addClass

#check @TopComb.mem_isotropyIn_smul_iff
/--
info: 'TopComb.mem_isotropyIn_smul_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_isotropyIn_smul_iff

#check @TopComb.mem_isotropyIn_addClass_iff
/--
info: 'TopComb.mem_isotropyIn_addClass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_isotropyIn_addClass_iff

#check @TopComb.IsClosedFamily.induction
/--
info: 'TopComb.IsClosedFamily.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedFamily.induction

#check @TopComb.aboveFamily
/--
info: 'TopComb.aboveFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aboveFamily

#check @TopComb.isClosedFamily_aboveFamily
/--
info: 'TopComb.isClosedFamily_aboveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedFamily_aboveFamily

#check @TopComb.mem_aboveFamily_of_lt
/--
info: 'TopComb.mem_aboveFamily_of_lt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_aboveFamily_of_lt

#check @TopComb.notMem_aboveFamily
/--
info: 'TopComb.notMem_aboveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_aboveFamily

#check @TopComb.exists_glue_fixedPoints
/--
info: 'TopComb.exists_glue_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_fixedPoints

#check @TopComb.hasDiskLifting_fixedRestrict_unit
/--
info: 'TopComb.hasDiskLifting_fixedRestrict_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_fixedRestrict_unit

#check @TopComb.RelGCWComplex.exists_extend_of_connected
/--
info: 'TopComb.RelGCWComplex.exists_extend_of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_of_connected

#check @TopComb.GMap.fixed
/--
info: 'TopComb.GMap.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.fixed

#check @TopComb.HopfOrbit
/--
info: 'TopComb.HopfOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit

#check @TopComb.HopfOrbit.dim_le
/--
info: 'TopComb.HopfOrbit.dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.dim_le

#check @TopComb.HopfOrbit.nonempty
/--
info: 'TopComb.HopfOrbit.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.nonempty

#check @TopComb.HopfOrbit.connected
/--
info: 'TopComb.HopfOrbit.connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.connected

#check @TopComb.HopfOrbit.homotopy_equiv
/--
info: 'TopComb.HopfOrbit.homotopy_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.homotopy_equiv

#check @TopComb.HopfOrbit.source
/--
info: 'TopComb.HopfOrbit.source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.source

#check @TopComb.HopfOrbit.target
/--
info: 'TopComb.HopfOrbit.target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.target

#check @TopComb.HopfOrbit.behaviour
/--
info: 'TopComb.HopfOrbit.behaviour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.behaviour

#check @TopComb.HopfOrbit.degree
/--
info: 'TopComb.HopfOrbit.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.degree

#check @TopComb.HopfOrbit.pair
/--
info: 'TopComb.HopfOrbit.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.pair

#check @TopComb.HopfOrbit.degree_modEq
/--
info: 'TopComb.HopfOrbit.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.degree_modEq

#check @TopComb.HopfOrbit.exists_weylMap
/--
info: 'TopComb.HopfOrbit.exists_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.exists_weylMap

#check @TopComb.IsGHomotopyOn
/--
info: 'TopComb.IsGHomotopyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn

#check @TopComb.IsGHomotopyOn.continuousOn
/--
info: 'TopComb.IsGHomotopyOn.continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.continuousOn

#check @TopComb.IsGHomotopyOn.map_smul
/--
info: 'TopComb.IsGHomotopyOn.map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.map_smul

#check @TopComb.IsGHomotopyOn.map_zero
/--
info: 'TopComb.IsGHomotopyOn.map_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.map_zero

#check @TopComb.IsGHomotopyOn.map_one
/--
info: 'TopComb.IsGHomotopyOn.map_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.map_one

#check @TopComb.IsGHomotopyOn.mem_fixedPoints
/--
info: 'TopComb.IsGHomotopyOn.mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.mem_fixedPoints

#check @TopComb.IsGHomotopyOn.exists_addClass
/--
info: 'TopComb.IsGHomotopyOn.exists_addClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.exists_addClass

#check @TopComb.HopfOrbit.exists_homotopy
/--
info: 'TopComb.HopfOrbit.exists_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.exists_homotopy

#check @TopComb.exists_homotopy_addClass_of_connected
/--
info: 'TopComb.exists_homotopy_addClass_of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_addClass_of_connected

#check @TopComb.isotropyTypes
/--
info: 'TopComb.isotropyTypes' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyTypes

#check @TopComb.hopfSupport
/--
info: 'TopComb.hopfSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfSupport

#check @TopComb.HopfAssumptions
/--
info: 'TopComb.HopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions

#check @TopComb.HopfAssumptions.dim_le
/--
info: 'TopComb.HopfAssumptions.dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.dim_le

#check @TopComb.HopfAssumptions.nonempty
/--
info: 'TopComb.HopfAssumptions.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.nonempty

#check @TopComb.HopfAssumptions.connected
/--
info: 'TopComb.HopfAssumptions.connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.connected

#check @TopComb.HopfAssumptions.cohomology
/--
info: 'TopComb.HopfAssumptions.cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.cohomology

#check @TopComb.HopfAssumptions.homotopy_equiv
/--
info: 'TopComb.HopfAssumptions.homotopy_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.homotopy_equiv

#check @TopComb.HopfAssumptions.behaviour
/--
info: 'TopComb.HopfAssumptions.behaviour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.behaviour

#check @TopComb.HopfOrientation
/--
info: 'TopComb.HopfOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation

#check @TopComb.HopfOrientation.source
/--
info: 'TopComb.HopfOrientation.source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.source

#check @TopComb.HopfOrientation.target
/--
info: 'TopComb.HopfOrientation.target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.target

#check @TopComb.HopfOrientation.degree
/--
info: 'TopComb.HopfOrientation.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degree

#check @TopComb.HopfOrientation.degree_spec
/--
info: 'TopComb.HopfOrientation.degree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degree_spec

#check @TopComb.HopfOrientation.degree_eq_of_isGHomotopic
/--
info: 'TopComb.HopfOrientation.degree_eq_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degree_eq_of_isGHomotopic

#check @TopComb.HopfAssumptions.nonempty_target
/--
info: 'TopComb.HopfAssumptions.nonempty_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.nonempty_target

#check @TopComb.HopfAssumptions.orbit
/--
info: 'TopComb.HopfAssumptions.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.orbit

#check @TopComb.HopfAssumptions.exists_extension
/--
info: 'TopComb.HopfAssumptions.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_extension

#check @TopComb.HopfAssumptions.nonempty_gHomotopySet
/--
info: 'TopComb.HopfAssumptions.nonempty_gHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.nonempty_gHomotopySet

#check @TopComb.HopfAssumptions.exists_degree_eq_of_family
/--
info: 'TopComb.HopfAssumptions.exists_degree_eq_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_degree_eq_of_family

#check @TopComb.HopfAssumptions.exists_degree_eq
/--
info: 'TopComb.HopfAssumptions.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_degree_eq

#check @TopComb.HopfAssumptions.degree_modEq
/--
info: 'TopComb.HopfAssumptions.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_modEq

#check @TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn
/--
info: 'TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn

#check @TopComb.HopfAssumptions.exists_isGHomotopyOn
/--
info: 'TopComb.HopfAssumptions.exists_isGHomotopyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_isGHomotopyOn

#check @TopComb.HopfAssumptions.isGHomotopic_iff
/--
info: 'TopComb.HopfAssumptions.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_iff

#check @TopComb.HopfAssumptions.isGHomotopic_of_hopfSupport_eq_empty
/--
info: 'TopComb.HopfAssumptions.isGHomotopic_of_hopfSupport_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_of_hopfSupport_eq_empty

#check @TopComb.exists_descend
/--
info: 'TopComb.exists_descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_descend

#check @TopComb.Fundamental.isIso_skeletonBasePairToComplex
/--
info: 'TopComb.Fundamental.isIso_skeletonBasePairToComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.isIso_skeletonBasePairToComplex

#check @TopComb.Fundamental.injective_basePair_to_skeletonPair
/--
info: 'TopComb.Fundamental.injective_basePair_to_skeletonPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.injective_basePair_to_skeletonPair

#check @TopComb.Fundamental.range_eq_ker_cellularDifferential
/--
info: 'TopComb.Fundamental.range_eq_ker_cellularDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.range_eq_ker_cellularDifferential

#check @TopComb.Fundamental.onSkeletonHom
/--
info: 'TopComb.Fundamental.onSkeletonHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeletonHom

#check @TopComb.Fundamental.onSkeletonHom_eq_zero_iff
/--
info: 'TopComb.Fundamental.onSkeletonHom_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeletonHom_eq_zero_iff

#check @TopComb.Fundamental.singularKronecker_onSkeleton
/--
info: 'TopComb.Fundamental.singularKronecker_onSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.singularKronecker_onSkeleton

#check @TopComb.Fundamental.nonempty_coefficientEquiv
/--
info: 'TopComb.Fundamental.nonempty_coefficientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.nonempty_coefficientEquiv

#check @TopComb.RelGCWComplex.cellularChains_d_comp_eq_zero
/--
info: 'TopComb.RelGCWComplex.cellularChains_d_comp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularChains_d_comp_eq_zero

#check @TopComb.RelGCWComplex.topClass
/--
info: 'TopComb.RelGCWComplex.topClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topClass

#check @TopComb.RelGCWComplex.topClass_surjective
/--
info: 'TopComb.RelGCWComplex.topClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topClass_surjective

#check @TopComb.RelGCWComplex.topClass_eq_zero_iff
/--
info: 'TopComb.RelGCWComplex.topClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topClass_eq_zero_iff

#check @TopComb.RelGCWComplex.exists_topForget
/--
info: 'TopComb.RelGCWComplex.exists_topForget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_topForget

#check @TopComb.RelGCWComplex.topForget
/--
info: 'TopComb.RelGCWComplex.topForget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topForget

#check @TopComb.RelGCWComplex.topForget_topClass
/--
info: 'TopComb.RelGCWComplex.topForget_topClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topForget_topClass

#check @TopComb.RelGCWComplex.topForget_eq_cellularComparison
/--
info: 'TopComb.RelGCWComplex.topForget_eq_cellularComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topForget_eq_cellularComparison

#check @TopComb.RelGCWComplex.exists_topNorm
/--
info: 'TopComb.RelGCWComplex.exists_topNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_topNorm

#check @TopComb.RelGCWComplex.topNorm
/--
info: 'TopComb.RelGCWComplex.topNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topNorm

#check @TopComb.RelGCWComplex.topNorm_onSkeletonHom
/--
info: 'TopComb.RelGCWComplex.topNorm_onSkeletonHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topNorm_onSkeletonHom

#check @TopComb.RelGCWComplex.topNorm_surjective
/--
info: 'TopComb.RelGCWComplex.topNorm_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topNorm_surjective

#check @TopComb.RelGCWComplex.topNorm_topForget
/--
info: 'TopComb.RelGCWComplex.topNorm_topForget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.topNorm_topForget

#check @TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_subset
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_subset

#check @TopComb.TopDegreePair
/--
info: 'TopComb.TopDegreePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair

#check @TopComb.TopDegreePair.dim_le
/--
info: 'TopComb.TopDegreePair.dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.dim_le

#check @TopComb.TopDegreePair.free
/--
info: 'TopComb.TopDegreePair.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.free

#check @TopComb.TopDegreePair.orientation
/--
info: 'TopComb.TopDegreePair.orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.orientation

#check @TopComb.TopDegreePair.coefficient
/--
info: 'TopComb.TopDegreePair.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.coefficient

#check @TopComb.TopDegreePair.sign_eq
/--
info: 'TopComb.TopDegreePair.sign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.sign_eq

#check @TopComb.TopDegreePair.isEmpty_cell
/--
info: 'TopComb.TopDegreePair.isEmpty_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.isEmpty_cell

#check @TopComb.TopDegreePair.sameSigns
/--
info: 'TopComb.TopDegreePair.sameSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.sameSigns

#check @TopComb.TopDegreePair.restriction
/--
info: 'TopComb.TopDegreePair.restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.restriction

#check @TopComb.TopDegreePair.toAbsolute
/--
info: 'TopComb.TopDegreePair.toAbsolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.toAbsolute

#check @TopComb.TopDegreePair.absolute
/--
info: 'TopComb.TopDegreePair.absolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.absolute

#check @TopComb.TopDegreePair.restriction_absolute
/--
info: 'TopComb.TopDegreePair.restriction_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.restriction_absolute

#check @TopComb.TopDegreePair.range_absolute
/--
info: 'TopComb.TopDegreePair.range_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.range_absolute

#check @TopComb.TopDegreePair.absolute_injective
/--
info: 'TopComb.TopDegreePair.absolute_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.absolute_injective

#check @TopComb.TopDegreePair.nonempty_equiv
/--
info: 'TopComb.TopDegreePair.nonempty_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.nonempty_equiv

#check @TopComb.TopDegreePair.toAbsolute_bijective
/--
info: 'TopComb.TopDegreePair.toAbsolute_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.toAbsolute_bijective

#check @TopComb.TopDegreePair.exists_boundary_of_comp_eq_zero
/--
info: 'TopComb.TopDegreePair.exists_boundary_of_comp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopDegreePair.exists_boundary_of_comp_eq_zero

#check @TopComb.mapDegree_congr
/--
info: 'TopComb.mapDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_congr

#check @TopComb.smul_mem_fixedPoints_conj
/--
info: 'TopComb.smul_mem_fixedPoints_conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_fixedPoints_conj

#check @TopComb.inv_smul_mem_fixedPoints
/--
info: 'TopComb.inv_smul_mem_fixedPoints' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_smul_mem_fixedPoints

#check @TopComb.conjHomeomorph
/--
info: 'TopComb.conjHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjHomeomorph

#check @TopComb.conj_mem_hopfSupport
/--
info: 'TopComb.conj_mem_hopfSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_hopfSupport

#check @TopComb.HopfOrientation.exists_transport
/--
info: 'TopComb.HopfOrientation.exists_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.exists_transport

#check @TopComb.HopfOrientation.exists_invariant
/--
info: 'TopComb.HopfOrientation.exists_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.exists_invariant

#check @TopComb.singularCohomologyMap_eq_zero_of_const
/--
info: 'TopComb.singularCohomologyMap_eq_zero_of_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_eq_zero_of_const

#check @TopComb.integralPullback_eq_add
/--
info: 'TopComb.integralPullback_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_eq_add

#check @TopComb.mapDegree_eq_add
/--
info: 'TopComb.mapDegree_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_eq_add

#check @TopComb.vanishingOn
/--
info: 'TopComb.vanishingOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishingOn

#check @TopComb.index_eq_prod_of_triangular
/--
info: 'TopComb.index_eq_prod_of_triangular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.index_eq_prod_of_triangular

#check @TopComb.PointedGMap.toGMap
/--
info: 'TopComb.PointedGMap.toGMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGMap.toGMap

#check @TopComb.GMap.toPointed
/--
info: 'TopComb.GMap.toPointed' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.toPointed

#check @TopComb.IsPointedGHomotopic.isGHomotopic
/--
info: 'TopComb.IsPointedGHomotopic.isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPointedGHomotopic.isGHomotopic

#check @TopComb.IsPointedGHomotopic.comp_left
/--
info: 'TopComb.IsPointedGHomotopic.comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPointedGHomotopic.comp_left

#check @TopComb.IsPointedGHomotopic.comp_right
/--
info: 'TopComb.IsPointedGHomotopic.comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPointedGHomotopic.comp_right

#check @TopComb.PointedGHomotopySet.mk_surjective
/--
info: 'TopComb.PointedGHomotopySet.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGHomotopySet.mk_surjective

#check @TopComb.PointedGHomotopySet.mk_eq_mk_iff
/--
info: 'TopComb.PointedGHomotopySet.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGHomotopySet.mk_eq_mk_iff

#check @TopComb.PointedGHomotopySet.forget
/--
info: 'TopComb.PointedGHomotopySet.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGHomotopySet.forget

#check @TopComb.exists_pointed_of_isGCofibration
/--
info: 'TopComb.exists_pointed_of_isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pointed_of_isGCofibration

#check @TopComb.IsGHomotopic.isPointedGHomotopic
/--
info: 'TopComb.IsGHomotopic.isPointedGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopic.isPointedGHomotopic

#check @TopComb.PointedGHomotopySet.bijective_forget
/--
info: 'TopComb.PointedGHomotopySet.bijective_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGHomotopySet.bijective_forget

#check @TopComb.whisker
/--
info: 'TopComb.whisker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.whisker

#check @TopComb.exists_collapsing_map
/--
info: 'TopComb.exists_collapsing_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collapsing_map

#check @TopComb.rampUp
/--
info: 'TopComb.rampUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampUp

#check @TopComb.rampDown
/--
info: 'TopComb.rampDown' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampDown

#check @TopComb.rampUp_zero
/--
info: 'TopComb.rampUp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampUp_zero

#check @TopComb.rampUp_eq_one
/--
info: 'TopComb.rampUp_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampUp_eq_one

#check @TopComb.rampDown_eq_zero
/--
info: 'TopComb.rampDown_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampDown_eq_zero

#check @TopComb.rampDown_one
/--
info: 'TopComb.rampDown_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampDown_one

#check @TopComb.convexI
/--
info: 'TopComb.convexI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexI

#check @TopComb.convexI_zero
/--
info: 'TopComb.convexI_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexI_zero

#check @TopComb.convexI_one
/--
info: 'TopComb.convexI_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexI_one

#check @TopComb.convexI_self
/--
info: 'TopComb.convexI_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexI_self

#check @TopComb.suspensionBase
/--
info: 'TopComb.suspensionBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionBase

#check @TopComb.GSuspension
/--
info: 'TopComb.GSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension

#check @TopComb.GSuspension.q
/--
info: 'TopComb.GSuspension.q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q

#check @TopComb.GSuspension.pt
/--
info: 'TopComb.GSuspension.pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.pt

#check @TopComb.GSuspension.q_eq_pt_iff
/--
info: 'TopComb.GSuspension.q_eq_pt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_eq_pt_iff

#check @TopComb.GSuspension.q_zero
/--
info: 'TopComb.GSuspension.q_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_zero

#check @TopComb.GSuspension.q_one
/--
info: 'TopComb.GSuspension.q_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_one

#check @TopComb.GSuspension.q_base
/--
info: 'TopComb.GSuspension.q_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_base

#check @TopComb.GSuspension.q_of_mem
/--
info: 'TopComb.GSuspension.q_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_of_mem

#check @TopComb.GSuspension.smul_q
/--
info: 'TopComb.GSuspension.smul_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.smul_q

#check @TopComb.GSuspension.smul_pt
/--
info: 'TopComb.GSuspension.smul_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.smul_pt

#check @TopComb.GSuspension.exists_q
/--
info: 'TopComb.GSuspension.exists_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.exists_q

#check @TopComb.GSuspension.continuous_q
/--
info: 'TopComb.GSuspension.continuous_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.continuous_q

#check @TopComb.GSuspension.continuous_q_comp
/--
info: 'TopComb.GSuspension.continuous_q_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.continuous_q_comp

#check @TopComb.GSuspension.isClosed_iff
/--
info: 'TopComb.GSuspension.isClosed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isClosed_iff

#check @TopComb.GSuspension.continuous_iff
/--
info: 'TopComb.GSuspension.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.continuous_iff

#check @TopComb.GSuspension.continuous_prod_iff
/--
info: 'TopComb.GSuspension.continuous_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.continuous_prod_iff

#check @TopComb.GSuspension.isClosed_suspensionBase
/--
info: 'TopComb.GSuspension.isClosed_suspensionBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isClosed_suspensionBase

#check @TopComb.GSuspension.liftFun
/--
info: 'TopComb.GSuspension.liftFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.liftFun

#check @TopComb.GSuspension.liftFun_q
/--
info: 'TopComb.GSuspension.liftFun_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.liftFun_q

#check @TopComb.GSuspension.liftFun_pt
/--
info: 'TopComb.GSuspension.liftFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.liftFun_pt

#check @TopComb.GSuspension.lift
/--
info: 'TopComb.GSuspension.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.lift

#check @TopComb.GSuspension.lift₂
/--
info: 'TopComb.GSuspension.lift₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.lift₂

#check @TopComb.GSuspension.isPointedGHomotopic_of_lift
/--
info: 'TopComb.GSuspension.isPointedGHomotopic_of_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isPointedGHomotopic_of_lift

#check @TopComb.GSuspension.reparam
/--
info: 'TopComb.GSuspension.reparam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.reparam

#check @TopComb.GSuspension.reparam_q
/--
info: 'TopComb.GSuspension.reparam_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.reparam_q

#check @TopComb.GSuspension.reparam_pt
/--
info: 'TopComb.GSuspension.reparam_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.reparam_pt

#check @TopComb.GSuspension.isPointedGHomotopic_reparam
/--
info: 'TopComb.GSuspension.isPointedGHomotopic_reparam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isPointedGHomotopic_reparam

#check @TopComb.GSuspension.continuous_glue
/--
info: 'TopComb.GSuspension.continuous_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.continuous_glue

#check @TopComb.GSuspension.add
/--
info: 'TopComb.GSuspension.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.add

#check @TopComb.GSuspension.add_of_le
/--
info: 'TopComb.GSuspension.add_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.add_of_le

#check @TopComb.GSuspension.add_of_not_le
/--
info: 'TopComb.GSuspension.add_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.add_of_not_le

#check @TopComb.GSuspension.isPointedGHomotopic_add
/--
info: 'TopComb.GSuspension.isPointedGHomotopic_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isPointedGHomotopic_add

#check @TopComb.GSuspension.neg
/--
info: 'TopComb.GSuspension.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.neg

#check @TopComb.GSuspension.isPointedGHomotopic_neg
/--
info: 'TopComb.GSuspension.isPointedGHomotopic_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isPointedGHomotopic_neg

#check @TopComb.GSuspension.zero
/--
info: 'TopComb.GSuspension.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.zero

#check @TopComb.GSuspension.isPointedGHomotopic_add_neg
/--
info: 'TopComb.GSuspension.isPointedGHomotopic_add_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isPointedGHomotopic_add_neg

#check @TopComb.GSuspension.instAddPointedGHomotopySetPt
/--
info: 'TopComb.GSuspension.instAddPointedGHomotopySetPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.instAddPointedGHomotopySetPt

#check @TopComb.GSuspension.instNegPointedGHomotopySetPt
/--
info: 'TopComb.GSuspension.instNegPointedGHomotopySetPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.instNegPointedGHomotopySetPt

#check @TopComb.GSuspension.mk_add
/--
info: 'TopComb.GSuspension.mk_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.mk_add

#check @TopComb.GSuspension.mk_neg
/--
info: 'TopComb.GSuspension.mk_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.mk_neg

#check @TopComb.GSuspension.map
/--
info: 'TopComb.GSuspension.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.map

#check @TopComb.GSuspension.map_q
/--
info: 'TopComb.GSuspension.map_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.map_q

#check @TopComb.GSuspension.isClosedEmbedding_map
/--
info: 'TopComb.GSuspension.isClosedEmbedding_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isClosedEmbedding_map

#check @TopComb.GSuspension.restrict
/--
info: 'TopComb.GSuspension.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.restrict

#check @TopComb.GSuspension.restrict_add
/--
info: 'TopComb.GSuspension.restrict_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.restrict_add

#check @TopComb.GSuspension.restrict_neg
/--
info: 'TopComb.GSuspension.restrict_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.restrict_neg

#check @TopComb.GSuspension.q_injOn
/--
info: 'TopComb.GSuspension.q_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_injOn

#check @TopComb.GSuspension.isOpen_image_q
/--
info: 'TopComb.GSuspension.isOpen_image_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isOpen_image_q

#check @TopComb.GSuspension.separated_of_isOpen
/--
info: 'TopComb.GSuspension.separated_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.separated_of_isOpen

#check @TopComb.GSuspension.relComplex
/--
info: 'TopComb.GSuspension.relComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.relComplex

#check @TopComb.GSuspension.complex
/--
info: 'TopComb.GSuspension.complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.complex

#check @TopComb.GSuspension.isGCofibration
/--
info: 'TopComb.GSuspension.isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isGCofibration

#check @TopComb.IsGHomotopic.mapDegree_fixed_eq
/--
info: 'TopComb.IsGHomotopic.mapDegree_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopic.mapDegree_fixed_eq

#check @TopComb.GSuspension.mapDegree_zero
/--
info: 'TopComb.GSuspension.mapDegree_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.mapDegree_zero

#check @TopComb.GSuspension.mapDegree_add
/--
info: 'TopComb.GSuspension.mapDegree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.mapDegree_add

#check @TopComb.GSuspension.mapDegree_neg
/--
info: 'TopComb.GSuspension.mapDegree_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.mapDegree_neg

#check @TopComb.card_mapConjSubgroup
/--
info: 'TopComb.card_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_mapConjSubgroup

#check @TopComb.card_lt_of_lt
/--
info: 'TopComb.card_lt_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_lt_of_lt

#check @TopComb.HopfOrientation.degree_eq_of_conj
/--
info: 'TopComb.HopfOrientation.degree_eq_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degree_eq_of_conj

#check @TopComb.HopfRepresentatives
/--
info: 'TopComb.HopfRepresentatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfRepresentatives

#check @TopComb.HopfRepresentatives.subset
/--
info: 'TopComb.HopfRepresentatives.subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfRepresentatives.subset

#check @TopComb.HopfRepresentatives.exists_conj
/--
info: 'TopComb.HopfRepresentatives.exists_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfRepresentatives.exists_conj

#check @TopComb.HopfRepresentatives.eq_of_conj
/--
info: 'TopComb.HopfRepresentatives.eq_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfRepresentatives.eq_of_conj

#check @TopComb.exists_hopfRepresentatives
/--
info: 'TopComb.exists_hopfRepresentatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hopfRepresentatives

#check @TopComb.SuspensionHopf
/--
info: 'TopComb.SuspensionHopf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf

#check @TopComb.SuspensionHopf.assumptions
/--
info: 'TopComb.SuspensionHopf.assumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.assumptions

#check @TopComb.SuspensionHopf.orientation
/--
info: 'TopComb.SuspensionHopf.orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.orientation

#check @TopComb.SuspensionHopf.dim_conj
/--
info: 'TopComb.SuspensionHopf.dim_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.dim_conj

#check @TopComb.SuspensionHopf.dim_above
/--
info: 'TopComb.SuspensionHopf.dim_above' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.dim_above

#check @TopComb.SuspensionHopf.dim_ne_one
/--
info: 'TopComb.SuspensionHopf.dim_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.dim_ne_one

#check @TopComb.SuspensionHopf.base_fixed
/--
info: 'TopComb.SuspensionHopf.base_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.base_fixed

#check @TopComb.SuspensionHopf.simplyConnected
/--
info: 'TopComb.SuspensionHopf.simplyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.simplyConnected

#check @TopComb.SuspensionHopf.representatives
/--
info: 'TopComb.SuspensionHopf.representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.representatives

#check @TopComb.SuspensionHopf.degreeVector
/--
info: 'TopComb.SuspensionHopf.degreeVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeVector

#check @TopComb.SuspensionHopf.isGHomotopic_iff
/--
info: 'TopComb.SuspensionHopf.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.isGHomotopic_iff

#check @TopComb.SuspensionHopf.isPointedGHomotopic_iff
/--
info: 'TopComb.SuspensionHopf.isPointedGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.isPointedGHomotopic_iff

#check @TopComb.SuspensionHopf.degreeVector_add
/--
info: 'TopComb.SuspensionHopf.degreeVector_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeVector_add

#check @TopComb.SuspensionHopf.degreeVector_neg
/--
info: 'TopComb.SuspensionHopf.degreeVector_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeVector_neg

#check @TopComb.SuspensionHopf.degreeVector_zero
/--
info: 'TopComb.SuspensionHopf.degreeVector_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeVector_zero

#check @TopComb.SuspensionHopf.classDegree
/--
info: 'TopComb.SuspensionHopf.classDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.classDegree

#check @TopComb.SuspensionHopf.classDegree_mk
/--
info: 'TopComb.SuspensionHopf.classDegree_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.classDegree_mk

#check @TopComb.SuspensionHopf.classDegree_injective
/--
info: 'TopComb.SuspensionHopf.classDegree_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.classDegree_injective

#check @TopComb.SuspensionHopf.classDegree_add
/--
info: 'TopComb.SuspensionHopf.classDegree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.classDegree_add

#check @TopComb.SuspensionHopf.addCommGroup
/--
info: 'TopComb.SuspensionHopf.addCommGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.addCommGroup

#check @TopComb.SuspensionHopf.degreeHom
/--
info: 'TopComb.SuspensionHopf.degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeHom

#check @TopComb.SuspensionHopf.degreeSubgroup
/--
info: 'TopComb.SuspensionHopf.degreeSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degreeSubgroup

#check @TopComb.SuspensionHopf.dvd_degreeVector
/--
info: 'TopComb.SuspensionHopf.dvd_degreeVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.dvd_degreeVector

#check @TopComb.SuspensionHopf.exists_degreeVector_eq
/--
info: 'TopComb.SuspensionHopf.exists_degreeVector_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_degreeVector_eq

#check @TopComb.SuspensionHopf.index_degreeSubgroup
/--
info: 'TopComb.SuspensionHopf.index_degreeSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.index_degreeSubgroup

#check @TopComb.SuspensionHopf.range_degreeHom
/--
info: 'TopComb.SuspensionHopf.range_degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.range_degreeHom

#check @TopComb.exists_extend_of_isEmbedding
/--
info: 'TopComb.exists_extend_of_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend_of_isEmbedding

#check @TopComb.singularSubspace
/--
info: 'TopComb.singularSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSubspace

#check @TopComb.singularPt
/--
info: 'TopComb.singularPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPt

#check @TopComb.smul_singularPt
/--
info: 'TopComb.smul_singularPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_singularPt

#check @TopComb.singularIncl
/--
info: 'TopComb.singularIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularIncl

#check @TopComb.isClosed_singularSubspace
/--
info: 'TopComb.isClosed_singularSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_singularSubspace

#check @TopComb.singularMap
/--
info: 'TopComb.singularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularMap

#check @TopComb.isClosedEmbedding_singularMap
/--
info: 'TopComb.isClosedEmbedding_singularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_singularMap

#check @TopComb.range_singularMap
/--
info: 'TopComb.range_singularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_singularMap

#check @TopComb.isClosedFamily_ne_bot
/--
info: 'TopComb.isClosedFamily_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedFamily_ne_bot

#check @TopComb.card_normalizerQuotient_bot
/--
info: 'TopComb.card_normalizerQuotient_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_normalizerQuotient_bot

#check @TopComb.SuspensionHopf.restrictMap
/--
info: 'TopComb.SuspensionHopf.restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.restrictMap

#check @TopComb.SuspensionHopf.restrict
/--
info: 'TopComb.SuspensionHopf.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.restrict

#check @TopComb.SuspensionHopf.restrict_add
/--
info: 'TopComb.SuspensionHopf.restrict_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.restrict_add

#check @TopComb.SuspensionHopf.exists_extension
/--
info: 'TopComb.SuspensionHopf.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_extension

#check @TopComb.SuspensionHopf.surjective_restrict
/--
info: 'TopComb.SuspensionHopf.surjective_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.surjective_restrict

#check @TopComb.SuspensionHopf.singularAddCommGroup
/--
info: 'TopComb.SuspensionHopf.singularAddCommGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.singularAddCommGroup

#check @TopComb.SuspensionHopf.exists_isGHomotopyOn_of_restrict
/--
info: 'TopComb.SuspensionHopf.exists_isGHomotopyOn_of_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_isGHomotopyOn_of_restrict

#check @TopComb.SuspensionHopf.degree
/--
info: 'TopComb.SuspensionHopf.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degree

#check @TopComb.SuspensionHopf.degree_mk
/--
info: 'TopComb.SuspensionHopf.degree_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degree_mk

#check @TopComb.SuspensionHopf.degree_add
/--
info: 'TopComb.SuspensionHopf.degree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degree_add

#check @TopComb.SuspensionHopf.degree_modEq_of_restrict
/--
info: 'TopComb.SuspensionHopf.degree_modEq_of_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.degree_modEq_of_restrict

#check @TopComb.SuspensionHopf.eq_of_restrict_eq
/--
info: 'TopComb.SuspensionHopf.eq_of_restrict_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.eq_of_restrict_eq

#check @TopComb.SuspensionHopf.exists_degree_eq
/--
info: 'TopComb.SuspensionHopf.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_degree_eq

#check @TopComb.SuspensionHopf.exists_degree_pullback
/--
info: 'TopComb.SuspensionHopf.exists_degree_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_degree_pullback
