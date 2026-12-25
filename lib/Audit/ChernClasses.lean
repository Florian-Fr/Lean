module

import TopComb.ChernClasses.Bundles
import TopComb.ChernClasses.Classes
import TopComb.ChernClasses.CoefficientRings
import TopComb.ChernClasses.CompletionClass
import TopComb.ChernClasses.Complexification
import TopComb.ChernClasses.Conjugate
import TopComb.ChernClasses.EvenCohomology
import TopComb.ChernClasses.EvenSpheres
import TopComb.ChernClasses.FrameSpaces
import TopComb.ChernClasses.Frames
import TopComb.ChernClasses.Generator
import TopComb.ChernClasses.KTheoryBundles
import TopComb.ChernClasses.LerayHirschRing
import TopComb.ChernClasses.LineBundles
import TopComb.ChernClasses.MultiplicativeClasses
import TopComb.ChernClasses.OrbitClasses
import TopComb.ChernClasses.PowerSums
import TopComb.ChernClasses.Projective
import TopComb.ChernClasses.ProjectiveFrames
import TopComb.ChernClasses.ThomClass
import TopComb.ChernClasses.ThomOrientation
import TopComb.ChernClasses.ThomPair
import TopComb.ChernClasses.ThomProduct
import TopComb.ChernClasses.Twist
import TopComb.ChernClasses.Whitney

/-! # Axiom audit of the library: Chern classes of complex vector bundles

Prints the statements on Chern classes and Thom classes of complex vector bundles used for Section
VI.9 of Bredon's *Introduction to Compact Transformation Groups* and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ChernClasses.lean`. -/

#check TopComb.ComplexProjectionBundle.mem_fiber
/-- info: 'TopComb.ComplexProjectionBundle.mem_fiber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mem_fiber

#check TopComb.ComplexProjectionBundle.pr_mem
/-- info: 'TopComb.ComplexProjectionBundle.pr_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pr_mem

#check TopComb.ComplexProjectionBundle.isIdempotentElem
/-- info: 'TopComb.ComplexProjectionBundle.isIdempotentElem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isIdempotentElem

#check TopComb.ComplexProjectionBundle.ext_fiber
/-- info: 'TopComb.ComplexProjectionBundle.ext_fiber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.ext_fiber

#check TopComb.ComplexProjectionBundle.isLocallyConstant_rank
/-- info: 'TopComb.ComplexProjectionBundle.isLocallyConstant_rank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isLocallyConstant_rank

#check TopComb.ComplexProjectionBundle.exists_hasRank
/-- info: 'TopComb.ComplexProjectionBundle.exists_hasRank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_hasRank

#check TopComb.ComplexProjectionBundle.HasRank.le_finrank
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.le_finrank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.le_finrank

#check TopComb.ComplexProjectionBundle.HasRank.sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.sum

#check TopComb.ComplexProjectionBundle.factorsThrough_pr
/-- info: 'TopComb.ComplexProjectionBundle.factorsThrough_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.factorsThrough_pr

#check TopComb.ComplexProjectionBundle.lift_pr
/-- info: 'TopComb.ComplexProjectionBundle.lift_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.lift_pr

#check TopComb.ComplexProjectionBundle.val_eval₂_evenTaut
/-- info: 'TopComb.ComplexProjectionBundle.val_eval₂_evenTaut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.val_eval₂_evenTaut

#check TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_eval
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_eval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_eval

#check TopComb.ComplexProjectionBundle.HasRank.exists_relation
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_relation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_relation

#check TopComb.ComplexProjectionBundle.HasRank.eval_chernPoly
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eval_chernPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eval_chernPoly

#check TopComb.ComplexProjectionBundle.HasRank.eq_chernPoly
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eq_chernPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eq_chernPoly

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_zero

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_of_lt
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_of_lt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_of_lt

#check TopComb.ComplexProjectionBundle.HasRank.coeff_chernPoly
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_chernPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_chernPoly

#check TopComb.ComplexProjectionBundle.HasRank.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernPoly_eq

#check TopComb.ComplexProjectionBundle.HasRank.totalChern_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.totalChern_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.totalChern_eq

#check TopComb.ComplexProjectionBundle.HasRank.sum_chernClass_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.sum_chernClass_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.sum_chernClass_eq_zero

#check TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq

#check TopComb.ComplexProjectionBundle.FiberMap.chernClass_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.chernClass_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.chernClass_eq

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_pullback
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_pullback

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_of_trivialization
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_of_trivialization'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_of_trivialization

#check TopComb.ComplexProjectionBundle.chernClass_trivial
/-- info: 'TopComb.ComplexProjectionBundle.chernClass_trivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernClass_trivial

#check TopComb.ComplexProjectionBundle.chernPoly_trivial
/-- info: 'TopComb.ComplexProjectionBundle.chernPoly_trivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernPoly_trivial

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_one_of_line
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_one_of_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_one_of_line

#check TopComb.SimplexCochains.Represents.of_isCoboundary
/-- info: 'TopComb.SimplexCochains.Represents.of_isCoboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.Represents.of_isCoboundary

#check TopComb.SimplexCochains.Represents.unique
/-- info: 'TopComb.SimplexCochains.Represents.unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.Represents.unique

#check TopComb.SimplexCochains.Represents.isCoboundary_sub
/-- info: 'TopComb.SimplexCochains.Represents.isCoboundary_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.Represents.isCoboundary_sub

#check TopComb.represents_changeRing
/-- info: 'TopComb.represents_changeRing'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.represents_changeRing

#check TopComb.changeRing_smul
/-- info: 'TopComb.changeRing_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_smul

#check TopComb.changeRing_changeRing
/-- info: 'TopComb.changeRing_changeRing'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_changeRing

#check TopComb.changeRing_cohomologyMap
/-- info: 'TopComb.changeRing_cohomologyMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_cohomologyMap

#check TopComb.changeRing_cohomologyCup
/-- info: 'TopComb.changeRing_cohomologyCup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_cohomologyCup

#check TopComb.represents_cohomologyOne
/-- info: 'TopComb.represents_cohomologyOne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.represents_cohomologyOne

#check TopComb.changeRing_cohomologyOne
/-- info: 'TopComb.changeRing_cohomologyOne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_cohomologyOne

#check TopComb.injective_forget_of_surjective
/-- info: 'TopComb.injective_forget_of_surjective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_forget_of_surjective

#check TopComb.exists_forget_of_map_eq_zero
/-- info: 'TopComb.exists_forget_of_map_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forget_of_map_eq_zero

#check TopComb.ComplexProjectionBundle.infinityMap_completionRestrict
/-- info: 'TopComb.ComplexProjectionBundle.infinityMap_completionRestrict'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.infinityMap_completionRestrict

#check TopComb.ComplexProjectionBundle.restrict_sum
/-- info: 'TopComb.ComplexProjectionBundle.restrict_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.restrict_sum

#check TopComb.ComplexProjectionBundle.HasRank.surjective_restrict
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.surjective_restrict'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.surjective_restrict

#check TopComb.ComplexProjectionBundle.HasRank.injective_forget_completionPair
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.injective_forget_completionPair'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.injective_forget_completionPair

#check TopComb.ComplexProjectionBundle.exists_forget_eq
/-- info: 'TopComb.ComplexProjectionBundle.exists_forget_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_forget_eq

#check TopComb.ComplexProjectionBundle.HasRank.completionTheta_homogeneous
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.completionTheta_homogeneous'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.completionTheta_homogeneous

#check TopComb.ComplexProjectionBundle.HasRank.val_completionTheta
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.val_completionTheta'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.val_completionTheta

#check TopComb.ComplexProjectionBundle.HasRank.restrict_completionTheta
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.restrict_completionTheta'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.restrict_completionTheta

#check TopComb.ComplexProjectionBundle.HasRank.mul_completionTheta
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.mul_completionTheta'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.mul_completionTheta

#check TopComb.ComplexProjectionBundle.HasRank.bijective_smul_completionClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_smul_completionClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_smul_completionClass

#check TopComb.Complexify.ext_parts
/-- info: 'TopComb.Complexify.ext_parts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Complexify.ext_parts

#check TopComb.Complexify.inner_eq
/-- info: 'TopComb.Complexify.inner_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Complexify.inner_eq

#check TopComb.ProjectionBundle.mem_fiber_complexify
/-- info: 'TopComb.ProjectionBundle.mem_fiber_complexify'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.mem_fiber_complexify

#check TopComb.ProjectionBundle.complexify_pullback
/-- info: 'TopComb.ProjectionBundle.complexify_pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.complexify_pullback

#check TopComb.ProjectionBundle.HasRank.complexify
/-- info: 'TopComb.ProjectionBundle.HasRank.complexify'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.complexify

#check TopComb.ProjectionBundle.HasRank.two_smul_chernClass_complexify
/-- info: 'TopComb.ProjectionBundle.HasRank.two_smul_chernClass_complexify'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.two_smul_chernClass_complexify

#check TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq_zero

#check TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq
/-- info: 'TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.chernClass_complexify_eq

#check TopComb.IsMonicOfRank.comp_neg_X
/-- info: 'TopComb.IsMonicOfRank.comp_neg_X'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMonicOfRank.comp_neg_X

#check TopComb.coeff_comp_neg_X
/-- info: 'TopComb.coeff_comp_neg_X'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_comp_neg_X

#check TopComb.ComplexProjectionBundle.Conjugation.cohomologyMap_projMap
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.cohomologyMap_projMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.cohomologyMap_projMap

#check TopComb.ComplexProjectionBundle.Conjugation.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.chernPoly_eq

#check TopComb.ComplexProjectionBundle.Conjugation.evenChern_eq
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.evenChern_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.evenChern_eq

#check TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq

#check TopComb.ComplexProjectionBundle.Conjugation.two_smul_chernClass
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.two_smul_chernClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.two_smul_chernClass

#check TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.chernClass_eq_zero

#check TopComb.ComplexProjectionBundle.inner_conjIsometry
/-- info: 'TopComb.ComplexProjectionBundle.inner_conjIsometry'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.inner_conjIsometry

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_conjugate
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_conjugate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_conjugate

#check TopComb.mul_homogeneous_apply
/-- info: 'TopComb.mul_homogeneous_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_homogeneous_apply

#check TopComb.cohomologyRing_ext
/-- info: 'TopComb.cohomologyRing_ext'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyRing_ext

#check TopComb.eq_cohomologyOf
/-- info: 'TopComb.eq_cohomologyOf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_cohomologyOf

#check TopComb.EvenCohomology.commute_val
/-- info: 'TopComb.EvenCohomology.commute_val'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvenCohomology.commute_val

#check TopComb.EvenCohomology.val_mul_apply
/-- info: 'TopComb.EvenCohomology.val_mul_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvenCohomology.val_mul_apply

#check TopComb.EvenCohomology.mul_apply
/-- info: 'TopComb.EvenCohomology.mul_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvenCohomology.mul_apply

#check TopComb.KTheory.exists_pull_eq_of_collapse
/-- info: 'TopComb.KTheory.exists_pull_eq_of_collapse'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_pull_eq_of_collapse

#check TopComb.KTheory.exists_line_pow
/-- info: 'TopComb.KTheory.exists_line_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_line_pow

#check TopComb.KTheory.evenClass_kPowerSum_sub_one_pow
/-- info: 'TopComb.KTheory.evenClass_kPowerSum_sub_one_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.evenClass_kPowerSum_sub_one_pow

#check TopComb.KTheory.hasRank_of_isLine
/-- info: 'TopComb.KTheory.hasRank_of_isLine'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasRank_of_isLine

#check TopComb.KTheory.smul_evenChern_cpLine_pow_ne_zero
/-- info: 'TopComb.KTheory.smul_evenChern_cpLine_pow_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.smul_evenChern_cpLine_pow_ne_zero

#check TopComb.KTheory.range_cpHyperplane
/-- info: 'TopComb.KTheory.range_cpHyperplane'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.range_cpHyperplane

#check TopComb.KTheory.connectedSpace_onePoint
/-- info: 'TopComb.KTheory.connectedSpace_onePoint'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.connectedSpace_onePoint

#check TopComb.KTheory.kPowerSum_sphereBottK_ne_zero
/-- info: 'TopComb.KTheory.kPowerSum_sphereBottK_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kPowerSum_sphereBottK_ne_zero

#check TopComb.KTheory.eq_zero_of_kPowerSum_eq_zero
/-- info: 'TopComb.KTheory.eq_zero_of_kPowerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_zero_of_kPowerSum_eq_zero

#check TopComb.ComplexProjectionBundle.stably_trivial_of_homeomorph
/-- info: 'TopComb.ComplexProjectionBundle.stably_trivial_of_homeomorph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.stably_trivial_of_homeomorph

#check TopComb.ComplexProjectionBundle.stably_trivial_of_powerSum_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.stably_trivial_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.stably_trivial_of_powerSum_eq_zero

#check TopComb.ComplexProjectionBundle.stably_trivial_of_sphere
/-- info: 'TopComb.ComplexProjectionBundle.stably_trivial_of_sphere'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.stably_trivial_of_sphere

#check TopComb.isSimplexDecomposition_of_embeddings
/-- info: 'TopComb.isSimplexDecomposition_of_embeddings'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplexDecomposition_of_embeddings

#check TopComb.FrameSpace.exists_lift
/-- info: 'TopComb.FrameSpace.exists_lift'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.exists_lift

#check TopComb.FrameSpace.exists_smul_eq
/-- info: 'TopComb.FrameSpace.exists_smul_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.exists_smul_eq

#check TopComb.FrameSpace.joined
/-- info: 'TopComb.FrameSpace.joined'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.joined

#check TopComb.FrameSpace.PairOver.exists_valueClass_chart_eq
/-- info: 'TopComb.FrameSpace.PairOver.exists_valueClass_chart_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.PairOver.exists_valueClass_chart_eq

#check TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch_of_pathConnected
/-- info: 'TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch_of_pathConnected'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch_of_pathConnected

#check TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch
/-- info: 'TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch

#check TopComb.ComplexProjectionBundle.HasRank.exists_frame
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_frame

#check TopComb.ComplexProjectionBundle.finite_spectrum_operator
/-- info: 'TopComb.ComplexProjectionBundle.finite_spectrum_operator'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.finite_spectrum_operator

#check TopComb.ComplexProjectionBundle.joined_one_units
/-- info: 'TopComb.ComplexProjectionBundle.joined_one_units'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.joined_one_units

#check TopComb.ComplexProjectionBundle.instPathConnectedSpaceFrameGroup
/-- info: 'TopComb.ComplexProjectionBundle.instPathConnectedSpaceFrameGroup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.instPathConnectedSpaceFrameGroup

#check TopComb.changeRing_chernGenerator
/-- info: 'TopComb.changeRing_chernGenerator'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_chernGenerator

#check TopComb.exists_smul_circleChern
/-- info: 'TopComb.exists_smul_circleChern'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_circleChern

#check TopComb.isCoboundary_of_isCocycle_circle
/-- info: 'TopComb.isCoboundary_of_isCocycle_circle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoboundary_of_isCocycle_circle

#check TopComb.chernGenerator_ne_zero
/-- info: 'TopComb.chernGenerator_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chernGenerator_ne_zero

#check TopComb.exists_unit_chernGenerator
/-- info: 'TopComb.exists_unit_chernGenerator'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unit_chernGenerator

#check TopComb.characterClass_comp
/-- info: 'TopComb.characterClass_comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterClass_comp

#check TopComb.characterClass_mul
/-- info: 'TopComb.characterClass_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterClass_mul

#check TopComb.characterClass_inv
/-- info: 'TopComb.characterClass_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterClass_inv

#check TopComb.characterClass_pow
/-- info: 'TopComb.characterClass_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterClass_pow

#check TopComb.KTheory.MvNEquiv.fiberMap
/-- info: 'TopComb.KTheory.MvNEquiv.fiberMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.MvNEquiv.fiberMap

#check TopComb.KTheory.Proj.finrank_fiber_toBundle
/-- info: 'TopComb.KTheory.Proj.finrank_fiber_toBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.finrank_fiber_toBundle

#check TopComb.ComplexProjectionBundle.HasRank.powerSum_congr
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.powerSum_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.powerSum_congr

#check TopComb.KTheory.kPowerSum_toK
/-- info: 'TopComb.KTheory.kPowerSum_toK'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kPowerSum_toK

#check TopComb.KTheory.kPowerSum_pull
/-- info: 'TopComb.KTheory.kPowerSum_pull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kPowerSum_pull

#check TopComb.KTheory.kPowerSum_natCast
/-- info: 'TopComb.KTheory.kPowerSum_natCast'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kPowerSum_natCast

#check TopComb.ComplexProjectionBundle.matrixOp_toMatrix
/-- info: 'TopComb.ComplexProjectionBundle.matrixOp_toMatrix'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.matrixOp_toMatrix

#check TopComb.ComplexProjectionBundle.exists_stable_trivialization
/-- info: 'TopComb.ComplexProjectionBundle.exists_stable_trivialization'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_stable_trivialization

#check TopComb.bijective_pairClassSum
/-- info: 'TopComb.bijective_pairClassSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairClassSum

#check TopComb.forget_pairClassSum
/-- info: 'TopComb.forget_pairClassSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forget_pairClassSum

#check TopComb.FrameSpace.PairOver.bijective_pairClassSum
/-- info: 'TopComb.FrameSpace.PairOver.bijective_pairClassSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.PairOver.bijective_pairClassSum

#check TopComb.FrameSpace.PairOver.bijective_classSum
/-- info: 'TopComb.FrameSpace.PairOver.bijective_classSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameSpace.PairOver.bijective_classSum

#check TopComb.ComplexProjectionBundle.chernClass_orbitLine
/-- info: 'TopComb.ComplexProjectionBundle.chernClass_orbitLine'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernClass_orbitLine

#check TopComb.ComplexProjectionBundle.chernClass_orbitLine_inv
/-- info: 'TopComb.ComplexProjectionBundle.chernClass_orbitLine_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernClass_orbitLine_inv

#check TopComb.ComplexProjectionBundle.isOrbitMap_orbitLineMap
/-- info: 'TopComb.ComplexProjectionBundle.isOrbitMap_orbitLineMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isOrbitMap_orbitLineMap

#check TopComb.ComplexProjectionBundle.isOrbitMap_sphereLine
/-- info: 'TopComb.ComplexProjectionBundle.isOrbitMap_sphereLine'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isOrbitMap_sphereLine

#check TopComb.ComplexProjectionBundle.chernClass_sphereLine
/-- info: 'TopComb.ComplexProjectionBundle.chernClass_sphereLine'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernClass_sphereLine

#check TopComb.ComplexProjectionBundle.chernClass_tautLine
/-- info: 'TopComb.ComplexProjectionBundle.chernClass_tautLine'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.chernClass_tautLine

#check TopComb.ComplexProjectionBundle.HasRank.classSeries_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.classSeries_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.classSeries_sum

#check TopComb.ComplexProjectionBundle.HasRank.classSeries_mul
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.classSeries_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.classSeries_mul

#check TopComb.ComplexProjectionBundle.FiberMap.classSeries_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.classSeries_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.classSeries_eq

#check TopComb.ComplexProjectionBundle.FiberMap.multClass_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.multClass_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.multClass_eq

#check TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_line
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_line

#check TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_one_add_X
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_one_add_X'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_one_add_X

#check TopComb.ComplexProjectionBundle.HasRank.evenClass_multClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenClass_multClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenClass_multClass

#check TopComb.IsOrbitSpaceMap.homotopic
/-- info: 'TopComb.IsOrbitSpaceMap.homotopic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSpaceMap.homotopic

#check TopComb.isOrbitMap_quotient
/-- info: 'TopComb.isOrbitMap_quotient'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitMap_quotient

#check TopComb.cohomologyMap_orbitClass_character
/-- info: 'TopComb.cohomologyMap_orbitClass_character'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_orbitClass_character

#check TopComb.cohomologyMap_orbitClass
/-- info: 'TopComb.cohomologyMap_orbitClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_orbitClass

#check TopComb.cohomologyMap_orbitClass_inv
/-- info: 'TopComb.cohomologyMap_orbitClass_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_orbitClass_inv

#check TopComb.cohomologyMap_orbitClass_pow
/-- info: 'TopComb.cohomologyMap_orbitClass_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_orbitClass_pow

#check TopComb.orbitClass_eq
/-- info: 'TopComb.orbitClass_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClass_eq

#check TopComb.cohomologyMap_orbitClass_mul
/-- info: 'TopComb.cohomologyMap_orbitClass_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_orbitClass_mul

#check TopComb.CircleSigns.powerSum_eq_newton
/-- info: 'TopComb.CircleSigns.powerSum_eq_newton'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_eq_newton

#check TopComb.CircleSigns.powerSum_induction
/-- info: 'TopComb.CircleSigns.powerSum_induction'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_induction

#check TopComb.IsMonicOfRank.monic
/-- info: 'TopComb.IsMonicOfRank.monic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMonicOfRank.monic

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq

#check TopComb.ComplexProjectionBundle.HasRank.evenClass_powerSum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenClass_powerSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenClass_powerSum

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_zero

#check TopComb.ComplexProjectionBundle.HasRank.powerSum_one
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.powerSum_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.powerSum_one

#check TopComb.ComplexProjectionBundle.HasRank.chernPoly_of_line
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernPoly_of_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernPoly_of_line

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_of_line
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_of_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_of_line

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_sum

#check TopComb.ComplexProjectionBundle.HasRank.powerSum_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.powerSum_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.powerSum_sum

#check TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq

#check TopComb.ComplexProjectionBundle.FiberMap.powerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.powerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.powerSum_eq

#check TopComb.ComplexProjectionBundle.HasRank.powerSum_pullback
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.powerSum_pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.powerSum_pullback

#check TopComb.ComplexProjectionBundle.Conjugation.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.evenPowerSum_eq

#check TopComb.ComplexProjectionBundle.Conjugation.powerSum_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.Conjugation.powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Conjugation.powerSum_eq_zero

#check TopComb.ComplexProjectionBundle.Twisting.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.Twisting.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Twisting.evenPowerSum_eq

#check TopComb.ProjectionBundle.HasRank.powerSum_complexify_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.powerSum_complexify_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.powerSum_complexify_eq_zero

#check TopComb.unitVec_smul_of_pos
/-- info: 'TopComb.unitVec_smul_of_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVec_smul_of_pos

#check TopComb.ComplexProjectionBundle.Sph.continuous_iff
/-- info: 'TopComb.ComplexProjectionBundle.Sph.continuous_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Sph.continuous_iff

#check TopComb.ComplexProjectionBundle.Sph.exists_section
/-- info: 'TopComb.ComplexProjectionBundle.Sph.exists_section'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Sph.exists_section

#check TopComb.ComplexProjectionBundle.Sph.isOpenMap_pt
/-- info: 'TopComb.ComplexProjectionBundle.Sph.isOpenMap_pt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Sph.isOpenMap_pt

#check TopComb.ComplexProjectionBundle.isOrbitMap_line
/-- info: 'TopComb.ComplexProjectionBundle.isOrbitMap_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isOrbitMap_line

#check TopComb.ComplexProjectionBundle.HasRank.isEmpty_projective
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.isEmpty_projective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.isEmpty_projective

#check TopComb.ComplexProjectionBundle.HasRank.pt_surjective
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pt_surjective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pt_surjective

#check TopComb.ComplexProjectionBundle.HasRank.isOrbitMap_pt
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.isOrbitMap_pt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.isOrbitMap_pt

#check TopComb.ComplexProjectionBundle.HasRank.taut_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.taut_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.taut_eq

#check TopComb.ComplexProjectionBundle.FiberMap.toBase_projMap
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.toBase_projMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.toBase_projMap

#check TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_projMap
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_projMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_projMap

#check TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_sphClass
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_sphClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.cohomologyMap_sphClass

#check TopComb.ComplexProjectionBundle.cupRight_apply_eq
/-- info: 'TopComb.ComplexProjectionBundle.cupRight_apply_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.cupRight_apply_eq

#check TopComb.ComplexProjectionBundle.exists_unit_modelTaut
/-- info: 'TopComb.ComplexProjectionBundle.exists_unit_modelTaut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_unit_modelTaut

#check TopComb.ComplexProjectionBundle.bijective_cup_modelTaut
/-- info: 'TopComb.ComplexProjectionBundle.bijective_cup_modelTaut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.bijective_cup_modelTaut

#check TopComb.ComplexProjectionBundle.bijective_smul_modelTaut
/-- info: 'TopComb.ComplexProjectionBundle.bijective_smul_modelTaut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.bijective_smul_modelTaut

#check TopComb.ComplexProjectionBundle.basis_modelTaut
/-- info: 'TopComb.ComplexProjectionBundle.basis_modelTaut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.basis_modelTaut

#check TopComb.cohomologyMap_degreePow
/-- info: 'TopComb.cohomologyMap_degreePow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_degreePow

#check TopComb.ComplexProjectionBundle.HasRank.bijective_sum_taut
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_sum_taut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_sum_taut

#check TopComb.pair_hom_ext
/-- info: 'TopComb.pair_hom_ext'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pair_hom_ext

#check TopComb.bijective_pairMap
/-- info: 'TopComb.bijective_pairMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairMap

#check TopComb.baseAct_of_apply
/-- info: 'TopComb.baseAct_of_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseAct_of_apply

#check TopComb.ComplexProjectionBundle.HasRank.bijective_thom
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_thom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_thom

#check TopComb.ComplexProjectionBundle.HasRank.bijective_thom_degree
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_thom_degree'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_thom_degree

#check TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomClass

#check TopComb.ComplexProjectionBundle.cohomologyMap_line_taut
/-- info: 'TopComb.ComplexProjectionBundle.cohomologyMap_line_taut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.cohomologyMap_line_taut

#check TopComb.ComplexProjectionBundle.HasRank.forget_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.forget_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.forget_thomClass

#check TopComb.ComplexProjectionBundle.HasRank.zeroSection_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.zeroSection_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.zeroSection_thomClass

#check TopComb.ComplexProjectionBundle.HasRank.bijective_smul_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_smul_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_smul_thomClass

#check TopComb.ComplexProjectionBundle.HasRank.bijective_smul_fibre
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.bijective_smul_fibre'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.bijective_smul_fibre

#check TopComb.ComplexProjectionBundle.FiberMap.thomMap_cup
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.thomMap_cup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.thomMap_cup

#check TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_maps
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_maps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_maps

#check TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_fibres
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_fibres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eq_zero_of_fibres

#check TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_linear
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_linear'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_linear

#check TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom

#check TopComb.ComplexProjectionBundle.det_conjReal
/-- info: 'TopComb.ComplexProjectionBundle.det_conjReal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.det_conjReal

#check TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_conj
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_conj'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pullback_fibreThom_of_conj

#check TopComb.ComplexProjectionBundle.lineOf_smul
/-- info: 'TopComb.ComplexProjectionBundle.lineOf_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.lineOf_smul

#check TopComb.ComplexProjectionBundle.continuous_lineOf
/-- info: 'TopComb.ComplexProjectionBundle.continuous_lineOf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.continuous_lineOf

#check TopComb.ComplexProjectionBundle.isIso_affinePairMap
/-- info: 'TopComb.ComplexProjectionBundle.isIso_affinePairMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isIso_affinePairMap

#check TopComb.ComplexProjectionBundle.homotopic_infinityMap
/-- info: 'TopComb.ComplexProjectionBundle.homotopic_infinityMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.homotopic_infinityMap

#check TopComb.ComplexProjectionBundle.injective_infinityMap
/-- info: 'TopComb.ComplexProjectionBundle.injective_infinityMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.injective_infinityMap

#check TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomCup
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomCup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.thomMap_thomCup

#check TopComb.ComplexProjectionBundle.zeroSection_thomCup
/-- info: 'TopComb.ComplexProjectionBundle.zeroSection_thomCup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.zeroSection_thomCup

#check TopComb.ComplexProjectionBundle.exists_thomCup_eq
/-- info: 'TopComb.ComplexProjectionBundle.exists_thomCup_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_thomCup_eq

#check TopComb.ComplexProjectionBundle.HasRank.exists_multiple
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_multiple'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_multiple

#check TopComb.ComplexProjectionBundle.HasRank.coeff_zero_chernPoly
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_zero_chernPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_zero_chernPoly

#check TopComb.ComplexProjectionBundle.HasRank.thomCup_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.thomCup_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.thomCup_thomClass

#check TopComb.IsMonicOfRank.comp_X_add_C
/-- info: 'TopComb.IsMonicOfRank.comp_X_add_C'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMonicOfRank.comp_X_add_C

#check TopComb.ComplexProjectionBundle.Twisting.cohomologyMap_projMap
/-- info: 'TopComb.ComplexProjectionBundle.Twisting.cohomologyMap_projMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Twisting.cohomologyMap_projMap

#check TopComb.ComplexProjectionBundle.Twisting.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.Twisting.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Twisting.chernPoly_eq

#check TopComb.ComplexProjectionBundle.Twisting.totalChern_eq
/-- info: 'TopComb.ComplexProjectionBundle.Twisting.totalChern_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Twisting.totalChern_eq

#check TopComb.ComplexProjectionBundle.Twisting.chernClass_one_eq
/-- info: 'TopComb.ComplexProjectionBundle.Twisting.chernClass_one_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.Twisting.chernClass_one_eq

#check TopComb.ComplexProjectionBundle.HasRank.tensor
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.tensor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.tensor

#check TopComb.ComplexProjectionBundle.exists_partial_projMap
/-- info: 'TopComb.ComplexProjectionBundle.exists_partial_projMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_partial_projMap

#check TopComb.ComplexProjectionBundle.evenMap_eval₂_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.evenMap_eval₂_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.evenMap_eval₂_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.exists_eval₂_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_eval₂_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_eval₂_eq

#check TopComb.ComplexProjectionBundle.evenClass_mul_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.evenClass_mul_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.evenClass_mul_eq_zero

#check TopComb.ComplexProjectionBundle.isOpen_setOf_op_ne_zero
/-- info: 'TopComb.ComplexProjectionBundle.isOpen_setOf_op_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isOpen_setOf_op_ne_zero

#check TopComb.ComplexProjectionBundle.op_ne_zero_of_mem
/-- info: 'TopComb.ComplexProjectionBundle.op_ne_zero_of_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.op_ne_zero_of_mem

#check TopComb.ComplexProjectionBundle.HasRank.eval₂_mul_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.eval₂_mul_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.eval₂_mul_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.chernPoly_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernPoly_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernPoly_sum

#check TopComb.ComplexProjectionBundle.HasRank.totalChern_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.totalChern_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.totalChern_sum

#check TopComb.ComplexProjectionBundle.HasRank.chernClass_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernClass_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernClass_sum
