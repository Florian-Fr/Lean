module

import TopComb.OddFunctionTubes.SubsetParam
import TopComb.OddFunctionTubes.SubsetConstructions
import TopComb.OddFunctionTubes.SubsetGluing
import TopComb.OddFunctionTubes.TotalSpace
import TopComb.OddFunctionTubes.CompactInverse
import TopComb.OddFunctionTubes.TubeModel
import TopComb.OddFunctionTubes.NormalForm
import TopComb.OddFunctionTubes.GraphTube
import TopComb.OddFunctionTubes.OddTube
import TopComb.OddFunctionTubes.Transversality
import TopComb.OddFunctionTubes.OddExtension
import TopComb.OddFunctionTubes.NormalBundle
import TopComb.OddFunctionTubes.TubeLevel
import TopComb.OddFunctionTubes.TubeCut
import TopComb.OddFunctionTubes.EuclideanCut
import TopComb.OddFunctionTubes.InvolutionCut

/-! # Axiom audit of the library: tubes of odd functions

Prints the results on odd functions of smooth involutions of `TopComb.OddFunctionTubes` and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/OddFunctionTubes.lean`. -/

#check TopComb.OddFunctionTubes.exists_isSubsetParam
/-- info: 'TopComb.OddFunctionTubes.exists_isSubsetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isSubsetParam

#check TopComb.OddFunctionTubes.IsSubsetParam.mem
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.mem

#check TopComb.OddFunctionTubes.IsSubsetParam.contDiffAt
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.contDiffAt

#check TopComb.OddFunctionTubes.IsSubsetParam.hasFDerivAt
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.hasFDerivAt

#check TopComb.OddFunctionTubes.IsSubsetParam.eventually_right_inv
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.eventually_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.eventually_right_inv

#check TopComb.OddFunctionTubes.IsSubsetParam.exists_openPartialHomeomorph
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.exists_openPartialHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.exists_openPartialHomeomorph

#check TopComb.OddFunctionTubes.exists_isOpenEmbedding_restrict
/-- info: 'TopComb.OddFunctionTubes.exists_isOpenEmbedding_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isOpenEmbedding_restrict

#check TopComb.OddFunctionTubes.exists_smooth_localInverse
/-- info: 'TopComb.OddFunctionTubes.exists_smooth_localInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_smooth_localInverse

#check TopComb.OddFunctionTubes.fderiv_idempotent
/-- info: 'TopComb.OddFunctionTubes.fderiv_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_idempotent

#check TopComb.OddFunctionTubes.mem_fixedVectors
/-- info: 'TopComb.OddFunctionTubes.mem_fixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.mem_fixedVectors

#check TopComb.OddFunctionTubes.coe_toFixedVectors
/-- info: 'TopComb.OddFunctionTubes.coe_toFixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.coe_toFixedVectors

#check TopComb.OddFunctionTubes.toFixedVectors_coe
/-- info: 'TopComb.OddFunctionTubes.toFixedVectors_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.toFixedVectors_coe

#check TopComb.OddFunctionTubes.exists_isSubsetParam_retract
/-- info: 'TopComb.OddFunctionTubes.exists_isSubsetParam_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isSubsetParam_retract

#check TopComb.OddFunctionTubes.IsSubsetParam.exists_zeroSet
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.exists_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.exists_zeroSet

#check TopComb.OddFunctionTubes.projectionComparison_self
/-- info: 'TopComb.OddFunctionTubes.projectionComparison_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.projectionComparison_self

#check TopComb.OddFunctionTubes.projectionComparison_apply
/-- info: 'TopComb.OddFunctionTubes.projectionComparison_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.projectionComparison_apply

#check TopComb.OddFunctionTubes.apply_projectionComparison
/-- info: 'TopComb.OddFunctionTubes.apply_projectionComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.apply_projectionComparison

#check TopComb.OddFunctionTubes.IsSubsetParam.exists_totalSpace
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.exists_totalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.exists_totalSpace

#check TopComb.OddFunctionTubes.SmoothOnSubset.mono
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.mono

#check TopComb.OddFunctionTubes.SmoothOnSubset.congr
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.congr

#check TopComb.OddFunctionTubes.SmoothOnSubset.continuousOn
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.continuousOn

#check TopComb.OddFunctionTubes.SmoothOnSubset.of_contDiffAt
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.of_contDiffAt

#check TopComb.OddFunctionTubes.SmoothOnSubset.of_local
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.of_local

#check TopComb.OddFunctionTubes.SmoothOnSubset.comp
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.comp

#check TopComb.OddFunctionTubes.SmoothOnSubset.comp_left
/-- info: 'TopComb.OddFunctionTubes.SmoothOnSubset.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.SmoothOnSubset.comp_left

#check TopComb.OddFunctionTubes.IsSubsetDiffeo.mono
/-- info: 'TopComb.OddFunctionTubes.IsSubsetDiffeo.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetDiffeo.mono

#check TopComb.OddFunctionTubes.IsSubsetDiffeo.injOn
/-- info: 'TopComb.OddFunctionTubes.IsSubsetDiffeo.injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetDiffeo.injOn

#check TopComb.OddFunctionTubes.IsSubsetDiffeo.continuousOn
/-- info: 'TopComb.OddFunctionTubes.IsSubsetDiffeo.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetDiffeo.continuousOn

#check TopComb.OddFunctionTubes.IsSubsetDiffeo.comp
/-- info: 'TopComb.OddFunctionTubes.IsSubsetDiffeo.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetDiffeo.comp

#check TopComb.OddFunctionTubes.IsSubsetDiffeo.exists_symm
/-- info: 'TopComb.OddFunctionTubes.IsSubsetDiffeo.exists_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetDiffeo.exists_symm

#check TopComb.OddFunctionTubes.exists_isSubsetDiffeo
/-- info: 'TopComb.OddFunctionTubes.exists_isSubsetDiffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isSubsetDiffeo

#check TopComb.OddFunctionTubes.continuous_normSqTotal
/-- info: 'TopComb.OddFunctionTubes.continuous_normSqTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.continuous_normSqTotal

#check TopComb.OddFunctionTubes.isOpen_ballBundle
/-- info: 'TopComb.OddFunctionTubes.isOpen_ballBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.isOpen_ballBundle

#check TopComb.OddFunctionTubes.continuous_zeroTotal
/-- info: 'TopComb.OddFunctionTubes.continuous_zeroTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.continuous_zeroTotal

#check TopComb.OddFunctionTubes.zeroTotal_mem_ballBundle
/-- info: 'TopComb.OddFunctionTubes.zeroTotal_mem_ballBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.zeroTotal_mem_ballBundle

#check TopComb.OddFunctionTubes.isCompact_diskBundle
/-- info: 'TopComb.OddFunctionTubes.isCompact_diskBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.isCompact_diskBundle

#check TopComb.OddFunctionTubes.exists_ballBundle_subset
/-- info: 'TopComb.OddFunctionTubes.exists_ballBundle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_ballBundle_subset

#check TopComb.OddFunctionTubes.normSqTotal_swapTotal
/-- info: 'TopComb.OddFunctionTubes.normSqTotal_swapTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normSqTotal_swapTotal

#check TopComb.OddFunctionTubes.negTotal_negTotal
/-- info: 'TopComb.OddFunctionTubes.negTotal_negTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.negTotal_negTotal

#check TopComb.OddFunctionTubes.continuous_negTotal
/-- info: 'TopComb.OddFunctionTubes.continuous_negTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.continuous_negTotal

#check TopComb.OddFunctionTubes.doubleTotal_halfTotal
/-- info: 'TopComb.OddFunctionTubes.doubleTotal_halfTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.doubleTotal_halfTotal

#check TopComb.OddFunctionTubes.halfTotal_doubleTotal
/-- info: 'TopComb.OddFunctionTubes.halfTotal_doubleTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.halfTotal_doubleTotal

#check TopComb.OddFunctionTubes.negTotal_halfTotal
/-- info: 'TopComb.OddFunctionTubes.negTotal_halfTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.negTotal_halfTotal

#check TopComb.OddFunctionTubes.halfTotal_zeroTotal
/-- info: 'TopComb.OddFunctionTubes.halfTotal_zeroTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.halfTotal_zeroTotal

#check TopComb.OddFunctionTubes.isSubsetDiffeo_halfTotal
/-- info: 'TopComb.OddFunctionTubes.isSubsetDiffeo_halfTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.isSubsetDiffeo_halfTotal

#check TopComb.OddFunctionTubes.exists_openPartialHomeomorph_nhds_compact
/-- info: 'TopComb.OddFunctionTubes.exists_openPartialHomeomorph_nhds_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_openPartialHomeomorph_nhds_compact

#check TopComb.OddFunctionTubes.exists_contDiff_eq_near_compact
/-- info: 'TopComb.OddFunctionTubes.exists_contDiff_eq_near_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_contDiff_eq_near_compact

#check TopComb.OddFunctionTubes.inner_sharp
/-- info: 'TopComb.OddFunctionTubes.inner_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.inner_sharp

#check TopComb.OddFunctionTubes.sharp_eq_zero_iff
/-- info: 'TopComb.OddFunctionTubes.sharp_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.sharp_eq_zero_iff

#check TopComb.OddFunctionTubes.inner_hess
/-- info: 'TopComb.OddFunctionTubes.inner_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.inner_hess

#check TopComb.OddFunctionTubes.contDiff_fderiv
/-- info: 'TopComb.OddFunctionTubes.contDiff_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_fderiv

#check TopComb.OddFunctionTubes.contDiff_hess
/-- info: 'TopComb.OddFunctionTubes.contDiff_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_hess

#check TopComb.OddFunctionTubes.inner_hess_comm
/-- info: 'TopComb.OddFunctionTubes.inner_hess_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.inner_hess_comm

#check TopComb.OddFunctionTubes.eq_zero_of_eq_neg
/-- info: 'TopComb.OddFunctionTubes.eq_zero_of_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.eq_zero_of_eq_neg

#check TopComb.OddFunctionTubes.normalProj_apply
/-- info: 'TopComb.OddFunctionTubes.normalProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalProj_apply

#check TopComb.OddFunctionTubes.contDiffAt_normalProj
/-- info: 'TopComb.OddFunctionTubes.contDiffAt_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiffAt_normalProj

#check TopComb.OddFunctionTubes.TubeModel.inner_invol
/-- info: 'TopComb.OddFunctionTubes.TubeModel.inner_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.inner_invol

#check TopComb.OddFunctionTubes.TubeModel.retr_eq
/-- info: 'TopComb.OddFunctionTubes.TubeModel.retr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.retr_eq

#check TopComb.OddFunctionTubes.TubeModel.invol_eq
/-- info: 'TopComb.OddFunctionTubes.TubeModel.invol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.invol_eq

#check TopComb.OddFunctionTubes.TubeModel.fderiv_eq_zero
/-- info: 'TopComb.OddFunctionTubes.TubeModel.fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.fderiv_eq_zero

#check TopComb.OddFunctionTubes.TubeModel.contDiffAt
/-- info: 'TopComb.OddFunctionTubes.TubeModel.contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.contDiffAt

#check TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_idem
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_idem

#check TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_invol
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_invol

#check TopComb.OddFunctionTubes.TubeModel.eventually_normalProj
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eventually_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eventually_normalProj

#check TopComb.OddFunctionTubes.TubeModel.normalProj_idem
/-- info: 'TopComb.OddFunctionTubes.TubeModel.normalProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.normalProj_idem

#check TopComb.OddFunctionTubes.TubeModel.normalProj_eq_iff
/-- info: 'TopComb.OddFunctionTubes.TubeModel.normalProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.normalProj_eq_iff

#check TopComb.OddFunctionTubes.TubeModel.inner_normalProj
/-- info: 'TopComb.OddFunctionTubes.TubeModel.inner_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.inner_normalProj

#check TopComb.OddFunctionTubes.TubeModel.fderiv_invol
/-- info: 'TopComb.OddFunctionTubes.TubeModel.fderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.fderiv_invol

#check TopComb.OddFunctionTubes.TubeModel.hessian_invol
/-- info: 'TopComb.OddFunctionTubes.TubeModel.hessian_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.hessian_invol

#check TopComb.OddFunctionTubes.TubeModel.invol_hess
/-- info: 'TopComb.OddFunctionTubes.TubeModel.invol_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.invol_hess

#check TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_retr
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eventually_fderiv_retr

#check TopComb.OddFunctionTubes.TubeModel.hessian_retr
/-- info: 'TopComb.OddFunctionTubes.TubeModel.hessian_retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.hessian_retr

#check TopComb.OddFunctionTubes.TubeModel.hess_retr
/-- info: 'TopComb.OddFunctionTubes.TubeModel.hess_retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.hess_retr

#check TopComb.OddFunctionTubes.TubeModel.retr_hess
/-- info: 'TopComb.OddFunctionTubes.TubeModel.retr_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.retr_hess

#check TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess

#check TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess_hess
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eq_zero_of_hess_hess

#check TopComb.OddFunctionTubes.TubeModel.normalProj_hess
/-- info: 'TopComb.OddFunctionTubes.TubeModel.normalProj_hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.normalProj_hess

#check TopComb.OddFunctionTubes.TubeModel.invol_hess_of_mem
/-- info: 'TopComb.OddFunctionTubes.TubeModel.invol_hess_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.invol_hess_of_mem

#check TopComb.OddFunctionTubes.TubeModel.invol_average
/-- info: 'TopComb.OddFunctionTubes.TubeModel.invol_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.invol_average

#check TopComb.OddFunctionTubes.TubeModel.tendsto_average
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tendsto_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tendsto_average

#check TopComb.OddFunctionTubes.TubeModel.fixedVectors_fixedRetr
/-- info: 'TopComb.OddFunctionTubes.TubeModel.fixedVectors_fixedRetr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.fixedVectors_fixedRetr

#check TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_fixed
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_fixed

#check TopComb.OddFunctionTubes.TubeModel.contDiff_normalGrad
/-- info: 'TopComb.OddFunctionTubes.TubeModel.contDiff_normalGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.contDiff_normalGrad

#check TopComb.OddFunctionTubes.TubeModel.fderiv_normalGrad
/-- info: 'TopComb.OddFunctionTubes.TubeModel.fderiv_normalGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.fderiv_normalGrad

#check TopComb.OddFunctionTubes.TubeModel.eventually_mem_iff
/-- info: 'TopComb.OddFunctionTubes.TubeModel.eventually_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.eventually_mem_iff

#check TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam

#check TopComb.OddFunctionTubes.averagedDeriv_eq
/-- info: 'TopComb.OddFunctionTubes.averagedDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.averagedDeriv_eq

#check TopComb.OddFunctionTubes.contDiff_averagedDeriv
/-- info: 'TopComb.OddFunctionTubes.contDiff_averagedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_averagedDeriv

#check TopComb.OddFunctionTubes.averagedDeriv_zero
/-- info: 'TopComb.OddFunctionTubes.averagedDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.averagedDeriv_zero

#check TopComb.OddFunctionTubes.averagedDeriv_apply
/-- info: 'TopComb.OddFunctionTubes.averagedDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.averagedDeriv_apply

#check TopComb.OddFunctionTubes.contDiff_tubeSum
/-- info: 'TopComb.OddFunctionTubes.contDiff_tubeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_tubeSum

#check TopComb.OddFunctionTubes.hasFDerivAt_tubeSum
/-- info: 'TopComb.OddFunctionTubes.hasFDerivAt_tubeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.hasFDerivAt_tubeSum

#check TopComb.OddFunctionTubes.contDiffAt_tubeChange
/-- info: 'TopComb.OddFunctionTubes.contDiffAt_tubeChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiffAt_tubeChange

#check TopComb.OddFunctionTubes.fderiv_tubeChange
/-- info: 'TopComb.OddFunctionTubes.fderiv_tubeChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_tubeChange

#check TopComb.OddFunctionTubes.TubeModel.normalProj_averagedDeriv_neg
/-- info: 'TopComb.OddFunctionTubes.TubeModel.normalProj_averagedDeriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.normalProj_averagedDeriv_neg

#check TopComb.OddFunctionTubes.TubeModel.apply_add_eq
/-- info: 'TopComb.OddFunctionTubes.TubeModel.apply_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.apply_add_eq

#check TopComb.OddFunctionTubes.TubeModel.zero_mem
/-- info: 'TopComb.OddFunctionTubes.TubeModel.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.zero_mem

#check TopComb.OddFunctionTubes.TubeModel.tubeChange_mem
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tubeChange_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tubeChange_mem

#check TopComb.OddFunctionTubes.TubeModel.tubeChange_zero
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tubeChange_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tubeChange_zero

#check TopComb.OddFunctionTubes.TubeModel.tubeSum_zero
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tubeSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tubeSum_zero

#check TopComb.OddFunctionTubes.TubeModel.tendsto_tubeSum
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tendsto_tubeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tendsto_tubeSum

#check TopComb.OddFunctionTubes.TubeModel.exists_change_homeomorph
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_change_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_change_homeomorph

#check TopComb.OddFunctionTubes.TubeModel.exists_tube_homeomorph
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_tube_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_tube_homeomorph

#check TopComb.OddFunctionTubes.TubeModel.continuousOn_normalProj
/-- info: 'TopComb.OddFunctionTubes.TubeModel.continuousOn_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.continuousOn_normalProj

#check TopComb.OddFunctionTubes.TubeModel.tubeChange_neg
/-- info: 'TopComb.OddFunctionTubes.TubeModel.tubeChange_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.tubeChange_neg

#check TopComb.OddFunctionTubes.TubeModel.change_negTotal
/-- info: 'TopComb.OddFunctionTubes.TubeModel.change_negTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.change_negTotal

#check TopComb.OddFunctionTubes.TubeModel.smoothOnSubset_change
/-- info: 'TopComb.OddFunctionTubes.TubeModel.smoothOnSubset_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.smoothOnSubset_change

#check TopComb.OddFunctionTubes.TubeModel.exists_inverse_change
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_inverse_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_inverse_change

#check TopComb.OddFunctionTubes.TubeModel.exists_isSubsetDiffeo_tube
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_isSubsetDiffeo_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_isSubsetDiffeo_tube

#check TopComb.OddFunctionTubes.TubeModel.exists_normalForm
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_normalForm

#check TopComb.OddFunctionTubes.swapL_toLp
/-- info: 'TopComb.OddFunctionTubes.swapL_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.swapL_toLp

#check TopComb.OddFunctionTubes.contDiff_toLp
/-- info: 'TopComb.OddFunctionTubes.contDiff_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_toLp

#check TopComb.OddFunctionTubes.hasFDerivAt_toLp
/-- info: 'TopComb.OddFunctionTubes.hasFDerivAt_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.hasFDerivAt_toLp

#check TopComb.OddFunctionTubes.contDiff_graphMap
/-- info: 'TopComb.OddFunctionTubes.contDiff_graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_graphMap

#check TopComb.OddFunctionTubes.fderiv_graphMap
/-- info: 'TopComb.OddFunctionTubes.fderiv_graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_graphMap

#check TopComb.OddFunctionTubes.inner_transposeApply
/-- info: 'TopComb.OddFunctionTubes.inner_transposeApply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.inner_transposeApply

#check TopComb.OddFunctionTubes.transposeApply_zero
/-- info: 'TopComb.OddFunctionTubes.transposeApply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.transposeApply_zero

#check TopComb.OddFunctionTubes.hasFDerivAt_transposeApply
/-- info: 'TopComb.OddFunctionTubes.hasFDerivAt_transposeApply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.hasFDerivAt_transposeApply

#check TopComb.OddFunctionTubes.normalAdd_zero
/-- info: 'TopComb.OddFunctionTubes.normalAdd_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalAdd_zero

#check TopComb.OddFunctionTubes.contDiff_normalAdd
/-- info: 'TopComb.OddFunctionTubes.contDiff_normalAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_normalAdd

#check TopComb.OddFunctionTubes.fderiv_normalAdd
/-- info: 'TopComb.OddFunctionTubes.fderiv_normalAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_normalAdd

#check TopComb.OddFunctionTubes.eq_zero_of_fderiv_normalAdd
/-- info: 'TopComb.OddFunctionTubes.eq_zero_of_fderiv_normalAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.eq_zero_of_fderiv_normalAdd

#check TopComb.OddFunctionTubes.exists_fderiv_normalAdd_eq
/-- info: 'TopComb.OddFunctionTubes.exists_fderiv_normalAdd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_fderiv_normalAdd_eq

#check TopComb.OddFunctionTubes.inner_fderiv_graphMap
/-- info: 'TopComb.OddFunctionTubes.inner_fderiv_graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.inner_fderiv_graphMap

#check TopComb.OddFunctionTubes.fderiv_invol_apply
/-- info: 'TopComb.OddFunctionTubes.fderiv_invol_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_invol_apply

#check TopComb.OddFunctionTubes.swapL_normalAdd
/-- info: 'TopComb.OddFunctionTubes.swapL_normalAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.swapL_normalAdd

#check TopComb.OddFunctionTubes.exists_tubeModel
/-- info: 'TopComb.OddFunctionTubes.exists_tubeModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_tubeModel

#check TopComb.OddFunctionTubes.normalPart_apply
/-- info: 'TopComb.OddFunctionTubes.normalPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalPart_apply

#check TopComb.OddFunctionTubes.contDiff_normalPart
/-- info: 'TopComb.OddFunctionTubes.contDiff_normalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.contDiff_normalPart

#check TopComb.OddFunctionTubes.normalPart_eq_iff
/-- info: 'TopComb.OddFunctionTubes.normalPart_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalPart_eq_iff

#check TopComb.OddFunctionTubes.normalPart_idem
/-- info: 'TopComb.OddFunctionTubes.normalPart_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalPart_idem

#check TopComb.OddFunctionTubes.norm_antidiagonal
/-- info: 'TopComb.OddFunctionTubes.norm_antidiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.norm_antidiagonal

#check TopComb.OddFunctionTubes.exists_isOddTube
/-- info: 'TopComb.OddFunctionTubes.exists_isOddTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isOddTube

#check TopComb.OddFunctionTubes.IsOddTube.isOpen_range
/-- info: 'TopComb.OddFunctionTubes.IsOddTube.isOpen_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsOddTube.isOpen_range

#check TopComb.OddFunctionTubes.IsOddTube.mem_range
/-- info: 'TopComb.OddFunctionTubes.IsOddTube.mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsOddTube.mem_range

#check TopComb.OddFunctionTubes.IsOddTube.contDiffAt_inv
/-- info: 'TopComb.OddFunctionTubes.IsOddTube.contDiffAt_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsOddTube.contDiffAt_inv

#check TopComb.OddFunctionTubes.IsOddTube.exists_fderiv_inv_eq
/-- info: 'TopComb.OddFunctionTubes.IsOddTube.exists_fderiv_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsOddTube.exists_fderiv_inv_eq

#check TopComb.OddFunctionTubes.fderiv_odd_apply
/-- info: 'TopComb.OddFunctionTubes.fderiv_odd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_odd_apply

#check TopComb.OddFunctionTubes.hessian_odd_apply
/-- info: 'TopComb.OddFunctionTubes.hessian_odd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.hessian_odd_apply

#check TopComb.OddFunctionTubes.exists_fixed_localRetract
/-- info: 'TopComb.OddFunctionTubes.exists_fixed_localRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_fixed_localRetract

#check TopComb.OddFunctionTubes.fderiv_oddPerturbation_fixed
/-- info: 'TopComb.OddFunctionTubes.fderiv_oddPerturbation_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_oddPerturbation_fixed

#check TopComb.OddFunctionTubes.fderiv_criticalForm
/-- info: 'TopComb.OddFunctionTubes.fderiv_criticalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.fderiv_criticalForm

#check TopComb.OddFunctionTubes.exists_null_set_transverse
/-- info: 'TopComb.OddFunctionTubes.exists_null_set_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_null_set_transverse

#check TopComb.OddFunctionTubes.exists_isOddTransverse
/-- info: 'TopComb.OddFunctionTubes.exists_isOddTransverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isOddTransverse

#check TopComb.OddFunctionTubes.exists_isOddTransverse_extension
/-- info: 'TopComb.OddFunctionTubes.exists_isOddTransverse_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isOddTransverse_extension

#check TopComb.OddFunctionTubes.map_smul_of_end
/-- info: 'TopComb.OddFunctionTubes.map_smul_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.map_smul_of_end

#check TopComb.OddFunctionTubes.isCompact_fixedCritical
/-- info: 'TopComb.OddFunctionTubes.isCompact_fixedCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.isCompact_fixedCritical

#check TopComb.OddFunctionTubes.normalPart_eq_zero_iff
/-- info: 'TopComb.OddFunctionTubes.normalPart_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.normalPart_eq_zero_iff

#check TopComb.OddFunctionTubes.finrank_normalPart_add
/-- info: 'TopComb.OddFunctionTubes.finrank_normalPart_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.finrank_normalPart_add

#check TopComb.OddFunctionTubes.finrank_normalPart_eq
/-- info: 'TopComb.OddFunctionTubes.finrank_normalPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.finrank_normalPart_eq

#check TopComb.OddFunctionTubes.exists_norm_normalPart_le
/-- info: 'TopComb.OddFunctionTubes.exists_norm_normalPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_norm_normalPart_le

#check TopComb.OddFunctionTubes.IsTubeOf.isOpen_ball
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.isOpen_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.isOpen_ball

#check TopComb.OddFunctionTubes.IsTubeOf.level_apply
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_apply

#check TopComb.OddFunctionTubes.IsTubeOf.level_of_notMem
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_of_notMem

#check TopComb.OddFunctionTubes.IsTubeOf.level_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_le

#check TopComb.OddFunctionTubes.IsTubeOf.level_nonneg
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_nonneg

#check TopComb.OddFunctionTubes.IsTubeOf.exists_of_level_lt
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_of_level_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_of_level_lt

#check TopComb.OddFunctionTubes.IsTubeOf.nhds_apply
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.nhds_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.nhds_apply

#check TopComb.OddFunctionTubes.IsTubeOf.mem_or_eventually
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.mem_or_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.mem_or_eventually

#check TopComb.OddFunctionTubes.IsTubeOf.continuous_level
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.continuous_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.continuous_level

#check TopComb.OddFunctionTubes.IsTubeOf.swap_mem
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.swap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.swap_mem

#check TopComb.OddFunctionTubes.IsTubeOf.level_invol
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_invol

#check TopComb.OddFunctionTubes.IsTubeOf.contract_mem
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.contract_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.contract_mem

#check TopComb.OddFunctionTubes.IsTubeOf.exists_contraction
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_contraction

#check TopComb.OddFunctionTubes.IsCollarOf.exists_movement
/-- info: 'TopComb.OddFunctionTubes.IsCollarOf.exists_movement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsCollarOf.exists_movement

#check TopComb.OddFunctionTubes.IsTubeOf.continuous_threshold
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.continuous_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.continuous_threshold

#check TopComb.OddFunctionTubes.IsTubeOf.isOpen_low
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.isOpen_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.isOpen_low

#check TopComb.OddFunctionTubes.IsTubeOf.isOpen_part
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.isOpen_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.isOpen_part

#check TopComb.OddFunctionTubes.IsTubeOf.isOpen_core
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.isOpen_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.isOpen_core

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_invol
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_invol

#check TopComb.OddFunctionTubes.IsTubeOf.mapsTo_part
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.mapsTo_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.mapsTo_part

#check TopComb.OddFunctionTubes.IsTubeOf.fin_subset_part
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.fin_subset_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.fin_subset_part

#check TopComb.OddFunctionTubes.IsTubeOf.level_le_of_threshold_nonpos
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_le_of_threshold_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_le_of_threshold_nonpos

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_eq
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_eq

#check TopComb.OddFunctionTubes.IsTubeOf.cover
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.cover

#check TopComb.OddFunctionTubes.IsTubeOf.invol_notMem_low
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.invol_notMem_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.invol_notMem_low

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_mono
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_mono

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_sub_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_sub_le

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_le

#check TopComb.OddFunctionTubes.IsTubeOf.threshold_le_level
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.threshold_le_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.threshold_le_level

#check TopComb.OddFunctionTubes.IsTubeOf.level_of_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.level_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.level_of_le

#check TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_of_mem
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_of_mem

#check TopComb.OddFunctionTubes.IsTubeOf.exists_contraction_low
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_contraction_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_contraction_low

#check TopComb.OddFunctionTubes.IsTubeOf.exists_push_low
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_push_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_push_low

#check TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_core
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_core

#check TopComb.OddFunctionTubes.IsTubeOf.apply_mem_low_iff
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.apply_mem_low_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.apply_mem_low_iff

#check TopComb.OddFunctionTubes.IsTubeOf.fst_pos_of_mem_low
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.fst_pos_of_mem_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.fst_pos_of_mem_low

#check TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_le

#check TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_snd_eq_zero
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_snd_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.mem_low_of_snd_eq_zero

#check TopComb.OddFunctionTubes.IsTubeOf.apply_mem_part_iff
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.apply_mem_part_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.apply_mem_part_iff

#check TopComb.OddFunctionTubes.IsTubeOf.mem_low_iff_of_le
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.mem_low_iff_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.mem_low_iff_of_le

#check TopComb.OddFunctionTubes.IsTubeOf.setOf_level_lt
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.setOf_level_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.setOf_level_lt

#check TopComb.OddFunctionTubes.IsTubeOf.disjoint_part
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.disjoint_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.disjoint_part

#check TopComb.OddFunctionTubes.IsOddTube.isTubeOf
/-- info: 'TopComb.OddFunctionTubes.IsOddTube.isTubeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsOddTube.isTubeOf

#check TopComb.OddFunctionTubes.isCollarOf_radial
/-- info: 'TopComb.OddFunctionTubes.isCollarOf_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.isCollarOf_radial

#check TopComb.OddFunctionTubes.exists_euclidean_cut
/-- info: 'TopComb.OddFunctionTubes.exists_euclidean_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_euclidean_cut

#check TopComb.OddFunctionTubes.exists_isOddTube_of_sphere
/-- info: 'TopComb.OddFunctionTubes.exists_isOddTube_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_isOddTube_of_sphere

#check TopComb.OddFunctionTubes.IsTubeOf.isCompact_compl_fin
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.isCompact_compl_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.isCompact_compl_fin

#check TopComb.OddFunctionTubes.IsTubeOf.exists_detects
/-- info: 'TopComb.OddFunctionTubes.IsTubeOf.exists_detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsTubeOf.exists_detects

#check TopComb.OddFunctionTubes.exists_euclidean_detects
/-- info: 'TopComb.OddFunctionTubes.exists_euclidean_detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.exists_euclidean_detects
