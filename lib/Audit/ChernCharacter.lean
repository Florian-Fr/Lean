module

import TopComb.ChernCharacter.Character
import TopComb.ChernCharacter.CycleValues
import TopComb.ChernCharacter.EulerComparison
import TopComb.ChernCharacter.IndexFormula
import TopComb.ChernCharacter.LocalClasses
import TopComb.ChernCharacter.LocalValues
import TopComb.ChernCharacter.LogSeries
import TopComb.ChernCharacter.NormalCycles
import TopComb.ChernCharacter.OrthogonalSums
import TopComb.ChernCharacter.PointThomClasses
import TopComb.ChernCharacter.ProjectiveBundleSpaces
import TopComb.ChernCharacter.SplittingPrinciple
import TopComb.ChernCharacter.StableSeries
import TopComb.ChernCharacter.TensorPowerSums

/-! # Axiom audit of the library: the Chern character

Prints the statements on the Chern character, the splitting principle and the index of closed
manifolds with one characteristic class used for Section VI.8 of Bredon's *Introduction to Compact
Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ChernCharacter.lean`. -/

#check TopComb.ComplexProjectionBundle.HasRank.character
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character

#check TopComb.ComplexProjectionBundle.HasRank.coeff_character
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_character'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_character

#check TopComb.ComplexProjectionBundle.HasRank.character_congr
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character_congr

#check TopComb.ComplexProjectionBundle.coeff_rescale_exp
/-- info: 'TopComb.ComplexProjectionBundle.coeff_rescale_exp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.coeff_rescale_exp

#check TopComb.ComplexProjectionBundle.HasRank.character_of_line
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character_of_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character_of_line

#check TopComb.ComplexProjectionBundle.IsLineSum.character_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.character_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.character_eq

#check TopComb.ComplexProjectionBundle.FiberMap.character_eq
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.character_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.character_eq

#check TopComb.ComplexProjectionBundle.FiberMap.character_eq_of_id
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.character_eq_of_id'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.character_eq_of_id

#check TopComb.ComplexProjectionBundle.HasRank.character_sum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character_sum

#check TopComb.ComplexProjectionBundle.mk_smul_mul_mk_smul
/-- info: 'TopComb.ComplexProjectionBundle.mk_smul_mul_mk_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mk_smul_mul_mk_smul

#check TopComb.ComplexProjectionBundle.HasRank.character_tensor
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character_tensor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character_tensor

#check TopComb.ComplexProjectionBundle.HasRank.coeff_character_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_character_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_character_eq

#check TopComb.ComplexProjectionBundle.HasRank.character_of_chernClass_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.character_of_chernClass_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.character_of_chernClass_eq_zero

#check TopComb.KTheory.Proj.character
/-- info: 'TopComb.KTheory.Proj.character'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.character

#check TopComb.KTheory.Proj.character_eq
/-- info: 'TopComb.KTheory.Proj.character_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.character_eq

#check TopComb.KTheory.vectCharacter
/-- info: 'TopComb.KTheory.vectCharacter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.vectCharacter

#check TopComb.KTheory.chernCharacter
/-- info: 'TopComb.KTheory.chernCharacter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernCharacter

#check TopComb.KTheory.chernCharacter_toK
/-- info: 'TopComb.KTheory.chernCharacter_toK'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernCharacter_toK

#check TopComb.KTheory.chernCharacter_toProj
/-- info: 'TopComb.KTheory.chernCharacter_toProj'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernCharacter_toProj

#check TopComb.KTheory.chernCharacter_pull
/-- info: 'TopComb.KTheory.chernCharacter_pull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernCharacter_pull

#check TopComb.KTheory.chernPart
/-- info: 'TopComb.KTheory.chernPart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart

#check TopComb.KTheory.chernPart_apply
/-- info: 'TopComb.KTheory.chernPart_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart_apply

#check TopComb.KTheory.chernPart_toK
/-- info: 'TopComb.KTheory.chernPart_toK'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart_toK

#check TopComb.KTheory.evenClass_chernPart
/-- info: 'TopComb.KTheory.evenClass_chernPart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.evenClass_chernPart

#check TopComb.KTheory.chernPart_eq_kPowerSum
/-- info: 'TopComb.KTheory.chernPart_eq_kPowerSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart_eq_kPowerSum

#check TopComb.KTheory.coeff_zero_chernCharacter
/-- info: 'TopComb.KTheory.coeff_zero_chernCharacter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coeff_zero_chernCharacter

#check TopComb.KTheory.chernPart_mul
/-- info: 'TopComb.KTheory.chernPart_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart_mul

#check TopComb.KTheory.chernPart_pull
/-- info: 'TopComb.KTheory.chernPart_pull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.chernPart_pull

#check TopComb.IndexClasses.exists_pairEval_linPull
/-- info: 'TopComb.IndexClasses.exists_pairEval_linPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_pairEval_linPull

#check TopComb.IndexClasses.abs_pairEval_mul_aux
/-- info: 'TopComb.IndexClasses.abs_pairEval_mul_aux'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.abs_pairEval_mul_aux

#check TopComb.IndexClasses.IsUnitClass.abs_pairEval_mul
/-- info: 'TopComb.IndexClasses.IsUnitClass.abs_pairEval_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsUnitClass.abs_pairEval_mul

#check TopComb.IndexClasses.isUnitClass_smul
/-- info: 'TopComb.IndexClasses.isUnitClass_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isUnitClass_smul

#check TopComb.IndexClasses.centredChart_self
/-- info: 'TopComb.IndexClasses.centredChart_self'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.centredChart_self

#check TopComb.IndexClasses.isOpenEmbedding_centredChart
/-- info: 'TopComb.IndexClasses.isOpenEmbedding_centredChart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isOpenEmbedding_centredChart

#check TopComb.IndexClasses.OrBundle.lam_toAbs_of_centredChart
/-- info: 'TopComb.IndexClasses.OrBundle.lam_toAbs_of_centredChart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.lam_toAbs_of_centredChart

#check TopComb.IndexClasses.OrBundle.exists_lam_eq_topEval
/-- info: 'TopComb.IndexClasses.OrBundle.exists_lam_eq_topEval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.exists_lam_eq_topEval

#check TopComb.IndexClasses.integ_smul_left
/-- info: 'TopComb.IndexClasses.integ_smul_left'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ_smul_left

#check TopComb.IndexClasses.exists_integ_thomPull_eq_topEval
/-- info: 'TopComb.IndexClasses.exists_integ_thomPull_eq_topEval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_integ_thomPull_eq_topEval

#check TopComb.IndexClasses.isUnitClass_pairPull_frame
/-- info: 'TopComb.IndexClasses.isUnitClass_pairPull_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isUnitClass_pairPull_frame

#check TopComb.ComplexProjectionBundle.isIdempotentElem_pr
/-- info: 'TopComb.ComplexProjectionBundle.isIdempotentElem_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isIdempotentElem_pr

#check TopComb.ComplexProjectionBundle.isIdempotentElem_realFam
/-- info: 'TopComb.ComplexProjectionBundle.isIdempotentElem_realFam'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isIdempotentElem_realFam

#check TopComb.ComplexProjectionBundle.toRealTot
/-- info: 'TopComb.ComplexProjectionBundle.toRealTot'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.toRealTot

#check TopComb.ComplexProjectionBundle.mapsTo_toRealTot
/-- info: 'TopComb.ComplexProjectionBundle.mapsTo_toRealTot'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mapsTo_toRealTot

#check TopComb.ComplexProjectionBundle.HasRank.exists_pairPull_toRealTot
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_pairPull_toRealTot'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_pairPull_toRealTot

#check TopComb.ComplexProjectionBundle.HasRank.exists_chernClass_eq_euler
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_chernClass_eq_euler'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_chernClass_eq_euler

#check TopComb.ComplexProjectionBundle.linesBundle
/-- info: 'TopComb.ComplexProjectionBundle.linesBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.linesBundle

#check TopComb.ComplexProjectionBundle.hasRank_linesBundle
/-- info: 'TopComb.ComplexProjectionBundle.hasRank_linesBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.hasRank_linesBundle

#check TopComb.ComplexProjectionBundle.exists_chernClass_linesBundle
/-- info: 'TopComb.ComplexProjectionBundle.exists_chernClass_linesBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_chernClass_linesBundle

#check TopComb.IndexClasses.OrBundle.cls_sum_self
/-- info: 'TopComb.IndexClasses.OrBundle.cls_sum_self'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_sum_self

#check TopComb.IndexClasses.partsEquiv
/-- info: 'TopComb.IndexClasses.partsEquiv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.partsEquiv

#check TopComb.IndexClasses.OrBundle.cls_sum_self_eq_ccls
/-- info: 'TopComb.IndexClasses.OrBundle.cls_sum_self_eq_ccls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_sum_self_eq_ccls

#check TopComb.IndexClasses.OrBundle.evenClass_cls_of_powerSum_eq_zero
/-- info: 'TopComb.IndexClasses.OrBundle.evenClass_cls_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.evenClass_cls_of_powerSum_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_add_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_add_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_add_eq_zero

#check TopComb.ProjectionBundle.complexify_trivial
/-- info: 'TopComb.ProjectionBundle.complexify_trivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.complexify_trivial

#check TopComb.ProjectionBundle.evenPowerSum_complexify_trivial
/-- info: 'TopComb.ProjectionBundle.evenPowerSum_complexify_trivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.evenPowerSum_complexify_trivial

#check TopComb.RealTangentModel.comparison
/-- info: 'TopComb.RealTangentModel.comparison'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.comparison

#check TopComb.RealTangentModel.powerSum_eq_zero_of_framing
/-- info: 'TopComb.RealTangentModel.powerSum_eq_zero_of_framing'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.powerSum_eq_zero_of_framing

#check TopComb.exists_isSmoothEmbedding_of_le
/-- info: 'TopComb.exists_isSmoothEmbedding_of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothEmbedding_of_le

#check TopComb.RealTangentModel.cupIndex_eq_of_powerSum_eq_zero
/-- info: 'TopComb.RealTangentModel.cupIndex_eq_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.cupIndex_eq_of_powerSum_eq_zero

#check TopComb.RealTangentModel.cupIndex_eq_powerSum
/-- info: 'TopComb.RealTangentModel.cupIndex_eq_powerSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.cupIndex_eq_powerSum

#check TopComb.StageTangent.TangentModel.evenPowerSum_eq
/-- info: 'TopComb.StageTangent.TangentModel.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.evenPowerSum_eq

#check TopComb.StageTangent.TangentModel.cupIndex_eq_powerSum
/-- info: 'TopComb.StageTangent.TangentModel.cupIndex_eq_powerSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.cupIndex_eq_powerSum

#check TopComb.FramedManifolds.evalInt_eq_absEval
/-- info: 'TopComb.FramedManifolds.evalInt_eq_absEval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.evalInt_eq_absEval

#check TopComb.FramedManifolds.topEval_eq_absEval
/-- info: 'TopComb.FramedManifolds.topEval_eq_absEval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.topEval_eq_absEval

#check TopComb.FramedManifolds.topEval_toAbs
/-- info: 'TopComb.FramedManifolds.topEval_toAbs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.topEval_toAbs

#check TopComb.FramedManifolds.mapsTo_chart
/-- info: 'TopComb.FramedManifolds.mapsTo_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.mapsTo_chart

#check TopComb.FramedManifolds.mapsTo_id_chart
/-- info: 'TopComb.FramedManifolds.mapsTo_id_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.mapsTo_id_chart

#check TopComb.FramedManifolds.exists_pairEval_eq
/-- info: 'TopComb.FramedManifolds.exists_pairEval_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_pairEval_eq

#check TopComb.FramedManifolds.exists_res_eq
/-- info: 'TopComb.FramedManifolds.exists_res_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_res_eq

#check TopComb.IndexClasses.relCup_eq_relCup_pairPull
/-- info: 'TopComb.IndexClasses.relCup_eq_relCup_pairPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.relCup_eq_relCup_pairPull

#check TopComb.IndexClasses.OrBundle.ofUnit
/-- info: 'TopComb.IndexClasses.OrBundle.ofUnit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.ofUnit

#check TopComb.IndexClasses.OrBundle.isTransverseZeroSet_ofUnit
/-- info: 'TopComb.IndexClasses.OrBundle.isTransverseZeroSet_ofUnit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.isTransverseZeroSet_ofUnit

#check TopComb.IndexClasses.OrBundle.lam_toAbs_of_chart
/-- info: 'TopComb.IndexClasses.OrBundle.lam_toAbs_of_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.lam_toAbs_of_chart

#check TopComb.ChernCharacter.sinhSeries
/-- info: 'TopComb.ChernCharacter.sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.sinhSeries

#check TopComb.ChernCharacter.X_mul_sinhSeries
/-- info: 'TopComb.ChernCharacter.X_mul_sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.X_mul_sinhSeries

#check TopComb.ChernCharacter.constantCoeff_sinhSeries
/-- info: 'TopComb.ChernCharacter.constantCoeff_sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.constantCoeff_sinhSeries

#check TopComb.ChernCharacter.aHatSeries_mul_sinhSeries
/-- info: 'TopComb.ChernCharacter.aHatSeries_mul_sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.aHatSeries_mul_sinhSeries

#check TopComb.ChernCharacter.map_sinhSeries
/-- info: 'TopComb.ChernCharacter.map_sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.map_sinhSeries

#check TopComb.ChernCharacter.logSinhCoeff
/-- info: 'TopComb.ChernCharacter.logSinhCoeff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.logSinhCoeff

#check TopComb.ChernCharacter.map_logSinhCoeff
/-- info: 'TopComb.ChernCharacter.map_logSinhCoeff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.map_logSinhCoeff

#check TopComb.ChernCharacter.logSinhCoeff_eq_bernoulli
/-- info: 'TopComb.ChernCharacter.logSinhCoeff_eq_bernoulli'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.logSinhCoeff_eq_bernoulli

#check TopComb.ChernCharacter.logSinhCoeff_ne_zero
/-- info: 'TopComb.ChernCharacter.logSinhCoeff_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.logSinhCoeff_ne_zero

#check TopComb.ChernCharacter.hirzebruchLSeries_mul_sinhSeries
/-- info: 'TopComb.ChernCharacter.hirzebruchLSeries_mul_sinhSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.hirzebruchLSeries_mul_sinhSeries

#check TopComb.ChernCharacter.coeff_logOf_hirzebruchLSeries
/-- info: 'TopComb.ChernCharacter.coeff_logOf_hirzebruchLSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.coeff_logOf_hirzebruchLSeries

#check TopComb.ChernCharacter.coeff_logOf_congr
/-- info: 'TopComb.ChernCharacter.coeff_logOf_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.coeff_logOf_congr

#check TopComb.ChernCharacter.eul_exp
/-- info: 'TopComb.ChernCharacter.eul_exp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.eul_exp

#check TopComb.ChernCharacter.eul_hirzebruchLSeries
/-- info: 'TopComb.ChernCharacter.eul_hirzebruchLSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.eul_hirzebruchLSeries

#check TopComb.ChernCharacter.coeff_eq_hirzebruchLSeries
/-- info: 'TopComb.ChernCharacter.coeff_eq_hirzebruchLSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.coeff_eq_hirzebruchLSeries

#check TopComb.ChernCharacter.coeff_classSeries_of_powerSum_eq_zero
/-- info: 'TopComb.ChernCharacter.coeff_classSeries_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChernCharacter.coeff_classSeries_of_powerSum_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_powerSum_eq_zero
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.coeff_classSeries_of_powerSum_eq_zero

#check TopComb.IndexClasses.isSmoothRetraction_of_orthogonal
/-- info: 'TopComb.IndexClasses.isSmoothRetraction_of_orthogonal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isSmoothRetraction_of_orthogonal

#check TopComb.IndexClasses.posFrames
/-- info: 'TopComb.IndexClasses.posFrames'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.posFrames

#check TopComb.IndexClasses.isFrameOrientation_normal
/-- info: 'TopComb.IndexClasses.isFrameOrientation_normal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isFrameOrientation_normal

#check TopComb.IndexClasses.finrank_range_normalOp
/-- info: 'TopComb.IndexClasses.finrank_range_normalOp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.finrank_range_normalOp

#check TopComb.IndexClasses.exists_normalBundle_cupIndex_eq
/-- info: 'TopComb.IndexClasses.exists_normalBundle_cupIndex_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_normalBundle_cupIndex_eq

#check TopComb.ComplexProjectionBundle.subsingleton_evenCohomology_of_isEmpty
/-- info: 'TopComb.ComplexProjectionBundle.subsingleton_evenCohomology_of_isEmpty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.subsingleton_evenCohomology_of_isEmpty

#check TopComb.ComplexProjectionBundle.HasRank.chernPoly_congr
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.chernPoly_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.chernPoly_congr

#check TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq_of_id
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq_of_id'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.chernPoly_eq_of_id

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum

#check TopComb.ComplexProjectionBundle.orthogonalSum
/-- info: 'TopComb.ComplexProjectionBundle.orthogonalSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.orthogonalSum

#check TopComb.ComplexProjectionBundle.isOrthogonalSum_orthogonalSum
/-- info: 'TopComb.ComplexProjectionBundle.isOrthogonalSum_orthogonalSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.isOrthogonalSum_orthogonalSum

#check TopComb.ComplexProjectionBundle.diff
/-- info: 'TopComb.ComplexProjectionBundle.diff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.diff

#check TopComb.ComplexProjectionBundle.diff_pr
/-- info: 'TopComb.ComplexProjectionBundle.diff_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.diff_pr

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.pullback
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.pullback

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.fiber_le
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.fiber_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.fiber_le

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.tail
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.tail'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.tail

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.cons
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.cons'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.cons

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.exists_fiberMap
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.exists_fiberMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.exists_fiberMap

#check TopComb.ComplexProjectionBundle.trace_pr
/-- info: 'TopComb.ComplexProjectionBundle.trace_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.trace_pr

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.hasRank
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.hasRank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.hasRank

#check TopComb.ComplexProjectionBundle.HasRank.diff
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.diff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.diff

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.chernPoly_eq

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.evenPowerSum_eq

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.classSeries_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.classSeries_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.classSeries_eq

#check TopComb.ComplexProjectionBundle.IsOrthogonalSum.tensor
/-- info: 'TopComb.ComplexProjectionBundle.IsOrthogonalSum.tensor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsOrthogonalSum.tensor

#check TopComb.ComplexProjectionBundle.IsLineSum
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum

#check TopComb.ComplexProjectionBundle.IsLineSum.pullback
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.pullback

#check TopComb.ComplexProjectionBundle.IsLineSum.chernPoly_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.chernPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.chernPoly_eq

#check TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_eq

#check TopComb.ComplexProjectionBundle.IsLineSum.classSeries_eq
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.classSeries_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.classSeries_eq

#check TopComb.changeRing_degreePow
/-- info: 'TopComb.changeRing_degreePow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.changeRing_degreePow

#check TopComb.exists_real_class
/-- info: 'TopComb.exists_real_class'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_real_class

#check TopComb.pairEval_pairPull_of_integral
/-- info: 'TopComb.pairEval_pairPull_of_integral'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairEval_pairPull_of_integral

#check TopComb.exists_integral_dual
/-- info: 'TopComb.exists_integral_dual'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_integral_dual

#check TopComb.ComplexProjectionBundle.hasRank_trivial_of_finrank
/-- info: 'TopComb.ComplexProjectionBundle.hasRank_trivial_of_finrank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.hasRank_trivial_of_finrank

#check TopComb.ComplexProjectionBundle.frameMap
/-- info: 'TopComb.ComplexProjectionBundle.frameMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.frameMap

#check TopComb.ComplexProjectionBundle.mapsTo_frameMap
/-- info: 'TopComb.ComplexProjectionBundle.mapsTo_frameMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mapsTo_frameMap

#check TopComb.ComplexProjectionBundle.pointThom
/-- info: 'TopComb.ComplexProjectionBundle.pointThom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom

#check TopComb.ComplexProjectionBundle.frameFiberMap
/-- info: 'TopComb.ComplexProjectionBundle.frameFiberMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.frameFiberMap

#check TopComb.ComplexProjectionBundle.HasRank.pullback_thomClass
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pullback_thomClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pullback_thomClass

#check TopComb.ComplexProjectionBundle.pointFrame
/-- info: 'TopComb.ComplexProjectionBundle.pointFrame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointFrame

#check TopComb.ComplexProjectionBundle.toCompletion
/-- info: 'TopComb.ComplexProjectionBundle.toCompletion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.toCompletion

#check TopComb.ComplexProjectionBundle.mapsTo_toCompletion
/-- info: 'TopComb.ComplexProjectionBundle.mapsTo_toCompletion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mapsTo_toCompletion

#check TopComb.ComplexProjectionBundle.pointCompletion
/-- info: 'TopComb.ComplexProjectionBundle.pointCompletion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointCompletion

#check TopComb.ComplexProjectionBundle.pointThom_eq_pairPull
/-- info: 'TopComb.ComplexProjectionBundle.pointThom_eq_pairPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom_eq_pairPull

#check TopComb.ComplexProjectionBundle.forget_completionClass_trivial
/-- info: 'TopComb.ComplexProjectionBundle.forget_completionClass_trivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.forget_completionClass_trivial

#check TopComb.ComplexProjectionBundle.exists_smul_pointThom
/-- info: 'TopComb.ComplexProjectionBundle.exists_smul_pointThom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_smul_pointThom

#check TopComb.ComplexProjectionBundle.changeRing_taut
/-- info: 'TopComb.ComplexProjectionBundle.changeRing_taut'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.changeRing_taut

#check TopComb.ComplexProjectionBundle.injective_toAbs_completion
/-- info: 'TopComb.ComplexProjectionBundle.injective_toAbs_completion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.injective_toAbs_completion

#check TopComb.ComplexProjectionBundle.toAbs_pointCompletion_real
/-- info: 'TopComb.ComplexProjectionBundle.toAbs_pointCompletion_real'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.toAbs_pointCompletion_real

#check TopComb.ComplexProjectionBundle.pairEval_pointThom_real
/-- info: 'TopComb.ComplexProjectionBundle.pairEval_pointThom_real'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pairEval_pointThom_real

#check TopComb.ComplexProjectionBundle.abs_pairEval_pointThom
/-- info: 'TopComb.ComplexProjectionBundle.abs_pairEval_pointThom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.abs_pairEval_pointThom

#check TopComb.ComplexProjectionBundle.prodFrame
/-- info: 'TopComb.ComplexProjectionBundle.prodFrame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.prodFrame

#check TopComb.ComplexProjectionBundle.mapsTo_prodFrame
/-- info: 'TopComb.ComplexProjectionBundle.mapsTo_prodFrame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.mapsTo_prodFrame

#check TopComb.ComplexProjectionBundle.pullback_thomClass_sum
/-- info: 'TopComb.ComplexProjectionBundle.pullback_thomClass_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pullback_thomClass_sum

#check TopComb.ComplexProjectionBundle.realIso
/-- info: 'TopComb.ComplexProjectionBundle.realIso'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.realIso

#check TopComb.ComplexProjectionBundle.pointThom_eq_crossAt
/-- info: 'TopComb.ComplexProjectionBundle.pointThom_eq_crossAt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom_eq_crossAt

#check TopComb.ComplexProjectionBundle.pointThom_eq_linPull
/-- info: 'TopComb.ComplexProjectionBundle.pointThom_eq_linPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom_eq_linPull

#check TopComb.ComplexProjectionBundle.exists_thomScale
/-- info: 'TopComb.ComplexProjectionBundle.exists_thomScale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_thomScale

#check TopComb.ComplexProjectionBundle.thomScale
/-- info: 'TopComb.ComplexProjectionBundle.thomScale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.thomScale

#check TopComb.ComplexProjectionBundle.pointThom_complex
/-- info: 'TopComb.ComplexProjectionBundle.pointThom_complex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom_complex

#check TopComb.ComplexProjectionBundle.pointThom_ne_zero
/-- info: 'TopComb.ComplexProjectionBundle.pointThom_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.pointThom_ne_zero

#check TopComb.ComplexProjectionBundle.thomScale_ne_zero
/-- info: 'TopComb.ComplexProjectionBundle.thomScale_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.thomScale_ne_zero

#check TopComb.ComplexProjectionBundle.exists_pointThom_eq
/-- info: 'TopComb.ComplexProjectionBundle.exists_pointThom_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_pointThom_eq

#check TopComb.ComplexProjectionBundle.HasRank.joined_of_pt_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.joined_of_pt_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.joined_of_pt_eq

#check TopComb.ComplexProjectionBundle.exists_joined_of_path
/-- info: 'TopComb.ComplexProjectionBundle.exists_joined_of_path'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_joined_of_path

#check TopComb.ComplexProjectionBundle.exists_joined
/-- info: 'TopComb.ComplexProjectionBundle.exists_joined'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_joined

#check TopComb.ComplexProjectionBundle.HasRank.pathConnectedSpace_sph
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.pathConnectedSpace_sph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.pathConnectedSpace_sph

#check TopComb.ComplexProjectionBundle.HasRank.finiteDimensional_projective
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.finiteDimensional_projective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.finiteDimensional_projective

#check TopComb.IsSplittingMap
/-- info: 'TopComb.IsSplittingMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSplittingMap

#check TopComb.IsSplittingMap.id
/-- info: 'TopComb.IsSplittingMap.id'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSplittingMap.id

#check TopComb.IsSplittingMap.comp
/-- info: 'TopComb.IsSplittingMap.comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSplittingMap.comp

#check TopComb.IsSplittingMap.evenMap_injective
/-- info: 'TopComb.IsSplittingMap.evenMap_injective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSplittingMap.evenMap_injective

#check TopComb.ComplexProjectionBundle.compactSpace_sph
/-- info: 'TopComb.ComplexProjectionBundle.compactSpace_sph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.compactSpace_sph

#check TopComb.ComplexProjectionBundle.HasRank.isConnected_pt_preimage
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.isConnected_pt_preimage'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.isConnected_pt_preimage

#check TopComb.ComplexProjectionBundle.HasRank.connectedSpace_sph
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.connectedSpace_sph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.connectedSpace_sph

#check TopComb.ComplexProjectionBundle.HasRank.isSplittingMap_toBase
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.isSplittingMap_toBase'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.isSplittingMap_toBase

#check TopComb.ComplexProjectionBundle.fiber_tautLine_le
/-- info: 'TopComb.ComplexProjectionBundle.fiber_tautLine_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.fiber_tautLine_le

#check TopComb.ComplexProjectionBundle.HasRank.exists_isLineSum
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_isLineSum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_isLineSum

#check TopComb.ComplexProjectionBundle.exists_isLineSum_pair
/-- info: 'TopComb.ComplexProjectionBundle.exists_isLineSum_pair'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.exists_isLineSum_pair

#check TopComb.IndexClasses.cclsSeries
/-- info: 'TopComb.IndexClasses.cclsSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cclsSeries

#check TopComb.IndexClasses.cclsSeries_comp
/-- info: 'TopComb.IndexClasses.cclsSeries_comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cclsSeries_comp

#check TopComb.IndexClasses.cclsSeries_one
/-- info: 'TopComb.IndexClasses.cclsSeries_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cclsSeries_one

#check TopComb.IndexClasses.cclsSeries_add
/-- info: 'TopComb.IndexClasses.cclsSeries_add'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cclsSeries_add

#check TopComb.IndexClasses.exists_cclsSeries_sum
/-- info: 'TopComb.IndexClasses.exists_cclsSeries_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_cclsSeries_sum

#check TopComb.IndexClasses.ext_pr
/-- info: 'TopComb.IndexClasses.ext_pr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ext_pr

#check TopComb.IndexClasses.exists_lineMap
/-- info: 'TopComb.IndexClasses.exists_lineMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_lineMap

#check TopComb.IndexClasses.evenClass_cupPow
/-- info: 'TopComb.IndexClasses.evenClass_cupPow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.evenClass_cupPow

#check TopComb.IndexClasses.smul_pow_eq
/-- info: 'TopComb.IndexClasses.smul_pow_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.smul_pow_eq

#check TopComb.IndexClasses.cclsSeries_line
/-- info: 'TopComb.IndexClasses.cclsSeries_line'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cclsSeries_line

#check TopComb.IndexClasses.exists_characteristicSeries
/-- info: 'TopComb.IndexClasses.exists_characteristicSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_characteristicSeries

#check TopComb.IndexClasses.logCoeff_of_inv
/-- info: 'TopComb.IndexClasses.logCoeff_of_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.logCoeff_of_inv

#check TopComb.IndexClasses.mapBundle
/-- info: 'TopComb.IndexClasses.mapBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.mapBundle

#check TopComb.IndexClasses.adjoint_isometry
/-- info: 'TopComb.IndexClasses.adjoint_isometry'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.adjoint_isometry

#check TopComb.IndexClasses.toMapBundle
/-- info: 'TopComb.IndexClasses.toMapBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.toMapBundle

#check TopComb.IndexClasses.hasRank_mapBundle
/-- info: 'TopComb.IndexClasses.hasRank_mapBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasRank_mapBundle

#check TopComb.IndexClasses.ccls_mapBundle
/-- info: 'TopComb.IndexClasses.ccls_mapBundle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ccls_mapBundle

#check TopComb.IndexClasses.evenClass_ccls_of_powerSum_eq_zero
/-- info: 'TopComb.IndexClasses.evenClass_ccls_of_powerSum_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.evenClass_ccls_of_powerSum_eq_zero

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_congr
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_congr

#check TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq_of_id
/-- info: 'TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq_of_id'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.FiberMap.evenPowerSum_eq_of_id

#check TopComb.ComplexProjectionBundle.tensorTwistingSwap
/-- info: 'TopComb.ComplexProjectionBundle.tensorTwistingSwap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.tensorTwistingSwap

#check TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_tensor
/-- info: 'TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_tensor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.IsLineSum.evenPowerSum_tensor

#check TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_tensor
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_tensor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.evenPowerSum_tensor

#check TopComb.KTheory.tensorOp
/-- info: 'TopComb.KTheory.tensorOp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.tensorOp

#check TopComb.KTheory.tensorOp_tmul
/-- info: 'TopComb.KTheory.tensorOp_tmul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.tensorOp_tmul

#check TopComb.KTheory.tensorOp_injective
/-- info: 'TopComb.KTheory.tensorOp_injective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.tensorOp_injective

#check TopComb.KTheory.Proj.kronMap
/-- info: 'TopComb.KTheory.Proj.kronMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.kronMap

#check TopComb.KTheory.Proj.evenPowerSum_kron
/-- info: 'TopComb.KTheory.Proj.evenPowerSum_kron'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.evenPowerSum_kron
