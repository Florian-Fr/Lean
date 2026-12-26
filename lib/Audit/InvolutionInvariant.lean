module

import TopComb.InvolutionInvariant.LocalSigns
import TopComb.InvolutionInvariant.NormalGerms
import TopComb.InvolutionInvariant.AbsoluteEvaluation
import TopComb.InvolutionInvariant.NormalCoordinates
import TopComb.InvolutionInvariant.InducedOrientations
import TopComb.InvolutionInvariant.EndEvaluation
import TopComb.InvolutionInvariant.PointGerms
import TopComb.InvolutionInvariant.FrameClasses
import TopComb.InvolutionInvariant.ChartValues
import TopComb.InvolutionInvariant.NormalOrientations
import TopComb.InvolutionInvariant.NormalProducts
import TopComb.InvolutionInvariant.NormalFrames
import TopComb.InvolutionInvariant.SectionGerms
import TopComb.InvolutionInvariant.TripleGerms
import TopComb.InvolutionInvariant.SectionDerivatives
import TopComb.InvolutionInvariant.SectionCoordinates
import TopComb.InvolutionInvariant.SectionValues
import TopComb.InvolutionInvariant.StratumIndex
import TopComb.InvolutionInvariant.TubeCoordinates
import TopComb.InvolutionInvariant.TubeSigns
import TopComb.InvolutionInvariant.InteriorSigns
import TopComb.InvolutionInvariant.ZeroSetFunctionals
import TopComb.InvolutionInvariant.Fillings
import TopComb.InvolutionInvariant.StratumVanishing
import TopComb.InvolutionInvariant.TubeValues
import TopComb.InvolutionInvariant.IntegralClasses
import TopComb.InvolutionInvariant.ZeroSetParts
import TopComb.InvolutionInvariant.CollarStrata
import TopComb.InvolutionInvariant.FieldChanges

/-! # Axiom audit of the library: the zero sets of normal fields and the index of involutions

Prints the main statements of `TopComb.InvolutionInvariant` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionInvariant.lean`. -/

#check TopComb.InvolutionInvariant.subsingleton_absH_compl_singleton
/-- info: 'TopComb.InvolutionInvariant.subsingleton_absH_compl_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.subsingleton_absH_compl_singleton

#check TopComb.InvolutionInvariant.absH_ext_of_isClopen
/-- info: 'TopComb.InvolutionInvariant.absH_ext_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absH_ext_of_isClopen

#check TopComb.InvolutionInvariant.exists_toAbs_eq_of_component
/-- info: 'TopComb.InvolutionInvariant.exists_toAbs_eq_of_component' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_toAbs_eq_of_component

#check TopComb.InvolutionInvariant.exists_extension_of_isClopen
/-- info: 'TopComb.InvolutionInvariant.exists_extension_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_extension_of_isClopen

#check TopComb.InvolutionInvariant.cupIndex_eq_of_localSigns
/-- info: 'TopComb.InvolutionInvariant.cupIndex_eq_of_localSigns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cupIndex_eq_of_localSigns

#check TopComb.InvolutionInvariant.eventually_segment_eq_zero
/-- info: 'TopComb.InvolutionInvariant.eventually_segment_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_segment_eq_zero

#check TopComb.InvolutionInvariant.exists_isOpenEmbedding_model
/-- info: 'TopComb.InvolutionInvariant.exists_isOpenEmbedding_model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_isOpenEmbedding_model

#check TopComb.InvolutionInvariant.mem_or_of_retraction
/-- info: 'TopComb.InvolutionInvariant.mem_or_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mem_or_of_retraction

#check TopComb.InvolutionInvariant.exists_germClass_eq
/-- info: 'TopComb.InvolutionInvariant.exists_germClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_germClass_eq

#check TopComb.InvolutionInvariant.localValue_germClass_eq
/-- info: 'TopComb.InvolutionInvariant.localValue_germClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_germClass_eq

#check TopComb.InvolutionInvariant.cycleValue_eq_zero
/-- info: 'TopComb.InvolutionInvariant.cycleValue_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cycleValue_eq_zero

#check TopComb.InvolutionInvariant.cycleValue_add
/-- info: 'TopComb.InvolutionInvariant.cycleValue_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cycleValue_add

#check TopComb.InvolutionInvariant.cycleValue_congr
/-- info: 'TopComb.InvolutionInvariant.cycleValue_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cycleValue_congr

#check TopComb.InvolutionInvariant.absEval_eq
/-- info: 'TopComb.InvolutionInvariant.absEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absEval_eq

#check TopComb.InvolutionInvariant.absEval_absPull
/-- info: 'TopComb.InvolutionInvariant.absEval_absPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absEval_absPull

#check TopComb.InvolutionInvariant.isChainOf_neg
/-- info: 'TopComb.InvolutionInvariant.isChainOf_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isChainOf_neg

#check TopComb.InvolutionInvariant.absEval_toAbs
/-- info: 'TopComb.InvolutionInvariant.absEval_toAbs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absEval_toAbs

#check TopComb.InvolutionInvariant.absEval_toAbs_eq_pairEval
/-- info: 'TopComb.InvolutionInvariant.absEval_toAbs_eq_pairEval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absEval_toAbs_eq_pairEval

#check TopComb.InvolutionInvariant.exists_dual
/-- info: 'TopComb.InvolutionInvariant.exists_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_dual

#check TopComb.InvolutionInvariant.exists_eq_smul_of_ne_zero
/-- info: 'TopComb.InvolutionInvariant.exists_eq_smul_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_eq_smul_of_ne_zero

#check TopComb.InvolutionInvariant.exists_det_ne_zero
/-- info: 'TopComb.InvolutionInvariant.exists_det_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_det_ne_zero

#check TopComb.InvolutionInvariant.exists_det_pos
/-- info: 'TopComb.InvolutionInvariant.exists_det_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_det_pos

#check TopComb.InvolutionInvariant.hasStrictFDerivAt_extChartAt
/-- info: 'TopComb.InvolutionInvariant.hasStrictFDerivAt_extChartAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.hasStrictFDerivAt_extChartAt

#check TopComb.InvolutionInvariant.eventually_segment_of_mvfderiv
/-- info: 'TopComb.InvolutionInvariant.eventually_segment_of_mvfderiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_segment_of_mvfderiv

#check TopComb.InvolutionInvariant.NormalCoordinates.mem_of_coordMap
/-- info: 'TopComb.InvolutionInvariant.NormalCoordinates.mem_of_coordMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.NormalCoordinates.mem_of_coordMap

#check TopComb.InvolutionInvariant.NormalCoordinates.singleton_subset
/-- info: 'TopComb.InvolutionInvariant.NormalCoordinates.singleton_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.NormalCoordinates.singleton_subset

#check TopComb.InvolutionInvariant.NormalCoordinates.surjective_mvfderiv
/-- info: 'TopComb.InvolutionInvariant.NormalCoordinates.surjective_mvfderiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.NormalCoordinates.surjective_mvfderiv

#check TopComb.InvolutionInvariant.NormalCoordinates.localValue_eq_of_deriv
/-- info: 'TopComb.InvolutionInvariant.NormalCoordinates.localValue_eq_of_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.NormalCoordinates.localValue_eq_of_deriv

#check TopComb.InvolutionInvariant.exists_squareClass_eq
/-- info: 'TopComb.InvolutionInvariant.exists_squareClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_squareClass_eq

#check TopComb.InvolutionInvariant.HasInducedSigns.exists_eq
/-- info: 'TopComb.InvolutionInvariant.HasInducedSigns.exists_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasInducedSigns.exists_eq

#check TopComb.InvolutionInvariant.HasInducedSigns.exists_pos
/-- info: 'TopComb.InvolutionInvariant.HasInducedSigns.exists_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasInducedSigns.exists_pos

#check TopComb.InvolutionInvariant.HasInducedSigns.cupIndex_eq
/-- info: 'TopComb.InvolutionInvariant.HasInducedSigns.cupIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasInducedSigns.cupIndex_eq

#check TopComb.InvolutionInvariant.IsInducedOrientation.unique
/-- info: 'TopComb.InvolutionInvariant.IsInducedOrientation.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInducedOrientation.unique

#check TopComb.InvolutionInvariant.inside_or_inside
/-- info: 'TopComb.InvolutionInvariant.inside_or_inside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.inside_or_inside

#check TopComb.InvolutionInvariant.not_inside_of_disjoint
/-- info: 'TopComb.InvolutionInvariant.not_inside_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.not_inside_of_disjoint

#check TopComb.InvolutionInvariant.collarCochain_push
/-- info: 'TopComb.InvolutionInvariant.collarCochain_push' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.collarCochain_push

#check TopComb.InvolutionInvariant.collarCochain_eq_zero
/-- info: 'TopComb.InvolutionInvariant.collarCochain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.collarCochain_eq_zero

#check TopComb.InvolutionInvariant.collarCochain_slice
/-- info: 'TopComb.InvolutionInvariant.collarCochain_slice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.collarCochain_slice

#check TopComb.InvolutionInvariant.vanishesOn_collarCochain
/-- info: 'TopComb.InvolutionInvariant.vanishesOn_collarCochain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.vanishesOn_collarCochain

#check TopComb.InvolutionInvariant.eq_neg_pairPull
/-- info: 'TopComb.InvolutionInvariant.eq_neg_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eq_neg_pairPull

#check TopComb.InvolutionInvariant.endFunctional_pairPull_comap
/-- info: 'TopComb.InvolutionInvariant.endFunctional_pairPull_comap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.endFunctional_pairPull_comap

#check TopComb.InvolutionInvariant.endEval_eq_of_hasBoundaryValue
/-- info: 'TopComb.InvolutionInvariant.endEval_eq_of_hasBoundaryValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.endEval_eq_of_hasBoundaryValue

#check TopComb.InvolutionInvariant.endEval_eq_absEval
/-- info: 'TopComb.InvolutionInvariant.endEval_eq_absEval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.endEval_eq_absEval

#check TopComb.InvolutionInvariant.mapsTo_of_forall
/-- info: 'TopComb.InvolutionInvariant.mapsTo_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mapsTo_of_forall

#check TopComb.InvolutionInvariant.localValue_pointGerm_eq
/-- info: 'TopComb.InvolutionInvariant.localValue_pointGerm_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_pointGerm_eq

#check TopComb.InvolutionInvariant.mapsTo_equiv
/-- info: 'TopComb.InvolutionInvariant.mapsTo_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mapsTo_equiv

#check TopComb.InvolutionInvariant.localValue_pointGerm_linear
/-- info: 'TopComb.InvolutionInvariant.localValue_pointGerm_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_pointGerm_linear

#check TopComb.InvolutionInvariant.localValue_pointGerm_of_mvfderiv
/-- info: 'TopComb.InvolutionInvariant.localValue_pointGerm_of_mvfderiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_pointGerm_of_mvfderiv

#check TopComb.InvolutionInvariant.localValue_translate
/-- info: 'TopComb.InvolutionInvariant.localValue_translate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_translate

#check TopComb.InvolutionInvariant.IsFrameOrientation.coe_equiv
/-- info: 'TopComb.InvolutionInvariant.IsFrameOrientation.coe_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsFrameOrientation.coe_equiv

#check TopComb.InvolutionInvariant.IsFrameOrientation.exists_class
/-- info: 'TopComb.InvolutionInvariant.IsFrameOrientation.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsFrameOrientation.exists_class

#check TopComb.InvolutionInvariant.IsFrameOrientation.exists_comp_eq
/-- info: 'TopComb.InvolutionInvariant.IsFrameOrientation.exists_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsFrameOrientation.exists_comp_eq

#check TopComb.InvolutionInvariant.IsFrameOrientation.pairPull_fibreMap_comp
/-- info: 'TopComb.InvolutionInvariant.IsFrameOrientation.pairPull_fibreMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsFrameOrientation.pairPull_fibreMap_comp

#check TopComb.InvolutionInvariant.IsFrameOrientation.isFibrewiseNonzero
/-- info: 'TopComb.InvolutionInvariant.IsFrameOrientation.isFibrewiseNonzero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsFrameOrientation.isFibrewiseNonzero

#check TopComb.InvolutionInvariant.pointFunctional_eq
/-- info: 'TopComb.InvolutionInvariant.pointFunctional_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pointFunctional_eq

#check TopComb.InvolutionInvariant.isOrientationFamily_pointFunctional
/-- info: 'TopComb.InvolutionInvariant.isOrientationFamily_pointFunctional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isOrientationFamily_pointFunctional

#check TopComb.InvolutionInvariant.centredChart_eq_zero
/-- info: 'TopComb.InvolutionInvariant.centredChart_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.centredChart_eq_zero

#check TopComb.InvolutionInvariant.singleton_compl_subset
/-- info: 'TopComb.InvolutionInvariant.singleton_compl_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.singleton_compl_subset

#check TopComb.InvolutionInvariant.localValue_ne_zero
/-- info: 'TopComb.InvolutionInvariant.localValue_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_ne_zero

#check TopComb.InvolutionInvariant.chartValue_smul
/-- info: 'TopComb.InvolutionInvariant.chartValue_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.chartValue_smul

#check TopComb.InvolutionInvariant.chartValue_ne_zero
/-- info: 'TopComb.InvolutionInvariant.chartValue_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.chartValue_ne_zero

#check TopComb.InvolutionInvariant.localValue_eq_chartValue
/-- info: 'TopComb.InvolutionInvariant.localValue_eq_chartValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_eq_chartValue

#check TopComb.InvolutionInvariant.chartValue_pairPull
/-- info: 'TopComb.InvolutionInvariant.chartValue_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.chartValue_pairPull

#check TopComb.InvolutionInvariant.chartValue_eq_of_convex
/-- info: 'TopComb.InvolutionInvariant.chartValue_eq_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.chartValue_eq_of_convex

#check TopComb.InvolutionInvariant.chartValue_eq_chartValue
/-- info: 'TopComb.InvolutionInvariant.chartValue_eq_chartValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.chartValue_eq_chartValue

#check TopComb.InvolutionInvariant.frameDet_comp
/-- info: 'TopComb.InvolutionInvariant.frameDet_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.frameDet_comp

#check TopComb.InvolutionInvariant.frameDet_comp_right
/-- info: 'TopComb.InvolutionInvariant.frameDet_comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.frameDet_comp_right

#check TopComb.InvolutionInvariant.frameDet_comp_left
/-- info: 'TopComb.InvolutionInvariant.frameDet_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.frameDet_comp_left

#check TopComb.InvolutionInvariant.bijective_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.bijective_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.bijective_of_frameDet

#check TopComb.InvolutionInvariant.exists_frameDet_pos
/-- info: 'TopComb.InvolutionInvariant.exists_frameDet_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_frameDet_pos

#check TopComb.InvolutionInvariant.continuousAt_frameDet
/-- info: 'TopComb.InvolutionInvariant.continuousAt_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.continuousAt_frameDet

#check TopComb.InvolutionInvariant.mul_pos_of_sign
/-- info: 'TopComb.InvolutionInvariant.mul_pos_of_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mul_pos_of_sign

#check TopComb.InvolutionInvariant.eventually_sign_mul_chartValue
/-- info: 'TopComb.InvolutionInvariant.eventually_sign_mul_chartValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_sign_mul_chartValue

#check TopComb.InvolutionInvariant.exists_mvfderiv_eq
/-- info: 'TopComb.InvolutionInvariant.exists_mvfderiv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_mvfderiv_eq

#check TopComb.InvolutionInvariant.eventually_exists_frame
/-- info: 'TopComb.InvolutionInvariant.eventually_exists_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_exists_frame

#check TopComb.InvolutionInvariant.sign_frameDet
/-- info: 'TopComb.InvolutionInvariant.sign_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.sign_frameDet

#check TopComb.InvolutionInvariant.exists_pos_localValue_relCup
/-- info: 'TopComb.InvolutionInvariant.exists_pos_localValue_relCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_pos_localValue_relCup

#check TopComb.InvolutionInvariant.injective_right_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.injective_right_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.injective_right_of_frameDet

#check TopComb.InvolutionInvariant.exists_eq_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.exists_eq_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_eq_of_frameDet

#check TopComb.InvolutionInvariant.det_pos_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.det_pos_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.det_pos_of_frameDet

#check TopComb.InvolutionInvariant.exists_comp_eq_of_range
/-- info: 'TopComb.InvolutionInvariant.exists_comp_eq_of_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_comp_eq_of_range

#check TopComb.InvolutionInvariant.exists_eq_of_finrank
/-- info: 'TopComb.InvolutionInvariant.exists_eq_of_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_eq_of_finrank

#check TopComb.InvolutionInvariant.continuous_tripleFrame
/-- info: 'TopComb.InvolutionInvariant.continuous_tripleFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.continuous_tripleFrame

#check TopComb.InvolutionInvariant.injective_tripleFrame
/-- info: 'TopComb.InvolutionInvariant.injective_tripleFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.injective_tripleFrame

#check TopComb.InvolutionInvariant.det_pos_of_tripleFrame
/-- info: 'TopComb.InvolutionInvariant.det_pos_of_tripleFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.det_pos_of_tripleFrame

#check TopComb.InvolutionInvariant.continuousAt_normalProj_comp
/-- info: 'TopComb.InvolutionInvariant.continuousAt_normalProj_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.continuousAt_normalProj_comp

#check TopComb.InvolutionInvariant.continuousAt_fderiv_comp
/-- info: 'TopComb.InvolutionInvariant.continuousAt_fderiv_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.continuousAt_fderiv_comp

#check TopComb.InvolutionInvariant.eventually_exists_normal
/-- info: 'TopComb.InvolutionInvariant.eventually_exists_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_exists_normal

#check TopComb.InvolutionInvariant.eventually_mem_normalFrames
/-- info: 'TopComb.InvolutionInvariant.eventually_mem_normalFrames' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_mem_normalFrames

#check TopComb.InvolutionInvariant.isFrameOrientation_normalFrames
/-- info: 'TopComb.InvolutionInvariant.isFrameOrientation_normalFrames' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isFrameOrientation_normalFrames

#check TopComb.InvolutionInvariant.exists_section_germ
/-- info: 'TopComb.InvolutionInvariant.exists_section_germ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_section_germ

#check TopComb.InvolutionInvariant.timesClass_ne_zero
/-- info: 'TopComb.InvolutionInvariant.timesClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.timesClass_ne_zero

#check TopComb.InvolutionInvariant.forall_mem_compl_zero_triple
/-- info: 'TopComb.InvolutionInvariant.forall_mem_compl_zero_triple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.forall_mem_compl_zero_triple

#check TopComb.InvolutionInvariant.tripleClass_ne_zero
/-- info: 'TopComb.InvolutionInvariant.tripleClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.tripleClass_ne_zero

#check TopComb.InvolutionInvariant.exists_tripleClass_eq
/-- info: 'TopComb.InvolutionInvariant.exists_tripleClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_tripleClass_eq

#check TopComb.InvolutionInvariant.exists_relCup_assoc
/-- info: 'TopComb.InvolutionInvariant.exists_relCup_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_relCup_assoc

#check TopComb.InvolutionInvariant.exists_toOpen_eq_pointGerm
/-- info: 'TopComb.InvolutionInvariant.exists_toOpen_eq_pointGerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_toOpen_eq_pointGerm

#check TopComb.InvolutionInvariant.exists_germ_assoc
/-- info: 'TopComb.InvolutionInvariant.exists_germ_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_germ_assoc

#check TopComb.InvolutionInvariant.fderiv_comp_fderiv_retr
/-- info: 'TopComb.InvolutionInvariant.fderiv_comp_fderiv_retr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.fderiv_comp_fderiv_retr

#check TopComb.InvolutionInvariant.mvfderiv_mfderiv_retr
/-- info: 'TopComb.InvolutionInvariant.mvfderiv_mfderiv_retr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mvfderiv_mfderiv_retr

#check TopComb.InvolutionInvariant.fderiv_normalSection
/-- info: 'TopComb.InvolutionInvariant.fderiv_normalSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.fderiv_normalSection

#check TopComb.InvolutionInvariant.fderiv_normalSection_coord
/-- info: 'TopComb.InvolutionInvariant.fderiv_normalSection_coord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.fderiv_normalSection_coord

#check TopComb.InvolutionInvariant.exists_factor
/-- info: 'TopComb.InvolutionInvariant.exists_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_factor

#check TopComb.InvolutionInvariant.exists_normalFrame
/-- info: 'TopComb.InvolutionInvariant.exists_normalFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_normalFrame

#check TopComb.InvolutionInvariant.hasFDerivAt_tubeCoord
/-- info: 'TopComb.InvolutionInvariant.hasFDerivAt_tubeCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.hasFDerivAt_tubeCoord

#check TopComb.InvolutionInvariant.hasFDerivAt_frameSection
/-- info: 'TopComb.InvolutionInvariant.hasFDerivAt_frameSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.hasFDerivAt_frameSection

#check TopComb.InvolutionInvariant.eventually_segment_section
/-- info: 'TopComb.InvolutionInvariant.eventually_segment_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.eventually_segment_section

#check TopComb.InvolutionInvariant.localValue_relCup_eq
/-- info: 'TopComb.InvolutionInvariant.localValue_relCup_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_relCup_eq

#check TopComb.InvolutionInvariant.gysinFunctional_eq_localValue
/-- info: 'TopComb.InvolutionInvariant.gysinFunctional_eq_localValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.gysinFunctional_eq_localValue

#check TopComb.InvolutionInvariant.exists_coord_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.exists_coord_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_coord_of_frameDet

#check TopComb.InvolutionInvariant.injective_left_of_frameDet
/-- info: 'TopComb.InvolutionInvariant.injective_left_of_frameDet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.injective_left_of_frameDet

#check TopComb.InvolutionInvariant.exists_pos_localValue_tubeCoord
/-- info: 'TopComb.InvolutionInvariant.exists_pos_localValue_tubeCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_pos_localValue_tubeCoord

#check TopComb.InvolutionInvariant.exists_frameSection_eq
/-- info: 'TopComb.InvolutionInvariant.exists_frameSection_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_frameSection_eq

#check TopComb.InvolutionInvariant.exists_gysinFunctional_eq
/-- info: 'TopComb.InvolutionInvariant.exists_gysinFunctional_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_gysinFunctional_eq

#check TopComb.InvolutionInvariant.exists_isOrientationFamily
/-- info: 'TopComb.InvolutionInvariant.exists_isOrientationFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_isOrientationFamily

#check TopComb.InvolutionInvariant.cupIndex_eq_zero_of_factor
/-- info: 'TopComb.InvolutionInvariant.cupIndex_eq_zero_of_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cupIndex_eq_zero_of_factor

#check TopComb.InvolutionInvariant.exists_homeomorph_image
/-- info: 'TopComb.InvolutionInvariant.exists_homeomorph_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_homeomorph_image

#check TopComb.InvolutionInvariant.pairPull_equiv_ne_zero
/-- info: 'TopComb.InvolutionInvariant.pairPull_equiv_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_equiv_ne_zero

#check TopComb.InvolutionInvariant.exists_isTransverseZeroSet_subset
/-- info: 'TopComb.InvolutionInvariant.exists_isTransverseZeroSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_isTransverseZeroSet_subset

#check TopComb.InvolutionInvariant.exists_bundleClass
/-- info: 'TopComb.InvolutionInvariant.exists_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_bundleClass

#check TopComb.InvolutionInvariant.exists_class_ne_zero
/-- info: 'TopComb.InvolutionInvariant.exists_class_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_class_ne_zero

#check TopComb.InvolutionInvariant.cupIndex_eq_zero_of_retraction
/-- info: 'TopComb.InvolutionInvariant.cupIndex_eq_zero_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cupIndex_eq_zero_of_retraction

#check TopComb.InvolutionInvariant.det_pos_of_form
/-- info: 'TopComb.InvolutionInvariant.det_pos_of_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.det_pos_of_form

#check TopComb.InvolutionInvariant.exists_det_pos_of_inner
/-- info: 'TopComb.InvolutionInvariant.exists_det_pos_of_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_det_pos_of_inner

#check TopComb.InvolutionInvariant.exists_curve
/-- info: 'TopComb.InvolutionInvariant.exists_curve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_curve

#check TopComb.InvolutionInvariant.apply_mvfderiv_of_forall
/-- info: 'TopComb.InvolutionInvariant.apply_mvfderiv_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.apply_mvfderiv_of_forall

#check TopComb.InvolutionInvariant.inner_mvfderiv_eq
/-- info: 'TopComb.InvolutionInvariant.inner_mvfderiv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.inner_mvfderiv_eq

#check TopComb.InvolutionInvariant.exists_fibre_coordinates
/-- info: 'TopComb.InvolutionInvariant.exists_fibre_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_fibre_coordinates

#check TopComb.InvolutionInvariant.exists_sumDiff
/-- info: 'TopComb.InvolutionInvariant.exists_sumDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_sumDiff

#check TopComb.InvolutionInvariant.exists_normalCoordinates
/-- info: 'TopComb.InvolutionInvariant.exists_normalCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_normalCoordinates

#check TopComb.InvolutionInvariant.relCup_eq_unionCup
/-- info: 'TopComb.InvolutionInvariant.relCup_eq_unionCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.relCup_eq_unionCup

#check TopComb.InvolutionInvariant.pairPull_eq_self_of_det_pos
/-- info: 'TopComb.InvolutionInvariant.pairPull_eq_self_of_det_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_eq_self_of_det_pos

#check TopComb.InvolutionInvariant.pairPull_fibreCoord
/-- info: 'TopComb.InvolutionInvariant.pairPull_fibreCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_fibreCoord

#check TopComb.InvolutionInvariant.tubeClass_eq
/-- info: 'TopComb.InvolutionInvariant.tubeClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.tubeClass_eq

#check TopComb.InvolutionInvariant.exists_pointFunctional_eq
/-- info: 'TopComb.InvolutionInvariant.exists_pointFunctional_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_pointFunctional_eq

#check TopComb.InvolutionInvariant.pairPull_tubeMap_comp
/-- info: 'TopComb.InvolutionInvariant.pairPull_tubeMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_tubeMap_comp

#check TopComb.InvolutionInvariant.pairPull_tubeMap_eq
/-- info: 'TopComb.InvolutionInvariant.pairPull_tubeMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_tubeMap_eq

#check TopComb.InvolutionInvariant.exists_pairPull_tubeMap_eq
/-- info: 'TopComb.InvolutionInvariant.exists_pairPull_tubeMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_pairPull_tubeMap_eq

#check TopComb.InvolutionInvariant.pairPull_tubeMap_relCup
/-- info: 'TopComb.InvolutionInvariant.pairPull_tubeMap_relCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_tubeMap_relCup

#check TopComb.InvolutionInvariant.injective_pairPull_of_point
/-- info: 'TopComb.InvolutionInvariant.injective_pairPull_of_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.injective_pairPull_of_point

#check TopComb.InvolutionInvariant.pairPull_germ
/-- info: 'TopComb.InvolutionInvariant.pairPull_germ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_germ

#check TopComb.InvolutionInvariant.toOpen_eq_germ
/-- info: 'TopComb.InvolutionInvariant.toOpen_eq_germ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.toOpen_eq_germ

#check TopComb.InvolutionInvariant.exists_localValue_tube
/-- info: 'TopComb.InvolutionInvariant.exists_localValue_tube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_localValue_tube

#check TopComb.InvolutionInvariant.zeroSet_interior
/-- info: 'TopComb.InvolutionInvariant.zeroSet_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.zeroSet_interior

#check TopComb.InvolutionInvariant.stratum_interior
/-- info: 'TopComb.InvolutionInvariant.stratum_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.stratum_interior

#check TopComb.InvolutionInvariant.isTransverseField_interior
/-- info: 'TopComb.InvolutionInvariant.isTransverseField_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isTransverseField_interior

#check TopComb.InvolutionInvariant.isRegularZeroSet_interior
/-- info: 'TopComb.InvolutionInvariant.isRegularZeroSet_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isRegularZeroSet_interior

#check TopComb.InvolutionInvariant.pairPull_germClass
/-- info: 'TopComb.InvolutionInvariant.pairPull_germClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairPull_germClass

#check TopComb.InvolutionInvariant.localValue_pairPull
/-- info: 'TopComb.InvolutionInvariant.localValue_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localValue_pairPull

#check TopComb.InvolutionInvariant.pointFunctional_pairPull
/-- info: 'TopComb.InvolutionInvariant.pointFunctional_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pointFunctional_pairPull

#check TopComb.InvolutionInvariant.interiorHomeomorph_apply
/-- info: 'TopComb.InvolutionInvariant.interiorHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.interiorHomeomorph_apply

#check TopComb.InvolutionInvariant.exists_normalCoordinates_push
/-- info: 'TopComb.InvolutionInvariant.exists_normalCoordinates_push' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_normalCoordinates_push

#check TopComb.InvolutionInvariant.HasFamilySigns.hasInducedSigns
/-- info: 'TopComb.InvolutionInvariant.HasFamilySigns.hasInducedSigns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasFamilySigns.hasInducedSigns

#check TopComb.InvolutionInvariant.hasFamilySigns_tube
/-- info: 'TopComb.InvolutionInvariant.hasFamilySigns_tube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.hasFamilySigns_tube

#check TopComb.InvolutionInvariant.hasFamilySigns_rankTube
/-- info: 'TopComb.InvolutionInvariant.hasFamilySigns_rankTube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.hasFamilySigns_rankTube

#check TopComb.InvolutionInvariant.rankTube_toAbs_ne_zero
/-- info: 'TopComb.InvolutionInvariant.rankTube_toAbs_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.rankTube_toAbs_ne_zero

#check TopComb.InvolutionInvariant.exists_homeomorph_rankPart
/-- info: 'TopComb.InvolutionInvariant.exists_homeomorph_rankPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_homeomorph_rankPart

#check TopComb.InvolutionInvariant.compactSpace_zeroPart
/-- info: 'TopComb.InvolutionInvariant.compactSpace_zeroPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.compactSpace_zeroPart

#check TopComb.InvolutionInvariant.exists_hasInducedSigns_rankTube
/-- info: 'TopComb.InvolutionInvariant.exists_hasInducedSigns_rankTube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_hasInducedSigns_rankTube

#check TopComb.InvolutionInvariant.IsInvolutionFilling.mapsTo
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.mapsTo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.mapsTo

#check TopComb.InvolutionInvariant.IsTransverseExtension.zeroSet_subset
/-- info: 'TopComb.InvolutionInvariant.IsTransverseExtension.zeroSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsTransverseExtension.zeroSet_subset

#check TopComb.InvolutionInvariant.IsInvolutionFilling.exists_adaptedTube
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.exists_adaptedTube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.exists_adaptedTube

#check TopComb.InvolutionInvariant.exists_isAdapted_filling
/-- info: 'TopComb.InvolutionInvariant.exists_isAdapted_filling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_isAdapted_filling

#check TopComb.InvolutionInvariant.IsInvolutionFilling.compactSpace_zeroPart
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.compactSpace_zeroPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.compactSpace_zeroPart

#check TopComb.InvolutionInvariant.IsInvolutionFilling.zeroSet_eq_iUnion
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.zeroSet_eq_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.zeroSet_eq_iUnion

#check TopComb.InvolutionInvariant.IsInvolutionFilling.isRegularZeroSet
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.isRegularZeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.isRegularZeroSet

#check TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq

#check TopComb.InvolutionInvariant.IsInvolutionFilling.exists_index_formula
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.exists_index_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.exists_index_formula

#check TopComb.InvolutionInvariant.IsInvolutionFilling.existsUnique_isInducedOrientation
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.existsUnique_isInducedOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.existsUnique_isInducedOrientation

#check TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_sub_eq
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_sub_eq

#check TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq_zero_of_rat
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq_zero_of_rat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.cupIndex_eq_zero_of_rat

#check TopComb.InvolutionInvariant.isSmoothEmbedding_linear_comp
/-- info: 'TopComb.InvolutionInvariant.isSmoothEmbedding_linear_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isSmoothEmbedding_linear_comp

#check TopComb.InvolutionInvariant.exists_isSmoothEmbedding_ge
/-- info: 'TopComb.InvolutionInvariant.exists_isSmoothEmbedding_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_isSmoothEmbedding_ge

#check TopComb.InvolutionInvariant.isEmpty_of_subsingleton_absH
/-- info: 'TopComb.InvolutionInvariant.isEmpty_of_subsingleton_absH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isEmpty_of_subsingleton_absH

#check TopComb.InvolutionInvariant.pushIn_mem_stratum
/-- info: 'TopComb.InvolutionInvariant.pushIn_mem_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pushIn_mem_stratum

#check TopComb.InvolutionInvariant.subsingleton_absH_outside
/-- info: 'TopComb.InvolutionInvariant.subsingleton_absH_outside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.subsingleton_absH_outside

#check TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero_of_subset
/-- info: 'TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero_of_subset

#check TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero
/-- info: 'TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasFamilySigns.cupIndex_eq_zero

#check TopComb.InvolutionInvariant.cupPull_absOne
/-- info: 'TopComb.InvolutionInvariant.cupPull_absOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.cupPull_absOne

#check TopComb.InvolutionInvariant.exists_toAbs_eq_smul_absOne
/-- info: 'TopComb.InvolutionInvariant.exists_toAbs_eq_smul_absOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_toAbs_eq_smul_absOne

#check TopComb.InvolutionInvariant.timesClass_ne_zero_of_ne_one
/-- info: 'TopComb.InvolutionInvariant.timesClass_ne_zero_of_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.timesClass_ne_zero_of_ne_one

#check TopComb.InvolutionInvariant.relCup_tubeCoords_ne_zero
/-- info: 'TopComb.InvolutionInvariant.relCup_tubeCoords_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.relCup_tubeCoords_ne_zero

#check TopComb.InvolutionInvariant.orientedFunctional_toAbs_ne_zero
/-- info: 'TopComb.InvolutionInvariant.orientedFunctional_toAbs_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.orientedFunctional_toAbs_ne_zero

#check TopComb.InvolutionInvariant.absPull_toAbs_ne_zero
/-- info: 'TopComb.InvolutionInvariant.absPull_toAbs_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.absPull_toAbs_ne_zero

#check TopComb.InvolutionInvariant.pairEval_neg
/-- info: 'TopComb.InvolutionInvariant.pairEval_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pairEval_neg

#check TopComb.InvolutionInvariant.isPositiveFor_or_neg
/-- info: 'TopComb.InvolutionInvariant.isPositiveFor_or_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.isPositiveFor_or_neg

#check TopComb.InvolutionInvariant.localOrientation_eq_or_eq_neg
/-- info: 'TopComb.InvolutionInvariant.localOrientation_eq_or_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.localOrientation_eq_or_eq_neg

#check TopComb.InvolutionInvariant.IsPositiveFor.eq
/-- info: 'TopComb.InvolutionInvariant.IsPositiveFor.eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsPositiveFor.eq

#check TopComb.InvolutionInvariant.pos_of_pos
/-- info: 'TopComb.InvolutionInvariant.pos_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.pos_of_pos

#check TopComb.InvolutionInvariant.exists_orientation_of_family
/-- info: 'TopComb.InvolutionInvariant.exists_orientation_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_orientation_of_family

#check TopComb.InvolutionInvariant.exists_orientation_of_finrank_eq_zero
/-- info: 'TopComb.InvolutionInvariant.exists_orientation_of_finrank_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_orientation_of_finrank_eq_zero

#check TopComb.InvolutionInvariant.exists_absHomology_of_functional
/-- info: 'TopComb.InvolutionInvariant.exists_absHomology_of_functional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_absHomology_of_functional

#check TopComb.InvolutionInvariant.HasInducedSigns.exists_isInducedOrientation
/-- info: 'TopComb.InvolutionInvariant.HasInducedSigns.exists_isInducedOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasInducedSigns.exists_isInducedOrientation

#check TopComb.InvolutionInvariant.exists_split_functional
/-- info: 'TopComb.InvolutionInvariant.exists_split_functional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.exists_split_functional

#check TopComb.InvolutionInvariant.HasFamilySigns.of_part
/-- info: 'TopComb.InvolutionInvariant.HasFamilySigns.of_part' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasFamilySigns.of_part

#check TopComb.InvolutionInvariant.invol_param
/-- info: 'TopComb.InvolutionInvariant.invol_param' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.invol_param

#check TopComb.InvolutionInvariant.finrank_normalSpace_proj
/-- info: 'TopComb.InvolutionInvariant.finrank_normalSpace_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.finrank_normalSpace_proj

#check TopComb.InvolutionInvariant.mem_stratum_iff_proj
/-- info: 'TopComb.InvolutionInvariant.mem_stratum_iff_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.mem_stratum_iff_proj

#check TopComb.InvolutionInvariant.subsingleton_absH_collar
/-- info: 'TopComb.InvolutionInvariant.subsingleton_absH_collar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.subsingleton_absH_collar

#check TopComb.InvolutionInvariant.HasFamilySigns.exists_cupIndex_eq
/-- info: 'TopComb.InvolutionInvariant.HasFamilySigns.exists_cupIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.HasFamilySigns.exists_cupIndex_eq

#check TopComb.InvolutionInvariant.IsInvolutionFilling.exists_cupIndex_eq
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.exists_cupIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.exists_cupIndex_eq

#check TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_eq_of_rat
/-- info: 'TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_eq_of_rat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInvariant.IsInvolutionFilling.sum_cupIndex_eq_of_rat
