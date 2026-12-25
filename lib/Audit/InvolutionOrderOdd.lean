module

import TopComb.TransformationGroups.InvolutionOrder.OddBrieskornClass
import TopComb.TransformationGroups.InvolutionOrder.OddBrieskornForm
import TopComb.TransformationGroups.InvolutionOrder.OddChart
import TopComb.TransformationGroups.InvolutionOrder.OddDefiniteForm
import TopComb.TransformationGroups.InvolutionOrder.OddFilling
import TopComb.TransformationGroups.InvolutionOrder.OddFunction
import TopComb.TransformationGroups.InvolutionOrder.OddMayerVietoris
import TopComb.TransformationGroups.InvolutionOrder.OddPairing
import TopComb.TransformationGroups.InvolutionOrder.OddPush
import TopComb.TransformationGroups.InvolutionOrder.OddSectorFunction
import TopComb.TransformationGroups.InvolutionOrder.OddSignChanges
import TopComb.TransformationGroups.InvolutionOrder.OddSums
import TopComb.TransformationGroups.InvolutionOrder.OddTheorem
import TopComb.TransformationGroups.InvolutionOrder.OddTransversality

/-! # Axiom audit of the library: odd functions and involutions with fixed sets of high codimension

Prints the statements on involutions of homotopy spheres with fixed sets of high codimension, used
for Theorem VI.8.6 of Bredon's *Introduction to Compact Transformation Groups*, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/InvolutionOrderOdd.lean`. -/

#check TopComb.Smith.neg_comp_prodLift
/-- info: 'TopComb.Smith.neg_comp_prodLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.neg_comp_prodLift

#check TopComb.Smith.prodLift_snd_fst_comp
/-- info: 'TopComb.Smith.prodLift_snd_fst_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift_snd_fst_comp

#check TopComb.Smith.MVQuad.swap
/-- info: 'TopComb.Smith.MVQuad.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.swap

#check TopComb.Smith.MVQuad.swapMap
/-- info: 'TopComb.Smith.MVQuad.swapMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.swapMap

#check TopComb.Smith.MVQuad.connecting_swap
/-- info: 'TopComb.Smith.MVQuad.connecting_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.connecting_swap

#check TopComb.Cech.comp_neg_comp
/-- info: 'TopComb.Cech.comp_neg_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comp_neg_comp

#check TopComb.Cech.mapsTo_mvQuad_swap
/-- info: 'TopComb.Cech.mapsTo_mvQuad_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_mvQuad_swap

#check TopComb.Cech.mvConnecting_naturality_swap
/-- info: 'TopComb.Cech.mvConnecting_naturality_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvConnecting_naturality_swap

#check TopComb.mapsToMap
/-- info: 'TopComb.mapsToMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsToMap

#check TopComb.closedPairing
/-- info: 'TopComb.closedPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedPairing

#check TopComb.closedPairing_apply
/-- info: 'TopComb.closedPairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedPairing_apply

#check TopComb.PhasedSpace.pairing_eq_closedPairing
/-- info: 'TopComb.PhasedSpace.pairing_eq_closedPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.pairing_eq_closedPairing

#check TopComb.closedPairing_naturality
/-- info: 'TopComb.closedPairing_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedPairing_naturality

#check TopComb.closedPairing_naturality_swap
/-- info: 'TopComb.closedPairing_naturality_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedPairing_naturality_swap

#check TopComb.closedPairing_eq_zero
/-- info: 'TopComb.closedPairing_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedPairing_eq_zero

#check TopComb.hasFlatChart_real
/-- info: 'TopComb.hasFlatChart_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFlatChart_real

#check TopComb.exists_isPush_real
/-- info: 'TopComb.exists_isPush_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPush_real

#check TopComb.coneCollar_nonempty_push
/-- info: 'TopComb.coneCollar_nonempty_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollar_nonempty_push

#check TopComb.rightArc
/-- info: 'TopComb.rightArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightArc

#check TopComb.leftArc
/-- info: 'TopComb.leftArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftArc

#check TopComb.rightArc_union_leftArc
/-- info: 'TopComb.rightArc_union_leftArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightArc_union_leftArc

#check TopComb.upperHalf
/-- info: 'TopComb.upperHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperHalf

#check TopComb.lowerHalf
/-- info: 'TopComb.lowerHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerHalf

#check TopComb.upperHalf_union_lowerHalf
/-- info: 'TopComb.upperHalf_union_lowerHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperHalf_union_lowerHalf

#check TopComb.isClosed_upperHalf
/-- info: 'TopComb.isClosed_upperHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_upperHalf

#check TopComb.isClosed_lowerHalf
/-- info: 'TopComb.isClosed_lowerHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_lowerHalf

#check TopComb.mapsTo_upperHalf
/-- info: 'TopComb.mapsTo_upperHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_upperHalf

#check TopComb.mapsTo_lowerHalf
/-- info: 'TopComb.mapsTo_lowerHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_lowerHalf

#check TopComb.mem_rightArc_iff
/-- info: 'TopComb.mem_rightArc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_rightArc_iff

#check TopComb.mem_leftArc_iff
/-- info: 'TopComb.mem_leftArc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_leftArc_iff

#check TopComb.PhasedSpace.IsGivenBy.mem_right_iff
/-- info: 'TopComb.PhasedSpace.IsGivenBy.mem_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.mem_right_iff

#check TopComb.PhasedSpace.IsGivenBy.mem_left_iff
/-- info: 'TopComb.PhasedSpace.IsGivenBy.mem_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.mem_left_iff

#check TopComb.PhasedCollar.subsingleton_right_of_involution
/-- info: 'TopComb.PhasedCollar.subsingleton_right_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_right_of_involution

#check TopComb.hasFlatChart_of_mfderiv_real
/-- info: 'TopComb.hasFlatChart_of_mfderiv_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFlatChart_of_mfderiv_real

#check TopComb.subsingleton_half_of_involution
/-- info: 'TopComb.subsingleton_half_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_half_of_involution

#check TopComb.oddPerturbation
/-- info: 'TopComb.oddPerturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddPerturbation

#check TopComb.contDiff_oddPerturbation
/-- info: 'TopComb.contDiff_oddPerturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_oddPerturbation

#check TopComb.oddPerturbation_apply_neg
/-- info: 'TopComb.oddPerturbation_apply_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddPerturbation_apply_neg

#check TopComb.fderiv_oddPerturbation
/-- info: 'TopComb.fderiv_oddPerturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_oddPerturbation

#check TopComb.finrank_continuousDual
/-- info: 'TopComb.finrank_continuousDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_continuousDual

#check TopComb.exists_null_set_off_fixed
/-- info: 'TopComb.exists_null_set_off_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_null_set_off_fixed

#check TopComb.measure_image_param_eq_zero
/-- info: 'TopComb.measure_image_param_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.measure_image_param_eq_zero

#check TopComb.exists_null_set_fixed
/-- info: 'TopComb.exists_null_set_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_null_set_fixed

#check TopComb.exists_odd_regular
/-- info: 'TopComb.exists_odd_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_odd_regular

#check TopComb.exists_eq_norm_smul
/-- info: 'TopComb.exists_eq_norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_norm_smul

#check TopComb.exists_cone_projection
/-- info: 'TopComb.exists_cone_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cone_projection

#check TopComb.finrank_fixedSpace_le_of_end
/-- info: 'TopComb.finrank_fixedSpace_le_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedSpace_le_of_end

#check TopComb.exists_odd_extension
/-- info: 'TopComb.exists_odd_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_odd_extension

#check TopComb.subsingleton_half_of_end
/-- info: 'TopComb.subsingleton_half_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_half_of_end

#check TopComb.IsPositivePairing
/-- info: 'TopComb.IsPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPositivePairing

#check TopComb.IsRealRegularAt
/-- info: 'TopComb.IsRealRegularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealRegularAt

#check TopComb.IsRealRegularAt.contMDiffAt_re
/-- info: 'TopComb.IsRealRegularAt.contMDiffAt_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealRegularAt.contMDiffAt_re

#check TopComb.IsRealRegularAt.mul
/-- info: 'TopComb.IsRealRegularAt.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealRegularAt.mul

#check TopComb.IsRealRegularAt.of_comp
/-- info: 'TopComb.IsRealRegularAt.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealRegularAt.of_comp

#check TopComb.IsAdaptedChart.exists_invariant_scale
/-- info: 'TopComb.IsAdaptedChart.exists_invariant_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.exists_invariant_scale

#check TopComb.IsSumGluing.isRealRegularAt_of_eqOn
/-- info: 'TopComb.IsSumGluing.isRealRegularAt_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.isRealRegularAt_of_eqOn

#check TopComb.IsSumGluing.exists_real_regular
/-- info: 'TopComb.IsSumGluing.exists_real_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.exists_real_regular

#check TopComb.IsSumCollapse.pullClass_involution
/-- info: 'TopComb.IsSumCollapse.pullClass_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.pullClass_involution

#check TopComb.IsSumCollapse.isPositivePairing
/-- info: 'TopComb.IsSumCollapse.isPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.isPositivePairing

#check TopComb.PhasedSpace.IsGivenBy.sector_right_eq
/-- info: 'TopComb.PhasedSpace.IsGivenBy.sector_right_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.sector_right_eq

#check TopComb.PhasedSpace.IsGivenBy.sector_left_eq
/-- info: 'TopComb.PhasedSpace.IsGivenBy.sector_left_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.sector_left_eq

#check TopComb.HasPositivePairing
/-- info: 'TopComb.HasPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPositivePairing

#check TopComb.HasPositivePairing.mono
/-- info: 'TopComb.HasPositivePairing.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPositivePairing.mono

#check TopComb.HasPositivePairing.of_chart
/-- info: 'TopComb.HasPositivePairing.of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPositivePairing.of_chart

#check TopComb.HasPositivePairing.not_end
/-- info: 'TopComb.HasPositivePairing.not_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPositivePairing.not_end

#check TopComb.SmoothInvolution.toMap
/-- info: 'TopComb.SmoothInvolution.toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.toMap

#check TopComb.SmoothInvolution.IsPositiveChart.apply_mem_ballCompl
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.apply_mem_ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.apply_mem_ballCompl

#check TopComb.SmoothInvolution.IsSumAlong.hasPositivePairing
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.hasPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.hasPositivePairing

#check TopComb.HomotopySphereInvolution.exists_iterated_hasPositivePairing
/-- info: 'TopComb.HomotopySphereInvolution.exists_iterated_hasPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_iterated_hasPositivePairing

#check TopComb.Brieskorn.signsChangeL
/-- info: 'TopComb.Brieskorn.signsChangeL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChangeL

#check TopComb.Brieskorn.signsChangeL_apply
/-- info: 'TopComb.Brieskorn.signsChangeL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChangeL_apply

#check TopComb.Brieskorn.signsChangeL_mem
/-- info: 'TopComb.Brieskorn.signsChangeL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChangeL_mem

#check TopComb.Brieskorn.signsChange
/-- info: 'TopComb.Brieskorn.signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChange

#check TopComb.Brieskorn.signsChange_apply
/-- info: 'TopComb.Brieskorn.signsChange_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChange_apply

#check TopComb.Brieskorn.coord_signsChange
/-- info: 'TopComb.Brieskorn.coord_signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coord_signsChange

#check TopComb.Brieskorn.signsChange_signsChange
/-- info: 'TopComb.Brieskorn.signsChange_signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChange_signsChange

#check TopComb.Brieskorn.signsChange_eq_iff
/-- info: 'TopComb.Brieskorn.signsChange_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsChange_eq_iff

#check TopComb.Brieskorn.continuous_signsChange
/-- info: 'TopComb.Brieskorn.continuous_signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_signsChange

#check TopComb.Brieskorn.exists_pos_mul
/-- info: 'TopComb.Brieskorn.exists_pos_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_pos_mul

#check TopComb.Brieskorn.exists_signsChange_eq
/-- info: 'TopComb.Brieskorn.exists_signsChange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_signsChange_eq

#check TopComb.Brieskorn.contMDiff_signsChange
/-- info: 'TopComb.Brieskorn.contMDiff_signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contMDiff_signsChange

#check TopComb.Brieskorn.tangentIncl_mfderiv_signsChange
/-- info: 'TopComb.Brieskorn.tangentIncl_mfderiv_signsChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.tangentIncl_mfderiv_signsChange

#check TopComb.Brieskorn.mfderiv_signsChange_eq_iff
/-- info: 'TopComb.Brieskorn.mfderiv_signsChange_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mfderiv_signsChange_eq_iff

#check TopComb.Brieskorn.signsProj
/-- info: 'TopComb.Brieskorn.signsProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsProj

#check TopComb.Brieskorn.defDeriv_of_support
/-- info: 'TopComb.Brieskorn.defDeriv_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_of_support

#check TopComb.Brieskorn.nonempty_fixedOrientation_signs
/-- info: 'TopComb.Brieskorn.nonempty_fixedOrientation_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.nonempty_fixedOrientation_signs

#check TopComb.Brieskorn.defDeriv_circle
/-- info: 'TopComb.Brieskorn.defDeriv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_circle

#check TopComb.Brieskorn.isRealRegularAt_coord
/-- info: 'TopComb.Brieskorn.isRealRegularAt_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isRealRegularAt_coord

#check TopComb.Brieskorn.rot_phase_apply
/-- info: 'TopComb.Brieskorn.rot_phase_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.rot_phase_apply

#check TopComb.Brieskorn.sum_eq_sum_of_pair
/-- info: 'TopComb.Brieskorn.sum_eq_sum_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_eq_sum_of_pair

#check TopComb.Brieskorn.pairRotation
/-- info: 'TopComb.Brieskorn.pairRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pairRotation

#check TopComb.Brieskorn.pairRotation_mem
/-- info: 'TopComb.Brieskorn.pairRotation_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pairRotation_mem

#check TopComb.Brieskorn.signsMap
/-- info: 'TopComb.Brieskorn.signsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsMap

#check TopComb.Brieskorn.homotopic_signsMap_pair
/-- info: 'TopComb.Brieskorn.homotopic_signsMap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.homotopic_signsMap_pair

#check TopComb.Brieskorn.homotopic_signsMap_even
/-- info: 'TopComb.Brieskorn.homotopic_signsMap_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.homotopic_signsMap_even

#check TopComb.Brieskorn.rot_phase_fifteen_pi
/-- info: 'TopComb.Brieskorn.rot_phase_fifteen_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.rot_phase_fifteen_pi

#check TopComb.Brieskorn.homotopic_signsMap_odd
/-- info: 'TopComb.Brieskorn.homotopic_signsMap_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.homotopic_signsMap_odd

#check TopComb.sectorFn
/-- info: 'TopComb.sectorFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorFn

#check TopComb.sectorFn_two
/-- info: 'TopComb.sectorFn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorFn_two

#check TopComb.sectorFn_of_ne
/-- info: 'TopComb.sectorFn_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorFn_of_ne

#check TopComb.continuous_sectorFn
/-- info: 'TopComb.continuous_sectorFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectorFn

#check TopComb.sectorFn_smul
/-- info: 'TopComb.sectorFn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorFn_smul

#check TopComb.two_pi_div_mem
/-- info: 'TopComb.two_pi_div_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pi_div_mem

#check TopComb.pow_of_sectorFn_eq_zero
/-- info: 'TopComb.pow_of_sectorFn_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_of_sectorFn_eq_zero

#check TopComb.exists_polar_of_sectorFn_pos
/-- info: 'TopComb.exists_polar_of_sectorFn_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_polar_of_sectorFn_pos

#check TopComb.exists_int_of_sectorFn_pos
/-- info: 'TopComb.exists_int_of_sectorFn_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_int_of_sectorFn_pos

#check TopComb.sectorArm
/-- info: 'TopComb.sectorArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorArm

#check TopComb.continuous_sectorArm
/-- info: 'TopComb.continuous_sectorArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectorArm

#check TopComb.sectorArm_pow
/-- info: 'TopComb.sectorArm_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorArm_pow

#check TopComb.sectorFn_sectorArm
/-- info: 'TopComb.sectorFn_sectorArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorFn_sectorArm

#check TopComb.nontrivial_fieldCohomology_sphere
/-- info: 'TopComb.nontrivial_fieldCohomology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_fieldCohomology_sphere

#check TopComb.pullClass_eq_zero_of_forall_ne
/-- info: 'TopComb.pullClass_eq_zero_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullClass_eq_zero_of_forall_ne

#check TopComb.Brieskorn.halfMap
/-- info: 'TopComb.Brieskorn.halfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfMap

#check TopComb.Brieskorn.halfMap_apply
/-- info: 'TopComb.Brieskorn.halfMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfMap_apply

#check TopComb.Brieskorn.continuous_halfMap
/-- info: 'TopComb.Brieskorn.continuous_halfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_halfMap

#check TopComb.Brieskorn.halfMap_ne_zero
/-- info: 'TopComb.Brieskorn.halfMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfMap_ne_zero

#check TopComb.Brieskorn.halfSectionAux
/-- info: 'TopComb.Brieskorn.halfSectionAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSectionAux

#check TopComb.Brieskorn.halfSectionAux_self
/-- info: 'TopComb.Brieskorn.halfSectionAux_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSectionAux_self

#check TopComb.Brieskorn.halfSectionAux_of_ne
/-- info: 'TopComb.Brieskorn.halfSectionAux_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSectionAux_of_ne

#check TopComb.Brieskorn.continuous_halfSectionAux
/-- info: 'TopComb.Brieskorn.continuous_halfSectionAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_halfSectionAux

#check TopComb.Brieskorn.halfSectionAux_ne_zero
/-- info: 'TopComb.Brieskorn.halfSectionAux_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSectionAux_ne_zero

#check TopComb.Brieskorn.sum_halfSectionAux
/-- info: 'TopComb.Brieskorn.sum_halfSectionAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_halfSectionAux

#check TopComb.Brieskorn.halfSection
/-- info: 'TopComb.Brieskorn.halfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSection

#check TopComb.Brieskorn.exists_halfSection_apply
/-- info: 'TopComb.Brieskorn.exists_halfSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_halfSection_apply

#check TopComb.Brieskorn.halfSection_spec
/-- info: 'TopComb.Brieskorn.halfSection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSection_spec

#check TopComb.Brieskorn.halfSphereMap
/-- info: 'TopComb.Brieskorn.halfSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfSphereMap

#check TopComb.Brieskorn.halfMap_eq_smul
/-- info: 'TopComb.Brieskorn.halfMap_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfMap_eq_smul

#check TopComb.Brieskorn.pullClass_halfSphereMap_ne_zero
/-- info: 'TopComb.Brieskorn.pullClass_halfSphereMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pullClass_halfSphereMap_ne_zero

#check TopComb.Brieskorn.pullClass_halfSphereMap_restrict
/-- info: 'TopComb.Brieskorn.pullClass_halfSphereMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pullClass_halfSphereMap_restrict

#check TopComb.fifteenExponents
/-- info: 'TopComb.fifteenExponents' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fifteenExponents

#check TopComb.pow_ne_one_of_irreducible
/-- info: 'TopComb.pow_ne_one_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_ne_one_of_irreducible

#check TopComb.eq_zero_of_irreducible
/-- info: 'TopComb.eq_zero_of_irreducible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_irreducible

#check TopComb.exists_sum_fifteenExponents
/-- info: 'TopComb.exists_sum_fifteenExponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_fifteenExponents

#check TopComb.fifteenEntry
/-- info: 'TopComb.fifteenEntry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fifteenEntry

#check TopComb.fifteenEntry_matrix
/-- info: 'TopComb.fifteenEntry_matrix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fifteenEntry_matrix

#check TopComb.sum_fifteenEntry
/-- info: 'TopComb.sum_fifteenEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_fifteenEntry

#check TopComb.fifteenEntry_pos
/-- info: 'TopComb.fifteenEntry_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fifteenEntry_pos

#check TopComb.exists_pos_of_order_fifteen
/-- info: 'TopComb.exists_pos_of_order_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pos_of_order_fifteen

#check TopComb.Brieskorn.homotopic_signsMap
/-- info: 'TopComb.Brieskorn.homotopic_signsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.homotopic_signsMap

#check TopComb.Brieskorn.halfMap_not_pos
/-- info: 'TopComb.Brieskorn.halfMap_not_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.halfMap_not_pos

#check TopComb.Brieskorn.exists_isPositivePairing
/-- info: 'TopComb.Brieskorn.exists_isPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_isPositivePairing

#check TopComb.apply_reflectFirst_of_odd
/-- info: 'TopComb.apply_reflectFirst_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_reflectFirst_of_odd

#check TopComb.exists_norm_eq_one_of_odd
/-- info: 'TopComb.exists_norm_eq_one_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_eq_one_of_odd

#check TopComb.SmoothInvolution.exists_adapted_chart
/-- info: 'TopComb.SmoothInvolution.exists_adapted_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_adapted_chart

#check TopComb.HomotopySphereInvolution.exists_end_of_mk_eq_zero
/-- info: 'TopComb.HomotopySphereInvolution.exists_end_of_mk_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_end_of_mk_eq_zero

#check TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing
/-- info: 'TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing

#check TopComb.Brieskorn.signsInvolution
/-- info: 'TopComb.Brieskorn.signsInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signsInvolution

#check TopComb.Brieskorn.addOrderOf_signsInvolution
/-- info: 'TopComb.Brieskorn.addOrderOf_signsInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.addOrderOf_signsInvolution
