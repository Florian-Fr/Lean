module

import TopComb.MassPartition.MomentCurve.Curve
import TopComb.MassPartition.MomentCurve.Measures
import TopComb.MassPartition.MomentCurve.Zeros
import TopComb.MassPartition.MomentCurve.Classify
import TopComb.MassPartition.MomentCurve.Walls
import TopComb.MassPartition.MomentCurve.Windows
import TopComb.MassPartition.MomentCurve.Chart
import TopComb.MassPartition.MomentCurve.Reference
import TopComb.MassPartition.MomentCurve.AvisRamos
import TopComb.MassPartition.TwoHyperplanes
import TopComb.MassPartition.MomentCurve.SignedCount
import TopComb.MassPartition.MomentCurve.SliceZeros
import TopComb.MassPartition.MomentCurve.RootJacobian
import TopComb.MassPartition.MomentCurve.RootLinear
import TopComb.MassPartition.MomentCurve.Shuffle
import TopComb.MassPartition.MomentCurve.SliceChart
import TopComb.MassPartition.MomentCurve.SliceJacobian
import TopComb.MassPartition.MomentCurve.SliceReference

/-! # Axiom audit of the library: reference maps along the moment curve

Prints the principal statements of `TopComb/MassPartition/MomentCurve/` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/MomentCurve.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

#check TopComb.MassPartition.eval_curvePoly
/-- info: 'TopComb.MassPartition.eval_curvePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eval_curvePoly

#check TopComb.MassPartition.curvePoly_ne_zero
/-- info: 'TopComb.MassPartition.curvePoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.curvePoly_ne_zero

#check TopComb.MassPartition.natDegree_curvePoly_le
/-- info: 'TopComb.MassPartition.natDegree_curvePoly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.natDegree_curvePoly_le

#check TopComb.MassPartition.momentCurve_injective
/-- info: 'TopComb.MassPartition.momentCurve_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.momentCurve_injective

#check TopComb.MassPartition.hypValue_momentCurve
/-- info: 'TopComb.MassPartition.hypValue_momentCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hypValue_momentCurve

#check TopComb.MassPartition.card_curveRoots_le
/-- info: 'TopComb.MassPartition.card_curveRoots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_curveRoots_le

#check TopComb.MassPartition.mem_curveRoots
/-- info: 'TopComb.MassPartition.mem_curveRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.mem_curveRoots

#check TopComb.MassPartition.exists_root_between
/-- info: 'TopComb.MassPartition.exists_root_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_root_between

#check TopComb.MassPartition.sum_measureReal_refRegion
/-- info: 'TopComb.MassPartition.sum_measureReal_refRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sum_measureReal_refRegion

#check TopComb.MassPartition.continuous_refF
/-- info: 'TopComb.MassPartition.continuous_refF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_refF

#check TopComb.MassPartition.isD4Map_ref
/-- info: 'TopComb.MassPartition.isD4Map_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isD4Map_ref

#check TopComb.MassPartition.walsh11_eq
/-- info: 'TopComb.MassPartition.walsh11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.walsh11_eq

#check TopComb.MassPartition.isShielded_ref
/-- info: 'TopComb.MassPartition.isShielded_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isShielded_ref

#check TopComb.MassPartition.ref_not_mem_zeroSet_of_diag
/-- info: 'TopComb.MassPartition.ref_not_mem_zeroSet_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ref_not_mem_zeroSet_of_diag

#check TopComb.MassPartition.three_le_card_rootsIn
/-- info: 'TopComb.MassPartition.three_le_card_rootsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.three_le_card_rootsIn

#check TopComb.MassPartition.interval_structure
/-- info: 'TopComb.MassPartition.interval_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.interval_structure

#check TopComb.MassPartition.measureReal_refRegion_of_threeRoots
/-- info: 'TopComb.MassPartition.measureReal_refRegion_of_threeRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_refRegion_of_threeRoots

#check TopComb.MassPartition.zero_structure
/-- info: 'TopComb.MassPartition.zero_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.zero_structure

#check TopComb.MassPartition.roots_eq_cutSet
/-- info: 'TopComb.MassPartition.roots_eq_cutSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.roots_eq_cutSet

#check TopComb.MassPartition.zero_normalForm
/-- info: 'TopComb.MassPartition.zero_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.zero_normalForm

#check TopComb.MassPartition.measureReal_refRegion_cutSet
/-- info: 'TopComb.MassPartition.measureReal_refRegion_cutSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_refRegion_cutSet

#check TopComb.MassPartition.exists_zero_of_card
/-- info: 'TopComb.MassPartition.exists_zero_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_zero_of_card

#check TopComb.MassPartition.zero_abs_coord
/-- info: 'TopComb.MassPartition.zero_abs_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.zero_abs_coord

#check TopComb.MassPartition.zero_eq_of_midSet_eq
/-- info: 'TopComb.MassPartition.zero_eq_of_midSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.zero_eq_of_midSet_eq

#check TopComb.MassPartition.ncard_zeroSet_inter_region₀
/-- info: 'TopComb.MassPartition.ncard_zeroSet_inter_region₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ncard_zeroSet_inter_region₀

#check TopComb.MassPartition.ref_not_mem_zeroSet_wall
/-- info: 'TopComb.MassPartition.ref_not_mem_zeroSet_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ref_not_mem_zeroSet_wall

#check TopComb.MassPartition.two_mul_card_lowerSets
/-- info: 'TopComb.MassPartition.two_mul_card_lowerSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.two_mul_card_lowerSets

#check TopComb.MassPartition.odd_card_lowerSets
/-- info: 'TopComb.MassPartition.odd_card_lowerSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.odd_card_lowerSets

#check TopComb.MassPartition.sign_coeff_rootPoly
/-- info: 'TopComb.MassPartition.sign_coeff_rootPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_coeff_rootPoly

#check TopComb.MassPartition.wallPoly_ne_zero
/-- info: 'TopComb.MassPartition.wallPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.wallPoly_ne_zero

#check TopComb.MassPartition.eval_wallPoly_eq_zero
/-- info: 'TopComb.MassPartition.eval_wallPoly_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eval_wallPoly_eq_zero

#check TopComb.MassPartition.exists_scale_cutVal_ne
/-- info: 'TopComb.MassPartition.exists_scale_cutVal_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_scale_cutVal_ne

#check TopComb.MassPartition.Intervals.exists_roots_of_inChart
/-- info: 'TopComb.MassPartition.Intervals.exists_roots_of_inChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.Intervals.exists_roots_of_inChart

#check TopComb.MassPartition.Intervals.rootFamily_of_inChart_card
/-- info: 'TopComb.MassPartition.Intervals.rootFamily_of_inChart_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.Intervals.rootFamily_of_inChart_card

#check TopComb.MassPartition.Intervals.rootFamily_of_inChart
/-- info: 'TopComb.MassPartition.Intervals.rootFamily_of_inChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.Intervals.rootFamily_of_inChart

#check TopComb.MassPartition.RootFamily.threeRoots
/-- info: 'TopComb.MassPartition.RootFamily.threeRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.RootFamily.threeRoots

#check TopComb.MassPartition.refPat_bijective
/-- info: 'TopComb.MassPartition.refPat_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refPat_bijective

#check TopComb.MassPartition.RootFamily.measureReal_refRegion
/-- info: 'TopComb.MassPartition.RootFamily.measureReal_refRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.RootFamily.measureReal_refRegion

#check TopComb.MassPartition.RootFamily.inChart_P
/-- info: 'TopComb.MassPartition.RootFamily.inChart_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.RootFamily.inChart_P

#check TopComb.MassPartition.invW_walsh
/-- info: 'TopComb.MassPartition.invW_walsh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.invW_walsh

#check TopComb.MassPartition.walsh_invW
/-- info: 'TopComb.MassPartition.walsh_invW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.walsh_invW

#check TopComb.MassPartition.chartRoots_coordMap
/-- info: 'TopComb.MassPartition.chartRoots_coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.chartRoots_coordMap

#check TopComb.MassPartition.chartInv_coordMap
/-- info: 'TopComb.MassPartition.chartInv_coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.chartInv_coordMap

#check TopComb.MassPartition.coordMap_chartInv
/-- info: 'TopComb.MassPartition.coordMap_chartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.coordMap_chartInv

#check TopComb.MassPartition.isOpen_chartSrc
/-- info: 'TopComb.MassPartition.isOpen_chartSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isOpen_chartSrc

#check TopComb.MassPartition.isOpen_chartTgt
/-- info: 'TopComb.MassPartition.isOpen_chartTgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isOpen_chartTgt

#check TopComb.MassPartition.continuousOn_chartInv
/-- info: 'TopComb.MassPartition.continuousOn_chartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuousOn_chartInv

#check TopComb.MassPartition.exists_chart
/-- info: 'TopComb.MassPartition.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_chart

#check TopComb.MassPartition.isLocalHomeomorphOn_ref
/-- info: 'TopComb.MassPartition.isLocalHomeomorphOn_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isLocalHomeomorphOn_ref

#check TopComb.MassPartition.exists_ref_region₀
/-- info: 'TopComb.MassPartition.exists_ref_region₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_ref_region₀

#check TopComb.MassPartition.exists_ref_region₀_odd
/-- info: 'TopComb.MassPartition.exists_ref_region₀_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_ref_region₀_odd

#check TopComb.MassPartition.EquipartPropK
/-- info: 'TopComb.MassPartition.EquipartPropK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.EquipartPropK

#check TopComb.MassPartition.hypValue_hypPoint
/-- info: 'TopComb.MassPartition.hypValue_hypPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hypValue_hypPoint

#check TopComb.MassPartition.equipartPropK_two_of_equipartProp
/-- info: 'TopComb.MassPartition.equipartPropK_two_of_equipartProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartPropK_two_of_equipartProp

#check TopComb.MassPartition.equipartPropK_two_iff
/-- info: 'TopComb.MassPartition.equipartPropK_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartPropK_two_iff

#check TopComb.MassPartition.rootsBelow_lt
/-- info: 'TopComb.MassPartition.rootsBelow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootsBelow_lt

#check TopComb.MassPartition.le_of_forall_mem_orthant
/-- info: 'TopComb.MassPartition.le_of_forall_mem_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.le_of_forall_mem_orthant

#check TopComb.MassPartition.arcMeasure_apply
/-- info: 'TopComb.MassPartition.arcMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.arcMeasure_apply

#check TopComb.MassPartition.arcMeasure_absolutelyContinuous
/-- info: 'TopComb.MassPartition.arcMeasure_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.arcMeasure_absolutelyContinuous

#check TopComb.MassPartition.tendsto_cond_ball_orthant
/-- info: 'TopComb.MassPartition.tendsto_cond_ball_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.tendsto_cond_ball_orthant

#check TopComb.MassPartition.exists_mem_orthant_of_equipartPropK
/-- info: 'TopComb.MassPartition.exists_mem_orthant_of_equipartPropK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_mem_orthant_of_equipartPropK

#check TopComb.MassPartition.avis_ramos_measure
/-- info: 'TopComb.MassPartition.avis_ramos_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.avis_ramos_measure

#check TopComb.MassPartition.three_mul_le_of_equipartProp
/-- info: 'TopComb.MassPartition.three_mul_le_of_equipartProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.three_mul_le_of_equipartProp

#check TopComb.MassPartition.orthant_comp_swap
/-- info: 'TopComb.MassPartition.orthant_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.orthant_comp_swap

#check TopComb.MassPartition.orthant_diag_eq_empty
/-- info: 'TopComb.MassPartition.orthant_diag_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.orthant_diag_eq_empty

#check TopComb.MassPartition.sum_walshSign_pair
/-- info: 'TopComb.MassPartition.sum_walshSign_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sum_walshSign_pair

#check TopComb.MassPartition.equipartProp_of_exists_zero
/-- info: 'TopComb.MassPartition.equipartProp_of_exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_of_exists_zero

#check TopComb.MassPartition.equipartProp_two_pow
/-- info: 'TopComb.MassPartition.equipartProp_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_two_pow

#check TopComb.MassPartition.equipartProp_two_pow_add_one
/-- info: 'TopComb.MassPartition.equipartProp_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_two_pow_add_one

#check TopComb.MassPartition.delta2
/-- info: 'TopComb.MassPartition.delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.delta2

#check TopComb.MassPartition.equipartProp_delta2
/-- info: 'TopComb.MassPartition.equipartProp_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_delta2

#check TopComb.MassPartition.equipartProp_iff_delta2_le
/-- info: 'TopComb.MassPartition.equipartProp_iff_delta2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_iff_delta2_le

#check TopComb.MassPartition.three_mul_le_delta2
/-- info: 'TopComb.MassPartition.three_mul_le_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.three_mul_le_delta2

#check TopComb.MassPartition.delta2_two_pow
/-- info: 'TopComb.MassPartition.delta2_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.delta2_two_pow

#check TopComb.MassPartition.delta2_two_pow_add_one
/-- info: 'TopComb.MassPartition.delta2_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.delta2_two_pow_add_one

#check TopComb.MassPartition.delta2_two_pow_sub_one
/-- info: 'TopComb.MassPartition.delta2_two_pow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.delta2_two_pow_sub_one

#check TopComb.MassPartition.invCount
/-- info: 'TopComb.MassPartition.invCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.invCount

#check TopComb.MassPartition.signedCount
/-- info: 'TopComb.MassPartition.signedCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedCount

#check TopComb.MassPartition.negOneBinom
/-- info: 'TopComb.MassPartition.negOneBinom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.negOneBinom

#check TopComb.MassPartition.invCount_map_succ
/-- info: 'TopComb.MassPartition.invCount_map_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.invCount_map_succ

#check TopComb.MassPartition.invCount_insert_zero
/-- info: 'TopComb.MassPartition.invCount_insert_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.invCount_insert_zero

#check TopComb.MassPartition.signedCount_succ_succ
/-- info: 'TopComb.MassPartition.signedCount_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedCount_succ_succ

#check TopComb.MassPartition.negOneBinom_succ_succ
/-- info: 'TopComb.MassPartition.negOneBinom_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.negOneBinom_succ_succ

#check TopComb.MassPartition.signedCount_eq
/-- info: 'TopComb.MassPartition.signedCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedCount_eq

#check TopComb.MassPartition.signedCount_two_pow_add_one_eq
/-- info: 'TopComb.MassPartition.signedCount_two_pow_add_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedCount_two_pow_add_one_eq

#check TopComb.MassPartition.signedCount_two_pow_add_one
/-- info: 'TopComb.MassPartition.signedCount_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedCount_two_pow_add_one

#check TopComb.MassPartition.refRegion_X_mul
/-- info: 'TopComb.MassPartition.refRegion_X_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refRegion_X_mul

#check TopComb.MassPartition.eq_X_mul_divX
/-- info: 'TopComb.MassPartition.eq_X_mul_divX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eq_X_mul_divX

#check TopComb.MassPartition.zero_normalForm₁
/-- info: 'TopComb.MassPartition.zero_normalForm₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.zero_normalForm₁

#check TopComb.MassPartition.ref_not_mem_zeroSet_wall₁
/-- info: 'TopComb.MassPartition.ref_not_mem_zeroSet_wall₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ref_not_mem_zeroSet_wall₁

#check TopComb.MassPartition.prodRoots
/-- info: 'TopComb.MassPartition.prodRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.prodRoots

#check TopComb.MassPartition.dProdRoots
/-- info: 'TopComb.MassPartition.dProdRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.dProdRoots

#check TopComb.MassPartition.coefDeriv
/-- info: 'TopComb.MassPartition.coefDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.coefDeriv

#check TopComb.MassPartition.hasFDerivAt_coeff_prodRoots
/-- info: 'TopComb.MassPartition.hasFDerivAt_coeff_prodRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hasFDerivAt_coeff_prodRoots

#check TopComb.MassPartition.contDiff_coeff_prodRoots
/-- info: 'TopComb.MassPartition.contDiff_coeff_prodRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.contDiff_coeff_prodRoots

#check TopComb.MassPartition.eq_zero_of_coeff_dProdRoots
/-- info: 'TopComb.MassPartition.eq_zero_of_coeff_dProdRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eq_zero_of_coeff_dProdRoots

#check TopComb.MassPartition.nrmTail
/-- info: 'TopComb.MassPartition.nrmTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.nrmTail

#check TopComb.MassPartition.tailInv
/-- info: 'TopComb.MassPartition.tailInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.tailInv

#check TopComb.MassPartition.tailInv_nrmTail
/-- info: 'TopComb.MassPartition.tailInv_nrmTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.tailInv_nrmTail

#check TopComb.MassPartition.injective_fderiv_nrmTail
/-- info: 'TopComb.MassPartition.injective_fderiv_nrmTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.injective_fderiv_nrmTail

#check TopComb.MassPartition.lowCoef
/-- info: 'TopComb.MassPartition.lowCoef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.lowCoef

#check TopComb.MassPartition.slc
/-- info: 'TopComb.MassPartition.slc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.slc

#check TopComb.MassPartition.hatP_lowCoef
/-- info: 'TopComb.MassPartition.hatP_lowCoef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hatP_lowCoef

#check TopComb.MassPartition.contDiff_slc
/-- info: 'TopComb.MassPartition.contDiff_slc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.contDiff_slc

#check TopComb.MassPartition.injective_coefDerivs
/-- info: 'TopComb.MassPartition.injective_coefDerivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.injective_coefDerivs

#check TopComb.MassPartition.rootChamber
/-- info: 'TopComb.MassPartition.rootChamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootChamber

#check TopComb.MassPartition.det_fderiv_slc_ne_zero
/-- info: 'TopComb.MassPartition.det_fderiv_slc_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_fderiv_slc_ne_zero

#check TopComb.MassPartition.sign_det_fderiv_slc_eq
/-- info: 'TopComb.MassPartition.sign_det_fderiv_slc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_det_fderiv_slc_eq

#check TopComb.MassPartition.walshChar
/-- info: 'TopComb.MassPartition.walshChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.walshChar

#check TopComb.MassPartition.blockMat
/-- info: 'TopComb.MassPartition.blockMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.blockMat

#check TopComb.MassPartition.grayPat
/-- info: 'TopComb.MassPartition.grayPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.grayPat

#check TopComb.MassPartition.det_blockMat_grayPat
/-- info: 'TopComb.MassPartition.det_blockMat_grayPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_blockMat_grayPat

#check TopComb.MassPartition.Intervals.ref_noflip
/-- info: 'TopComb.MassPartition.Intervals.ref_noflip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.Intervals.ref_noflip

#check TopComb.MassPartition.refPat_succ
/-- info: 'TopComb.MassPartition.refPat_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refPat_succ

#check TopComb.MassPartition.refPat_eq_grayPat
/-- info: 'TopComb.MassPartition.refPat_eq_grayPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refPat_eq_grayPat

#check TopComb.MassPartition.det_blockMat_refPat
/-- info: 'TopComb.MassPartition.det_blockMat_refPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_blockMat_refPat

#check TopComb.MassPartition.blockLin
/-- info: 'TopComb.MassPartition.blockLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.blockLin

#check TopComb.MassPartition.rootLin
/-- info: 'TopComb.MassPartition.rootLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootLin

#check TopComb.MassPartition.chartRoots_eq
/-- info: 'TopComb.MassPartition.chartRoots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.chartRoots_eq

#check TopComb.MassPartition.det_blockLin
/-- info: 'TopComb.MassPartition.det_blockLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_blockLin

#check TopComb.MassPartition.sign_det_rootLin
/-- info: 'TopComb.MassPartition.sign_det_rootLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_det_rootLin

#check TopComb.MassPartition.shuffle
/-- info: 'TopComb.MassPartition.shuffle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.shuffle

#check TopComb.MassPartition.shufflePerm
/-- info: 'TopComb.MassPartition.shufflePerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.shufflePerm

#check TopComb.MassPartition.sign_shufflePerm
/-- info: 'TopComb.MassPartition.sign_shufflePerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_shufflePerm

#check TopComb.MassPartition.det_funCongrLeft
/-- info: 'TopComb.MassPartition.det_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_funCongrLeft

#check TopComb.MassPartition.ownLex
/-- info: 'TopComb.MassPartition.ownLex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ownLex

#check TopComb.MassPartition.prod_own_block
/-- info: 'TopComb.MassPartition.prod_own_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.prod_own_block

#check TopComb.MassPartition.invCount_add
/-- info: 'TopComb.MassPartition.invCount_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.invCount_add

#check TopComb.MassPartition.ownSign_eq
/-- info: 'TopComb.MassPartition.ownSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ownSign_eq

#check TopComb.MassPartition.castPt
/-- info: 'TopComb.MassPartition.castPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.castPt

#check TopComb.MassPartition.isD4Map_castPt
/-- info: 'TopComb.MassPartition.isD4Map_castPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isD4Map_castPt

#check TopComb.MassPartition.isShielded_castPt
/-- info: 'TopComb.MassPartition.isShielded_castPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isShielded_castPt

#check TopComb.MassPartition.castPt_diag
/-- info: 'TopComb.MassPartition.castPt_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.castPt_diag

#check TopComb.MassPartition.continuous_slice₁
/-- info: 'TopComb.MassPartition.continuous_slice₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_slice₁

#check TopComb.MassPartition.isOpen_sliceDom₁
/-- info: 'TopComb.MassPartition.isOpen_sliceDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isOpen_sliceDom₁

#check TopComb.MassPartition.slicePt
/-- info: 'TopComb.MassPartition.slicePt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.slicePt

#check TopComb.MassPartition.slicePt_coords
/-- info: 'TopComb.MassPartition.slicePt_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.slicePt_coords

#check TopComb.MassPartition.sliceRoots
/-- info: 'TopComb.MassPartition.sliceRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceRoots

#check TopComb.MassPartition.sliceInv
/-- info: 'TopComb.MassPartition.sliceInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceInv

#check TopComb.MassPartition.sliceInv_coordMap
/-- info: 'TopComb.MassPartition.sliceInv_coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceInv_coordMap

#check TopComb.MassPartition.sliceCoords
/-- info: 'TopComb.MassPartition.sliceCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceCoords

#check TopComb.MassPartition.sliceCoords_facts
/-- info: 'TopComb.MassPartition.sliceCoords_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceCoords_facts

#check TopComb.MassPartition.slicePt_mem_chartSrc
/-- info: 'TopComb.MassPartition.slicePt_mem_chartSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.slicePt_mem_chartSrc

#check TopComb.MassPartition.sliceZero
/-- info: 'TopComb.MassPartition.sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceZero

#check TopComb.MassPartition.sliceZero_spec
/-- info: 'TopComb.MassPartition.sliceZero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceZero_spec

#check TopComb.MassPartition.rootSplit
/-- info: 'TopComb.MassPartition.rootSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootSplit

#check TopComb.MassPartition.rootSplit_mem_rootChamber
/-- info: 'TopComb.MassPartition.rootSplit_mem_rootChamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootSplit_mem_rootChamber

#check TopComb.MassPartition.assembleEquiv
/-- info: 'TopComb.MassPartition.assembleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.assembleEquiv

#check TopComb.MassPartition.sliceMap
/-- info: 'TopComb.MassPartition.sliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceMap

#check TopComb.MassPartition.assembleEquiv_sliceMap
/-- info: 'TopComb.MassPartition.assembleEquiv_sliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.assembleEquiv_sliceMap

#check TopComb.MassPartition.hasFDerivAt_sliceRoots
/-- info: 'TopComb.MassPartition.hasFDerivAt_sliceRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hasFDerivAt_sliceRoots

#check TopComb.MassPartition.sliceDeriv
/-- info: 'TopComb.MassPartition.sliceDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceDeriv

#check TopComb.MassPartition.hasFDerivAt_sliceMap
/-- info: 'TopComb.MassPartition.hasFDerivAt_sliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hasFDerivAt_sliceMap

#check TopComb.MassPartition.fixedLin
/-- info: 'TopComb.MassPartition.fixedLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.fixedLin

#check TopComb.MassPartition.sliceDerivSl
/-- info: 'TopComb.MassPartition.sliceDerivSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceDerivSl

#check TopComb.MassPartition.det_sliceDerivSl
/-- info: 'TopComb.MassPartition.det_sliceDerivSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_sliceDerivSl

#check TopComb.MassPartition.sliceSign
/-- info: 'TopComb.MassPartition.sliceSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceSign

#check TopComb.MassPartition.sliceSign_eq_or
/-- info: 'TopComb.MassPartition.sliceSign_eq_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceSign_eq_or

#check TopComb.MassPartition.sign_det_sliceDerivSl
/-- info: 'TopComb.MassPartition.sign_det_sliceDerivSl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_det_sliceDerivSl

#check TopComb.MassPartition.refF₁
/-- info: 'TopComb.MassPartition.refF₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refF₁

#check TopComb.MassPartition.refG₁
/-- info: 'TopComb.MassPartition.refG₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refG₁

#check TopComb.MassPartition.sliceRef
/-- info: 'TopComb.MassPartition.sliceRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceRef

#check TopComb.MassPartition.continuous_sliceRef
/-- info: 'TopComb.MassPartition.continuous_sliceRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_sliceRef

#check TopComb.MassPartition.sliceRef_eq_zero_iff
/-- info: 'TopComb.MassPartition.sliceRef_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceRef_eq_zero_iff

#check TopComb.MassPartition.hasFDerivAt_sliceRef
/-- info: 'TopComb.MassPartition.hasFDerivAt_sliceRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hasFDerivAt_sliceRef

#check TopComb.MassPartition.isBounded_sliceDom₁
/-- info: 'TopComb.MassPartition.isBounded_sliceDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isBounded_sliceDom₁

#check TopComb.MassPartition.frontier_sliceDom₁
/-- info: 'TopComb.MassPartition.frontier_sliceDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.frontier_sliceDom₁

#check TopComb.MassPartition.brouwerDegree_sliceRef_eq
/-- info: 'TopComb.MassPartition.brouwerDegree_sliceRef_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.brouwerDegree_sliceRef_eq

#check TopComb.MassPartition.brouwerDegree_sliceRef_two_pow_add_one
/-- info: 'TopComb.MassPartition.brouwerDegree_sliceRef_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.brouwerDegree_sliceRef_two_pow_add_one

#check TopComb.MassPartition.sliceRef_residue
/-- info: 'TopComb.MassPartition.sliceRef_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sliceRef_residue

#check TopComb.MassPartition.isReference₁_ref
/-- info: 'TopComb.MassPartition.isReference₁_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isReference₁_ref

#check TopComb.MassPartition.exists_isReference₁
/-- info: 'TopComb.MassPartition.exists_isReference₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_isReference₁
