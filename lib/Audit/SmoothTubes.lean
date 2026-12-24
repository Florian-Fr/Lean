module

import TopComb.TransformationGroups.SmoothTubes.Uniqueness

/-! # Axiom audit of the library: smooth `G`-vector bundles and invariant tubes

Prints the statements on smooth `G`-vector bundles and invariant tubular neighbourhoods used for
Sections VI.1 and VI.2 of Bredon's *Introduction to Compact Transformation Groups* and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/SmoothTubes.lean`. -/

/-- info: 'TopComb.divideByParameter_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divideByParameter_of_ne

/-- info: 'TopComb.divideByParameter_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divideByParameter_zero

/-- info: 'TopComb.contMDiffAt_deriv_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_deriv_parameter

#check TopComb.contMDiffAt_divideByParameter
/-- info: 'TopComb.contMDiffAt_divideByParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_divideByParameter

/-- info: 'TopComb.isTopologicalAddGroup_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicalAddGroup_fiber

/-- info: 'TopComb.continuousSMul_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_fiber

/-- info: 'TopComb.IsSmoothGVectorBundle.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_mk

/-- info: 'TopComb.IsSmoothGVectorBundle.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.proj_smul

/-- info: 'TopComb.IsSmoothGVectorBundle.smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_zero

/-- info: 'TopComb.IsSmoothGVectorBundle.smul_mk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_mk_smul

/-- info: 'TopComb.IsSmoothGVectorBundle.fiberMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.fiberMap_injective

/-- info: 'TopComb.IsSmoothGVectorBundle.contMDiff_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.contMDiff_const_smul

/-- info: 'TopComb.IsSmoothGVectorBundle.contMDiff_smul_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.contMDiff_smul_base

/-- info: 'TopComb.IsSmoothGVectorBundle.isInvariantMetric_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.isInvariantMetric_iff

/-- info: 'TopComb.contMDiffWithinAt_metric_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffWithinAt_metric_inner

/-- info: 'TopComb.contMDiff_bilinear_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_bilinear_of_sections

/-- info: 'TopComb.IsSmoothGVectorBundle.contMDiffAt_inner_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.contMDiffAt_inner_fiberMap

/-- info: 'TopComb.IsSmoothGVectorBundle.continuous_inner_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.continuous_inner_fiberMap

/-- info: 'TopComb.IsSmoothGVectorBundle.integrable_inner_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.integrable_inner_fiberMap

/-- info: 'TopComb.IsSmoothGVectorBundle.averageForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.averageForm_apply

#check TopComb.IsSmoothGVectorBundle.exists_isInvariantMetric
/-- info: 'TopComb.IsSmoothGVectorBundle.exists_isInvariantMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.exists_isInvariantMetric

/-- info: 'TopComb.fiberScale_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_proj

/-- info: 'TopComb.fiberScale_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_mk

/-- info: 'TopComb.fiberScale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_one

/-- info: 'TopComb.fiberScale_fiberScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_fiberScale

/-- info: 'TopComb.fiberScale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_zero

/-- info: 'TopComb.fiberScale_mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_mk_zero

/-- info: 'TopComb.fiberScale_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_inv_cancel

/-- info: 'TopComb.fiberScale_cancel_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScale_cancel_inv

/-- info: 'TopComb.contMDiff_fiberScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_fiberScale

/-- info: 'TopComb.fiberScaleDiffeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberScaleDiffeomorph_apply

/-- info: 'TopComb.trivialization_fiberScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialization_fiberScale

/-- info: 'TopComb.eq_of_tendsto_totalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_tendsto_totalSpace

/-- info: 'TopComb.IsVerticalDeriv.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVerticalDeriv.eq

/-- info: 'TopComb.rescale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rescale_zero

/-- info: 'TopComb.rescale_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rescale_of_ne

/-- info: 'TopComb.rescale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rescale_one

/-- info: 'TopComb.contMDiffAt_comp_fiberScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_comp_fiberScale

/-- info: 'TopComb.contMDiffAt_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_rescale

/-- info: 'TopComb.exists_local_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_rescale

/-- info: 'TopComb.isVerticalDeriv_verticalDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVerticalDeriv_verticalDeriv

/-- info: 'TopComb.eventually_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_rescale

#check TopComb.contMDiffAt_rescale_zero
/-- info: 'TopComb.contMDiffAt_rescale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_rescale_zero

/-- info: 'DifferentiableAt.eq_fderiv_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentiableAt.eq_fderiv_of_homogeneous

/-- info: 'TopComb.contMDiff_verticalDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_verticalDeriv

/-- info: 'TopComb.verticalDeriv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.verticalDeriv_smul

/-- info: 'TopComb.verticalDeriv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.verticalDeriv_add

/-- info: 'TopComb.verticalDerivLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.verticalDerivLinear_apply

/-- info: 'TopComb.verticalDeriv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.verticalDeriv_comp

/-- info: 'TopComb.SmoothBundleEquiv.total_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.total_apply

/-- info: 'TopComb.SmoothBundleEquiv.total_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.total_mk

/-- info: 'TopComb.SmoothBundleEquiv.symm_total_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.symm_total_apply

/-- info: 'TopComb.SmoothBundleEquiv.total_symm_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.total_symm_total

/-- info: 'TopComb.SmoothBundleEquiv.total_total_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.total_total_symm

/-- info: 'TopComb.SmoothBundleEquiv.trans_total_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.trans_total_apply

/-- info: 'TopComb.IsInvariantTube.isOpen_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.isOpen_range

/-- info: 'TopComb.IsInvariantTube.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.contMDiff

/-- info: 'TopComb.IsInvariantTube.range_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.range_subset_range

/-- info: 'TopComb.IsInvariantTube.contMDiffAt_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.contMDiffAt_leftInverse

/-- info: 'TopComb.IsInvariantTube.equivariant_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.equivariant_of_comp

/-- info: 'TopComb.IsInvariantTube.comp_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.comp_total

/-- info: 'TopComb.contDiff_tubeStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_tubeStep

/-- info: 'TopComb.tubeStep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeStep_nonneg

/-- info: 'TopComb.tubeStep_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeStep_le_one

/-- info: 'TopComb.tubeStep_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeStep_of_le

/-- info: 'TopComb.tubeStep_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeStep_of_ge

/-- info: 'TopComb.tubeIsotopic_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeIsotopic_of_family

/-- info: 'TopComb.TubeIsotopic.isInvariantTube_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.isInvariantTube_left

/-- info: 'TopComb.TubeIsotopic.isInvariantTube_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.isInvariantTube_comp

/-- info: 'TopComb.TubeIsotopic.equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.equivariant

/-- info: 'TopComb.TubeIsotopic.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.symm

/-- info: 'TopComb.TubeIsotopic.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.trans

/-- info: 'TopComb.IsSmoothGVectorBundle.smul_fiberScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_fiberScale

#check TopComb.IsInvariantTube.exists_tubeIsotopic_of_range_subset
/-- info: 'TopComb.IsInvariantTube.exists_tubeIsotopic_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.exists_tubeIsotopic_of_range_subset

/-- info: 'TopComb.exists_isInvariantTube_of_partialDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInvariantTube_of_partialDiffeomorph

/-- info: 'TopComb.infty_ne_zero'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infty_ne_zero'

/-- info: 'TopComb.infty_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infty_add_one_le

/-- info: 'TopComb.normalBundle_smul_normalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalBundle_smul_normalClass

#check TopComb.isSmoothGVectorBundle_normalBundle
/-- info: 'TopComb.isSmoothGVectorBundle_normalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothGVectorBundle_normalBundle

/-- info: 'TopComb.inner_tangentSpaceCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_tangentSpaceCast

/-- info: 'TopComb.normalRep_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalRep_smul

/-- info: 'TopComb.exists_isInvariantTube_of_invariantMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInvariantTube_of_invariantMetric

/-- info: 'TopComb.IsInnerForm.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInnerForm.nonneg

/-- info: 'TopComb.pullbackBilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackBilin_apply

/-- info: 'TopComb.IsInnerForm.isStrictlyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInnerForm.isStrictlyPositive

/-- info: 'TopComb.isMetricTransport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMetricTransport_iff

/-- info: 'TopComb.isMetricTransport_metricTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMetricTransport_metricTransport

/-- info: 'TopComb.IsMetricTransport.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMetricTransport.eq

/-- info: 'TopComb.metricTransport_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricTransport_apply

/-- info: 'TopComb.metricTransport_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricTransport_self

/-- info: 'TopComb.metricTransport_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricTransport_injective

/-- info: 'TopComb.metricTransport_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricTransport_naturality

/-- info: 'TopComb.bilinear_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bilinear_eq_sum

#check TopComb.contMDiff_metricTransport
/-- info: 'TopComb.contMDiff_metricTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_metricTransport

/-- info: 'TopComb.SmoothBundleEquiv.IsMetricEquiv.total_mem_unitDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothBundleEquiv.IsMetricEquiv.total_mem_unitDisc

/-- info: 'TopComb.isInnerForm_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInnerForm_inner

/-- info: 'TopComb.metricTransport_metricTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricTransport_metricTransport

/-- info: 'TopComb.isSmoothFormFamily_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothFormFamily_inner

/-- info: 'TopComb.metricPath_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metricPath_apply

/-- info: 'TopComb.isInnerForm_metricPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInnerForm_metricPath

/-- info: 'TopComb.isSmoothFormFamily_metricPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothFormFamily_metricPath

/-- info: 'TopComb.TubeIsotopic.to_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.to_comp

#check TopComb.TubeIsotopic.exists_isMetricEquiv
/-- info: 'TopComb.TubeIsotopic.exists_isMetricEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.exists_isMetricEquiv

/-- info: 'TopComb.TubeIsotopic.closedTubeIsotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.closedTubeIsotopic

#check TopComb.exists_isInvariantTube
/-- info: 'TopComb.exists_isInvariantTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInvariantTube

#check TopComb.exists_isClosedInvariantTube
/-- info: 'TopComb.exists_isClosedInvariantTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClosedInvariantTube

#check TopComb.IsInvariantTube.exists_tubeIsotopic
/-- info: 'TopComb.IsInvariantTube.exists_tubeIsotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.exists_tubeIsotopic

#check TopComb.exists_closedTubeIsotopic
/-- info: 'TopComb.exists_closedTubeIsotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closedTubeIsotopic
