module

import TopComb.TransformationGroups.InvolutionOrder.SumsCohomology
import TopComb.TransformationGroups.InvolutionOrder.SumsCollapse
import TopComb.TransformationGroups.InvolutionOrder.SumsCone
import TopComb.TransformationGroups.InvolutionOrder.SumsData
import TopComb.TransformationGroups.InvolutionOrder.SumsFunction
import TopComb.TransformationGroups.InvolutionOrder.SumsGluing
import TopComb.TransformationGroups.InvolutionOrder.SumsInvolutions
import TopComb.TransformationGroups.InvolutionOrder.SumsPages
import TopComb.TransformationGroups.InvolutionOrder.SumsTheorem
import TopComb.TransformationGroups.InvolutionOrder.SumsTopClass

/-! # Axiom audit of the library: page data of connected sums of involutions

Prints the statements on the cohomology of the pages of a connected sum of involutions of homotopy
spheres, used for Theorem VI.8.4 of Bredon's *Introduction to Compact Transformation Groups*, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/InvolutionOrderSums.lean`. -/

#check TopComb.IsDefiningFunction
/-- info: 'TopComb.IsDefiningFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDefiningFunction

#check TopComb.IsAdaptedChart
/-- info: 'TopComb.IsAdaptedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart

#check TopComb.PageData
/-- info: 'TopComb.PageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PageData

#check TopComb.arcCone
/-- info: 'TopComb.arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcCone

#check TopComb.isClosed_arcCone
/-- info: 'TopComb.isClosed_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_arcCone

#check TopComb.zero_mem_arcCone
/-- info: 'TopComb.zero_mem_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_mem_arcCone

#check TopComb.exp_mul_conj_re
/-- info: 'TopComb.exp_mul_conj_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_mul_conj_re

#check TopComb.mul_mem_arcCone_iff
/-- info: 'TopComb.mul_mem_arcCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mem_arcCone_iff

#check TopComb.PhasedSpace.IsGivenBy.mem_sector_iff
/-- info: 'TopComb.PhasedSpace.IsGivenBy.mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.mem_sector_iff

#check TopComb.smul_mem_arcCone
/-- info: 'TopComb.smul_mem_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_arcCone

#check TopComb.smul_mem_arcCone_iff
/-- info: 'TopComb.smul_mem_arcCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_arcCone_iff

#check TopComb.add_mem_arcCone
/-- info: 'TopComb.add_mem_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_mem_arcCone

#check TopComb.add_ne_zero_of_mem_arcCone
/-- info: 'TopComb.add_ne_zero_of_mem_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_ne_zero_of_mem_arcCone

#check TopComb.contractibleSpace_inter_arcCone
/-- info: 'TopComb.contractibleSpace_inter_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_inter_arcCone

#check TopComb.contractibleSpace_sphere_arcCone
/-- info: 'TopComb.contractibleSpace_sphere_arcCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_sphere_arcCone

#check TopComb.inclMap
/-- info: 'TopComb.inclMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inclMap

#check TopComb.bijective_restrict_pair
/-- info: 'TopComb.bijective_restrict_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_restrict_pair

#check TopComb.bijective_restrict_of_subsingleton
/-- info: 'TopComb.bijective_restrict_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_restrict_of_subsingleton

#check TopComb.bijective_pull_add_pull
/-- info: 'TopComb.bijective_pull_add_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_add_pull

#check TopComb.cup_eq_zero_of_restrict_eq_zero
/-- info: 'TopComb.cup_eq_zero_of_restrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cup_eq_zero_of_restrict_eq_zero

#check TopComb.PhasedSpace.pairing_eq_zero
/-- info: 'TopComb.PhasedSpace.pairing_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.pairing_eq_zero

#check TopComb.IsSumGluing
/-- info: 'TopComb.IsSumGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing

#check TopComb.ballCompl
/-- info: 'TopComb.ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballCompl

#check TopComb.mem_ballCompl_of_le
/-- info: 'TopComb.mem_ballCompl_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_ballCompl_of_le

#check TopComb.ne_of_mem_ballCompl
/-- info: 'TopComb.ne_of_mem_ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_of_mem_ballCompl

#check TopComb.isClosed_ballCompl
/-- info: 'TopComb.isClosed_ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_ballCompl

#check TopComb.IsSumGluing.symm
/-- info: 'TopComb.IsSumGluing.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.symm

#check TopComb.IsSumGluing.isOpenEmbedding₁
/-- info: 'TopComb.IsSumGluing.isOpenEmbedding₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.isOpenEmbedding₁

#check TopComb.IsSumGluing.continuousOn₁
/-- info: 'TopComb.IsSumGluing.continuousOn₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.continuousOn₁

#check TopComb.IsSumGluing.mem_image₂_of_notMem
/-- info: 'TopComb.IsSumGluing.mem_image₂_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.mem_image₂_of_notMem

#check TopComb.IsSumGluing.image_union_image
/-- info: 'TopComb.IsSumGluing.image_union_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.image_union_image

#check TopComb.IsSumGluing.exists_of_eq_of_mem
/-- info: 'TopComb.IsSumGluing.exists_of_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.exists_of_eq_of_mem

#check TopComb.IsSumGluing.isClosed_image₁
/-- info: 'TopComb.IsSumGluing.isClosed_image₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.isClosed_image₁

#check TopComb.IsSumGluing.exists_glue
/-- info: 'TopComb.IsSumGluing.exists_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.exists_glue

#check TopComb.IsAdaptedChart.isOpenEmbedding
/-- info: 'TopComb.IsAdaptedChart.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.isOpenEmbedding

#check TopComb.map_inversion
/-- info: 'TopComb.map_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_inversion

#check TopComb.IsAdaptedChart.exists_fill
/-- info: 'TopComb.IsAdaptedChart.exists_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.exists_fill

#check TopComb.continuous_extend_of_tendsto
/-- info: 'TopComb.continuous_extend_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extend_of_tendsto

#check TopComb.stereoPole
/-- info: 'TopComb.stereoPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stereoPole

#check TopComb.rotMap
/-- info: 'TopComb.rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotMap

#check TopComb.continuous_stereo
/-- info: 'TopComb.continuous_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_stereo

#check TopComb.tendsto_inversion
/-- info: 'TopComb.tendsto_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_inversion

#check TopComb.tendsto_stereo
/-- info: 'TopComb.tendsto_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_stereo

#check TopComb.chartCollapse
/-- info: 'TopComb.chartCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCollapse

#check TopComb.chartCollapse_apply
/-- info: 'TopComb.chartCollapse_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCollapse_apply

#check TopComb.chartCollapse_of_notMem
/-- info: 'TopComb.chartCollapse_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCollapse_of_notMem

#check TopComb.isOpenEmbedding_ballParam
/-- info: 'TopComb.isOpenEmbedding_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_ballParam

#check TopComb.ballParam_eq_add
/-- info: 'TopComb.ballParam_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballParam_eq_add

#check TopComb.homotopic_chartCollapse_ballParam
/-- info: 'TopComb.homotopic_chartCollapse_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_chartCollapse_ballParam

#check TopComb.rotMap_homotopic_id
/-- info: 'TopComb.rotMap_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotMap_homotopic_id

#check TopComb.surjective_restrict_of_ne_univ
/-- info: 'TopComb.surjective_restrict_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_restrict_of_ne_univ

#check TopComb.range_ne_univ
/-- info: 'TopComb.range_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_ne_univ

#check TopComb.mem_range_stereo_or_eq
/-- info: 'TopComb.mem_range_stereo_or_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_stereo_or_eq

#check TopComb.connectedSpace_usph
/-- info: 'TopComb.connectedSpace_usph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_usph

#check TopComb.finite_cohomology_usph
/-- info: 'TopComb.finite_cohomology_usph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_cohomology_usph

#check TopComb.surjective_pullClass_chartCollapse
/-- info: 'TopComb.surjective_pullClass_chartCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pullClass_chartCollapse

#check TopComb.bijective_pullClass_chartCollapse
/-- info: 'TopComb.bijective_pullClass_chartCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullClass_chartCollapse

#check TopComb.PhasedSpace.IsGivenBy.isPhasedMap_of_mul
/-- info: 'TopComb.PhasedSpace.IsGivenBy.isPhasedMap_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.isPhasedMap_of_mul

#check TopComb.chartInversion
/-- info: 'TopComb.chartInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartInversion

#check TopComb.chartInversion_apply
/-- info: 'TopComb.chartInversion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartInversion_apply

#check TopComb.chartCollapse_eq
/-- info: 'TopComb.chartCollapse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCollapse_eq

#check TopComb.IsSumCollapse
/-- info: 'TopComb.IsSumCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse

#check TopComb.IsSumGluing.exists_isSumCollapse
/-- info: 'TopComb.IsSumGluing.exists_isSumCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.exists_isSumCollapse

#check TopComb.IsSumCollapse.isPhasedMap
/-- info: 'TopComb.IsSumCollapse.isPhasedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.isPhasedMap

#check TopComb.IsSumCollapse.homotopic
/-- info: 'TopComb.IsSumCollapse.homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.homotopic

#check TopComb.IsSumGluing.isLocalDiffeomorph_comp
/-- info: 'TopComb.IsSumGluing.isLocalDiffeomorph_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.isLocalDiffeomorph_comp

#check TopComb.IsSumGluing.injective_comp
/-- info: 'TopComb.IsSumGluing.injective_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.injective_comp

#check TopComb.isOpenEmbedding_of_isLocalDiffeomorph
/-- info: 'TopComb.isOpenEmbedding_of_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_of_isLocalDiffeomorph

#check TopComb.IsSumCollapse.chartCollapse_comp
/-- info: 'TopComb.IsSumCollapse.chartCollapse_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.chartCollapse_comp

#check TopComb.IsSumCollapse.exists_ev
/-- info: 'TopComb.IsSumCollapse.exists_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.exists_ev

#check TopComb.bijective_pullClass_of_bijective
/-- info: 'TopComb.bijective_pullClass_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullClass_of_bijective

#check TopComb.contractibleSpace_of_bijective
/-- info: 'TopComb.contractibleSpace_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_bijective

#check TopComb.IsAdaptedChart.mem_sector_iff
/-- info: 'TopComb.IsAdaptedChart.mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.mem_sector_iff

#check TopComb.IsAdaptedChart.bijective_restrict_ballCompl
/-- info: 'TopComb.IsAdaptedChart.bijective_restrict_ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.bijective_restrict_ballCompl

#check TopComb.IsSumCollapse.bijective_sector_left
/-- info: 'TopComb.IsSumCollapse.bijective_sector_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.bijective_sector_left

#check TopComb.IsSumCollapse.pullClass_sector_right
/-- info: 'TopComb.IsSumCollapse.pullClass_sector_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.pullClass_sector_right

#check TopComb.IsSumCollapse.bijective_sector
/-- info: 'TopComb.IsSumCollapse.bijective_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.bijective_sector

#check TopComb.IsSumCollapse.exists_pageData
/-- info: 'TopComb.IsSumCollapse.exists_pageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumCollapse.exists_pageData

#check TopComb.surjective_mfderiv_of_comp
/-- info: 'TopComb.surjective_mfderiv_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_mfderiv_of_comp

#check TopComb.surjective_mfderiv_mul
/-- info: 'TopComb.surjective_mfderiv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_mfderiv_mul

#check TopComb.IsAdaptedChart.exists_scale
/-- info: 'TopComb.IsAdaptedChart.exists_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.exists_scale

#check TopComb.normalForm_inversion
/-- info: 'TopComb.normalForm_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalForm_inversion

#check TopComb.IsSumGluing.contMDiffAt_of_eqOn
/-- info: 'TopComb.IsSumGluing.contMDiffAt_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.contMDiffAt_of_eqOn

#check TopComb.IsSumGluing.exists_function
/-- info: 'TopComb.IsSumGluing.exists_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.exists_function

#check TopComb.IsAdaptedChart.comp_ballParam
/-- info: 'TopComb.IsAdaptedChart.comp_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdaptedChart.comp_ballParam

#check TopComb.disjoint_range_ballParam
/-- info: 'TopComb.disjoint_range_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disjoint_range_ballParam

#check TopComb.HasPageData
/-- info: 'TopComb.HasPageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPageData

#check TopComb.HasPageData.mono
/-- info: 'TopComb.HasPageData.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPageData.mono

#check TopComb.HasPageData.of_chart
/-- info: 'TopComb.HasPageData.of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPageData.of_chart

#check TopComb.HasPageData.subsingleton_of_involution
/-- info: 'TopComb.HasPageData.subsingleton_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPageData.subsingleton_of_involution

#check TopComb.IsSumGluing.hasPageData
/-- info: 'TopComb.IsSumGluing.hasPageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSumGluing.hasPageData

#check TopComb.lastPlaneMap
/-- info: 'TopComb.lastPlaneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlaneMap

#check TopComb.surjective_lastPlaneMap
/-- info: 'TopComb.surjective_lastPlaneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_lastPlaneMap

#check TopComb.lastPlaneMap_reflectFirst
/-- info: 'TopComb.lastPlaneMap_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlaneMap_reflectFirst

#check TopComb.exists_norm_eq_one_lastPlaneMap
/-- info: 'TopComb.exists_norm_eq_one_lastPlaneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_eq_one_lastPlaneMap

#check TopComb.SmoothInvolution.IsSumAlong.isSumGluing
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.isSumGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.isSumGluing

#check TopComb.SmoothInvolution.IsPositiveChart.comp_embedding
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp_embedding

#check TopComb.SmoothInvolution.IsSumAlong.hasPageData
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.hasPageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.hasPageData

#check TopComb.HomotopySphereInvolution.exists_isConnectedSum_hasPageData
/-- info: 'TopComb.HomotopySphereInvolution.exists_isConnectedSum_hasPageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_isConnectedSum_hasPageData

#check TopComb.HomotopySphereInvolution.exists_iterated_hasPageData
/-- info: 'TopComb.HomotopySphereInvolution.exists_iterated_hasPageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_iterated_hasPageData
