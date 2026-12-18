module

import TopComb.TransformationGroups.FreeActionBundle
import TopComb.TransformationGroups.BundleMaps

/-! # Axiom audit of the library: bundles with structure group

Prints the definitions and results on bundles with structure group, associated bundles, free
actions of compact Lie groups as principal bundles, and maps between associated bundles (Bredon,
*Introduction to Compact Transformation Groups*, Sections II.1, II.2 and II.5) and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StructureBundle.lean`. -/

#check TopComb.BundleChart
/-- info: 'TopComb.BundleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart

#check TopComb.BundleChart.toFun
/-- info: 'TopComb.BundleChart.toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.toFun

#check TopComb.BundleChart.coe_apply
/-- info: 'TopComb.BundleChart.coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.coe_apply

#check TopComb.BundleChart.proj_apply
/-- info: 'TopComb.BundleChart.proj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.proj_apply

#check TopComb.BundleChart.continuous_apply
/-- info: 'TopComb.BundleChart.continuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.continuous_apply

#check TopComb.BundleChart.apply_injective
/-- info: 'TopComb.BundleChart.apply_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.apply_injective

#check TopComb.BundleChart.inv
/-- info: 'TopComb.BundleChart.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.inv

#check TopComb.BundleChart.apply_inv
/-- info: 'TopComb.BundleChart.apply_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.apply_inv

#check TopComb.BundleChart.apply_mem
/-- info: 'TopComb.BundleChart.apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.apply_mem

#check TopComb.BundleChart.inv_eq_iff
/-- info: 'TopComb.BundleChart.inv_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.inv_eq_iff

#check TopComb.BundleChart.inv_apply
/-- info: 'TopComb.BundleChart.inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.inv_apply

#check TopComb.BundleChart.coe_inv_snd
/-- info: 'TopComb.BundleChart.coe_inv_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.coe_inv_snd

#check TopComb.BundleChart.exists_apply_eq
/-- info: 'TopComb.BundleChart.exists_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.exists_apply_eq

#check TopComb.BundleChart.continuous_inv
/-- info: 'TopComb.BundleChart.continuous_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.continuous_inv

#check TopComb.BundleChart.restrict
/-- info: 'TopComb.BundleChart.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.restrict

#check TopComb.BundleChart.restrict_base
/-- info: 'TopComb.BundleChart.restrict_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.restrict_base

#check TopComb.BundleChart.restrict_apply
/-- info: 'TopComb.BundleChart.restrict_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.restrict_apply

#check TopComb.BundleChart.section_mem
/-- info: 'TopComb.BundleChart.section_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.section_mem

#check TopComb.BundleChart.sectionEquiv
/-- info: 'TopComb.BundleChart.sectionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.sectionEquiv

#check TopComb.BundleChart.sectionEquiv_symm_apply
/-- info: 'TopComb.BundleChart.sectionEquiv_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.sectionEquiv_symm_apply

#check TopComb.continuous_of_forall_isOpen
/-- info: 'TopComb.continuous_of_forall_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_forall_isOpen

#check TopComb.orbitHomeomorphOfIsQuotientMap
/-- info: 'TopComb.orbitHomeomorphOfIsQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitHomeomorphOfIsQuotientMap

#check TopComb.orbitHomeomorphOfIsQuotientMap_mk
/-- info: 'TopComb.orbitHomeomorphOfIsQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitHomeomorphOfIsQuotientMap_mk

#check TopComb.IsStructureBundle
/-- info: 'TopComb.IsStructureBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle

#check TopComb.IsPrincipalBundle
/-- info: 'TopComb.IsPrincipalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalBundle

#check TopComb.IsStructureBundle.exists_transition_inter
/-- info: 'TopComb.IsStructureBundle.exists_transition_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.exists_transition_inter

#check TopComb.IsStructureBundle.exists_eq_chart
/-- info: 'TopComb.IsStructureBundle.exists_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.exists_eq_chart

#check TopComb.IsStructureBundle.isOpenMap
/-- info: 'TopComb.IsStructureBundle.isOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.isOpenMap

#check TopComb.IsStructureBundle.surjective
/-- info: 'TopComb.IsStructureBundle.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.surjective

#check TopComb.IsStructureBundle.isOpenQuotientMap
/-- info: 'TopComb.IsStructureBundle.isOpenQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.isOpenQuotientMap

#check TopComb.IsStructureBundle.chartAt
/-- info: 'TopComb.IsStructureBundle.chartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.chartAt

#check TopComb.IsStructureBundle.chartAt_mem
/-- info: 'TopComb.IsStructureBundle.chartAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.chartAt_mem

#check TopComb.IsStructureBundle.mem_chartAt_base
/-- info: 'TopComb.IsStructureBundle.mem_chartAt_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.mem_chartAt_base

#check TopComb.IsStructureBundle.chartSMul
/-- info: 'TopComb.IsStructureBundle.chartSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.chartSMul

#check TopComb.IsStructureBundle.chartSMul_unique
/-- info: 'TopComb.IsStructureBundle.chartSMul_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.chartSMul_unique

#check TopComb.IsStructureBundle.proj_chartSMul
/-- info: 'TopComb.IsStructureBundle.proj_chartSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.proj_chartSMul

#check TopComb.IsStructureBundle.one_chartSMul
/-- info: 'TopComb.IsStructureBundle.one_chartSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.one_chartSMul

#check TopComb.IsStructureBundle.chartSMul_chart
/-- info: 'TopComb.IsStructureBundle.chartSMul_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.chartSMul_chart

#check TopComb.IsStructureBundle.mul_chartSMul
/-- info: 'TopComb.IsStructureBundle.mul_chartSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.mul_chartSMul

#check TopComb.IsStructureBundle.exists_chartSMul_eq
/-- info: 'TopComb.IsStructureBundle.exists_chartSMul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.exists_chartSMul_eq

#check TopComb.IsStructureBundle.mulAction
/-- info: 'TopComb.IsStructureBundle.mulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.mulAction

#check TopComb.IsStructureBundle.continuous_chartSMul
/-- info: 'TopComb.IsStructureBundle.continuous_chartSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.continuous_chartSMul

#check TopComb.IsStructureBundle.continuousSMul_mulAction
/-- info: 'TopComb.IsStructureBundle.continuousSMul_mulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.continuousSMul_mulAction

#check TopComb.BundleChart.IsEquivariant
/-- info: 'TopComb.BundleChart.IsEquivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.IsEquivariant

#check TopComb.BundleChart.IsEquivariant.restrict
/-- info: 'TopComb.BundleChart.IsEquivariant.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.IsEquivariant.restrict

#check TopComb.BundleChart.IsEquivariant.apply_eq
/-- info: 'TopComb.BundleChart.IsEquivariant.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.IsEquivariant.apply_eq

#check TopComb.HasEquivariantCharts
/-- info: 'TopComb.HasEquivariantCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts

#check TopComb.HasEquivariantCharts.isPrincipalBundle
/-- info: 'TopComb.HasEquivariantCharts.isPrincipalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isPrincipalBundle

#check TopComb.HasEquivariantCharts.proj_smul
/-- info: 'TopComb.HasEquivariantCharts.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.proj_smul

#check TopComb.HasEquivariantCharts.exists_smul_eq
/-- info: 'TopComb.HasEquivariantCharts.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_smul_eq

#check TopComb.HasEquivariantCharts.proj_eq_iff
/-- info: 'TopComb.HasEquivariantCharts.proj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.proj_eq_iff

#check TopComb.HasEquivariantCharts.eq_one_of_smul_eq
/-- info: 'TopComb.HasEquivariantCharts.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.eq_one_of_smul_eq

#check TopComb.HasEquivariantCharts.surjective
/-- info: 'TopComb.HasEquivariantCharts.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.surjective

#check TopComb.HasEquivariantCharts.isOpenMap
/-- info: 'TopComb.HasEquivariantCharts.isOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isOpenMap

#check TopComb.HasEquivariantCharts.isOpenQuotientMap
/-- info: 'TopComb.HasEquivariantCharts.isOpenQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isOpenQuotientMap

#check TopComb.HasEquivariantCharts.orbitHomeomorph
/-- info: 'TopComb.HasEquivariantCharts.orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.orbitHomeomorph

#check TopComb.HasEquivariantCharts.orbitHomeomorph_mk
/-- info: 'TopComb.HasEquivariantCharts.orbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.orbitHomeomorph_mk

#check TopComb.IsStructureBundle.hasEquivariantCharts
/-- info: 'TopComb.IsStructureBundle.hasEquivariantCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.hasEquivariantCharts

#check TopComb.IsStructureBundle.principalMulAction
/-- info: 'TopComb.IsStructureBundle.principalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.principalMulAction

#check TopComb.IsStructureBundle.isEquivariant_principalMulAction
/-- info: 'TopComb.IsStructureBundle.isEquivariant_principalMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.isEquivariant_principalMulAction

#check TopComb.homeomorphOfIsQuotientMap
/-- info: 'TopComb.homeomorphOfIsQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOfIsQuotientMap

#check TopComb.homeomorphOfIsQuotientMap_apply
/-- info: 'TopComb.homeomorphOfIsQuotientMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOfIsQuotientMap_apply

#check TopComb.balancedProj
/-- info: 'TopComb.balancedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj

#check TopComb.balancedProj_mk
/-- info: 'TopComb.balancedProj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_mk

#check TopComb.balancedProj_comp_mk
/-- info: 'TopComb.balancedProj_comp_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_comp_mk

#check TopComb.eq_of_balancedProduct_mk_eq_of_free
/-- info: 'TopComb.eq_of_balancedProduct_mk_eq_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_balancedProduct_mk_eq_of_free

#check TopComb.balancedProduct_mk_smul_right
/-- info: 'TopComb.balancedProduct_mk_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProduct_mk_smul_right

#check TopComb.continuous_balancedProj
/-- info: 'TopComb.continuous_balancedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_balancedProj

#check TopComb.HasEquivariantCharts.continuousSMul
/-- info: 'TopComb.HasEquivariantCharts.continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.continuousSMul

#check TopComb.HasEquivariantCharts.exists_transition_one
/-- info: 'TopComb.HasEquivariantCharts.exists_transition_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_transition_one

#check TopComb.HasEquivariantCharts.proj_balancedProj_mk
/-- info: 'TopComb.HasEquivariantCharts.proj_balancedProj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.proj_balancedProj_mk

#check TopComb.HasEquivariantCharts.continuous_balancedProj
/-- info: 'TopComb.HasEquivariantCharts.continuous_balancedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.continuous_balancedProj

#check TopComb.HasEquivariantCharts.balancedChartHomeomorph
/-- info: 'TopComb.HasEquivariantCharts.balancedChartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChartHomeomorph

#check TopComb.HasEquivariantCharts.balancedChartHomeomorph_apply
/-- info: 'TopComb.HasEquivariantCharts.balancedChartHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChartHomeomorph_apply

#check TopComb.HasEquivariantCharts.balancedChart
/-- info: 'TopComb.HasEquivariantCharts.balancedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChart

#check TopComb.HasEquivariantCharts.balancedChart_apply
/-- info: 'TopComb.HasEquivariantCharts.balancedChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChart_apply

#check TopComb.HasEquivariantCharts.balancedChart_base
/-- info: 'TopComb.HasEquivariantCharts.balancedChart_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChart_base

#check TopComb.HasEquivariantCharts.balancedCharts
/-- info: 'TopComb.HasEquivariantCharts.balancedCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedCharts

#check TopComb.HasEquivariantCharts.balancedChart_mem
/-- info: 'TopComb.HasEquivariantCharts.balancedChart_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedChart_mem

#check TopComb.HasEquivariantCharts.isStructureBundle_balanced
/-- info: 'TopComb.HasEquivariantCharts.isStructureBundle_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isStructureBundle_balanced

#check TopComb.HasEquivariantCharts.eq_of_mk_eq
/-- info: 'TopComb.HasEquivariantCharts.eq_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.eq_of_mk_eq

#check TopComb.HasEquivariantCharts.bijective_pullbackMap
/-- info: 'TopComb.HasEquivariantCharts.bijective_pullbackMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.bijective_pullbackMap

#check TopComb.HasEquivariantCharts.pullbackHomeomorph
/-- info: 'TopComb.HasEquivariantCharts.pullbackHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.pullbackHomeomorph

#check TopComb.HasEquivariantCharts.pullbackHomeomorph_apply
/-- info: 'TopComb.HasEquivariantCharts.pullbackHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.pullbackHomeomorph_apply

#check TopComb.HasEquivariantCharts.pullbackHomeomorph_symm_snd
/-- info: 'TopComb.HasEquivariantCharts.pullbackHomeomorph_symm_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.pullbackHomeomorph_symm_snd

#check TopComb.HasEquivariantCharts.mk_pullbackHomeomorph_symm
/-- info: 'TopComb.HasEquivariantCharts.mk_pullbackHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.mk_pullbackHomeomorph_symm

#check TopComb.HasEquivariantCharts.isQuotientMap_proj
/-- info: 'TopComb.HasEquivariantCharts.isQuotientMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isQuotientMap_proj

#check TopComb.HasEquivariantCharts.graphMap
/-- info: 'TopComb.HasEquivariantCharts.graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.graphMap

#check TopComb.HasEquivariantCharts.factorsThrough_graphMap
/-- info: 'TopComb.HasEquivariantCharts.factorsThrough_graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.factorsThrough_graphMap

#check TopComb.HasEquivariantCharts.sectionMap
/-- info: 'TopComb.HasEquivariantCharts.sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.sectionMap

#check TopComb.HasEquivariantCharts.sectionMap_apply
/-- info: 'TopComb.HasEquivariantCharts.sectionMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.sectionMap_apply

#check TopComb.HasEquivariantCharts.balancedProj_sectionMap
/-- info: 'TopComb.HasEquivariantCharts.balancedProj_sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.balancedProj_sectionMap

#check TopComb.HasEquivariantCharts.mapOfSection
/-- info: 'TopComb.HasEquivariantCharts.mapOfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.mapOfSection

#check TopComb.HasEquivariantCharts.mk_mapOfSection
/-- info: 'TopComb.HasEquivariantCharts.mk_mapOfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.mk_mapOfSection

#check TopComb.HasEquivariantCharts.mapOfSection_smul
/-- info: 'TopComb.HasEquivariantCharts.mapOfSection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.mapOfSection_smul

#check TopComb.HasEquivariantCharts.equivariantMapEquivSection
/-- info: 'TopComb.HasEquivariantCharts.equivariantMapEquivSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.equivariantMapEquivSection

#check TopComb.HasEquivariantCharts.equivariantMapEquivSection_apply
/-- info: 'TopComb.HasEquivariantCharts.equivariantMapEquivSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.equivariantMapEquivSection_apply

#check TopComb.quotientBotHomeomorph
/-- info: 'TopComb.quotientBotHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientBotHomeomorph

#check TopComb.quotientBotHomeomorph_apply
/-- info: 'TopComb.quotientBotHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientBotHomeomorph_apply

#check TopComb.balancedProj_orbitRel_mk
/-- info: 'TopComb.balancedProj_orbitRel_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_orbitRel_mk

#check TopComb.hasEquivariantCharts_of_lieGroup
/-- info: 'TopComb.hasEquivariantCharts_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_of_lieGroup

#check TopComb.isStructureBundle_balanced_of_lieGroup
/-- info: 'TopComb.isStructureBundle_balanced_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_balanced_of_lieGroup

#check TopComb.orbitCharts
/-- info: 'TopComb.orbitCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCharts

#check TopComb.isStructureBundle_orbitMap_of_lieGroup
/-- info: 'TopComb.isStructureBundle_orbitMap_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_orbitMap_of_lieGroup

#check TopComb.exists_localSection_of_lieGroup
/-- info: 'TopComb.exists_localSection_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_of_lieGroup

#check TopComb.rightTranslate_smul_comm
/-- info: 'TopComb.rightTranslate_smul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightTranslate_smul_comm

#check TopComb.IsStructureBundle.cosetMulAction
/-- info: 'TopComb.IsStructureBundle.cosetMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.cosetMulAction

#check TopComb.IsStructureBundle.cosetMulAction_chart
/-- info: 'TopComb.IsStructureBundle.cosetMulAction_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.cosetMulAction_chart

#check TopComb.IsStructureBundle.isOrbitOfType_cosetMulAction
/-- info: 'TopComb.IsStructureBundle.isOrbitOfType_cosetMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.isOrbitOfType_cosetMulAction

#check TopComb.IsStructureBundle.cosetOrbitHomeomorph
/-- info: 'TopComb.IsStructureBundle.cosetOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.cosetOrbitHomeomorph

#check TopComb.IsStructureBundle.cosetOrbitHomeomorph_mk
/-- info: 'TopComb.IsStructureBundle.cosetOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.cosetOrbitHomeomorph_mk

#check TopComb.cosetCharts
/-- info: 'TopComb.cosetCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetCharts

#check TopComb.cosetChart
/-- info: 'TopComb.cosetChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetChart

#check TopComb.cosetChart_mem
/-- info: 'TopComb.cosetChart_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetChart_mem

#check TopComb.cosetCharts_apply_one
/-- info: 'TopComb.cosetCharts_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetCharts_apply_one

#check TopComb.isPrincipalBundle_cosetCharts
/-- info: 'TopComb.isPrincipalBundle_cosetCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalBundle_cosetCharts

#check TopComb.twistedProj
/-- info: 'TopComb.twistedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProj

#check TopComb.twistedProj_mk
/-- info: 'TopComb.twistedProj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProj_mk

#check TopComb.continuous_twistedProj
/-- info: 'TopComb.continuous_twistedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedProj

#check TopComb.twistedChartHomeomorph
/-- info: 'TopComb.twistedChartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedChartHomeomorph

#check TopComb.twistedChartHomeomorph_apply
/-- info: 'TopComb.twistedChartHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedChartHomeomorph_apply

#check TopComb.twistedChart
/-- info: 'TopComb.twistedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedChart

#check TopComb.twistedCharts
/-- info: 'TopComb.twistedCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedCharts

#check TopComb.isStructureBundle_twistedCharts
/-- info: 'TopComb.isStructureBundle_twistedCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_twistedCharts

#check TopComb.MapST
/-- info: 'TopComb.MapST' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapST

#check TopComb.MapST.continuous_toMap
/-- info: 'TopComb.MapST.continuous_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapST.continuous_toMap

#check TopComb.MapST.continuous_mk
/-- info: 'TopComb.MapST.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapST.continuous_mk

#check TopComb.MapST.smul_toMap_apply
/-- info: 'TopComb.MapST.smul_toMap_apply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapST.smul_toMap_apply

#check TopComb.FiberProd
/-- info: 'TopComb.FiberProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd

#check TopComb.FiberProd.continuous_pair
/-- info: 'TopComb.FiberProd.continuous_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.continuous_pair

#check TopComb.FiberProd.continuous_fst
/-- info: 'TopComb.FiberProd.continuous_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.continuous_fst

#check TopComb.FiberProd.continuous_snd
/-- info: 'TopComb.FiberProd.continuous_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.continuous_snd

#check TopComb.FiberProd.continuous_to
/-- info: 'TopComb.FiberProd.continuous_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.continuous_to

#check TopComb.FiberProd.proj
/-- info: 'TopComb.FiberProd.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.proj

#check TopComb.FiberProd.smul_fst
/-- info: 'TopComb.FiberProd.smul_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.smul_fst

#check TopComb.FiberProd.smul_snd
/-- info: 'TopComb.FiberProd.smul_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.smul_snd

#check TopComb.FiberProd.ofFst
/-- info: 'TopComb.FiberProd.ofFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.ofFst

#check TopComb.FiberProd.snd_mem
/-- info: 'TopComb.FiberProd.snd_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.snd_mem

#check TopComb.BundleChart.apply_inv_fst
/-- info: 'TopComb.BundleChart.apply_inv_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.apply_inv_fst

#check TopComb.prodChartHomeomorph
/-- info: 'TopComb.prodChartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodChartHomeomorph

#check TopComb.prodChart
/-- info: 'TopComb.prodChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodChart

#check TopComb.prodChart_apply
/-- info: 'TopComb.prodChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodChart_apply

#check TopComb.FiberProd.hasEquivariantCharts
/-- info: 'TopComb.FiberProd.hasEquivariantCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.hasEquivariantCharts

#check TopComb.familyFun
/-- info: 'TopComb.familyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyFun

#check TopComb.continuous_familyFun
/-- info: 'TopComb.continuous_familyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_familyFun

#check TopComb.familyOfMap
/-- info: 'TopComb.familyOfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfMap

#check TopComb.mk_familyOfMap
/-- info: 'TopComb.mk_familyOfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_familyOfMap

#check TopComb.familyOfMap_smul
/-- info: 'TopComb.familyOfMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfMap_smul

#check TopComb.mk_family_eq
/-- info: 'TopComb.mk_family_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_family_eq

#check TopComb.mapOfFamilyFun
/-- info: 'TopComb.mapOfFamilyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOfFamilyFun

#check TopComb.mapOfFamilyFun_mk
/-- info: 'TopComb.mapOfFamilyFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOfFamilyFun_mk

#check TopComb.continuous_mapOfFamilyFun
/-- info: 'TopComb.continuous_mapOfFamilyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_mapOfFamilyFun

#check TopComb.mapOfFamily
/-- info: 'TopComb.mapOfFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOfFamily

#check TopComb.mapOfFamily_mk
/-- info: 'TopComb.mapOfFamily_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOfFamily_mk

#check TopComb.mapOfFamily_familyOfMap
/-- info: 'TopComb.mapOfFamily_familyOfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOfFamily_familyOfMap

#check TopComb.familyOfMap_mapOfFamily
/-- info: 'TopComb.familyOfMap_mapOfFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfMap_mapOfFamily

#check TopComb.mapOverEquivFamily
/-- info: 'TopComb.mapOverEquivFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOverEquivFamily

#check TopComb.mk_mapOverEquivFamily
/-- info: 'TopComb.mk_mapOverEquivFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mapOverEquivFamily

#check TopComb.mapOverEquivSection
/-- info: 'TopComb.mapOverEquivSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOverEquivSection

#check TopComb.mapOverEquivSection_apply
/-- info: 'TopComb.mapOverEquivSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapOverEquivSection_apply

#check TopComb.equivariantMaps
/-- info: 'TopComb.equivariantMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantMaps

#check TopComb.mem_equivariantMaps
/-- info: 'TopComb.mem_equivariantMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_equivariantMaps

#check TopComb.forall_smul_iff_familyOfMap_mem
/-- info: 'TopComb.forall_smul_iff_familyOfMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_iff_familyOfMap_mem

#check TopComb.equivariantMapOverEquivFamily
/-- info: 'TopComb.equivariantMapOverEquivFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantMapOverEquivFamily

#check TopComb.equivariantMapOverEquivSection
/-- info: 'TopComb.equivariantMapOverEquivSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantMapOverEquivSection

#check TopComb.equivariantMapOverEquivSection_apply
/-- info: 'TopComb.equivariantMapOverEquivSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantMapOverEquivSection_apply
