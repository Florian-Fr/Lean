module

import TopComb.TransformationGroups.StraighteningQuotient
import TopComb.TransformationGroups.FrameBundle
import TopComb.TransformationGroups.CylinderBundle
import TopComb.TransformationGroups.CylinderBundleSubgroup

/-! # Axiom audit of the library: the bundle of mapping cylinders

Prints the statements of the modules `TopComb.TransformationGroups.StraighteningQuotient`,
`TopComb.TransformationGroups.FrameBundle*` and `TopComb.TransformationGroups.CylinderBundle*`
(the right equivariance of the deformation of Lemma V.4.1 of Bredon's *Introduction to Compact
Transformation Groups*, the contractible coset space `Homeo_I^G(M_π) ⧸ S(π)`, the principal bundle
of a bundle with structure group, and the bundle of mapping cylinders of the Tube Theorem V.4.2)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CylinderBundle.lean`. -/

open scoped TopComb.CompactOpenHomeomorph

#check TopComb.exists_straighteningDeformation_equivariant
/-- info: 'TopComb.exists_straighteningDeformation_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_straighteningDeformation_equivariant

#check TopComb.factorsThrough_coset_deformation
/-- info: 'TopComb.factorsThrough_coset_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorsThrough_coset_deformation

#check TopComb.contractibleSpace_quotient_of_deformation
/-- info: 'TopComb.contractibleSpace_quotient_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_quotient_of_deformation

#check TopComb.exists_section_quotient_of_deformation
/-- info: 'TopComb.exists_section_quotient_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_quotient_of_deformation

#check TopComb.cylCoord_smul
/-- info: 'TopComb.cylCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylCoord_smul

#check TopComb.raise_smul
/-- info: 'TopComb.raise_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.raise_smul

#check TopComb.pushMap_smul
/-- info: 'TopComb.pushMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_smul

#check TopComb.coordDist_smul
/-- info: 'TopComb.coordDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordDist_smul

#check TopComb.pushSections_smul
/-- info: 'TopComb.pushSections_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSections_smul

#check TopComb.sectionBound_eq
/-- info: 'TopComb.sectionBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionBound_eq

#check TopComb.cutLevel_eq
/-- info: 'TopComb.cutLevel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutLevel_eq

#check TopComb.sweepLevel_eq
/-- info: 'TopComb.sweepLevel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepLevel_eq

#check TopComb.flattenSections_smul
/-- info: 'TopComb.flattenSections_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flattenSections_smul

#check TopComb.sweepSections_smul
/-- info: 'TopComb.sweepSections_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepSections_smul

#check TopComb.sectionDeformation_smul
/-- info: 'TopComb.sectionDeformation_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDeformation_smul

#check TopComb.exists_straighteningData_equivariant
/-- info: 'TopComb.exists_straighteningData_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_straighteningData_equivariant

#check TopComb.sectionHomeomorph_mul_straighteningHom
/-- info: 'TopComb.sectionHomeomorph_mul_straighteningHom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph_mul_straighteningHom

#check TopComb.exists_equivariantDeformation_straighteningGroup
/-- info: 'TopComb.exists_equivariantDeformation_straighteningGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantDeformation_straighteningGroup

#check TopComb.straighteningGroupHomeomorph_mul
/-- info: 'TopComb.straighteningGroupHomeomorph_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningGroupHomeomorph_mul

#check TopComb.straighteningGroupHomeomorph_symm_mul
/-- info: 'TopComb.straighteningGroupHomeomorph_symm_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningGroupHomeomorph_symm_mul

#check TopComb.mem_straighteningSubgroup_iff
/-- info: 'TopComb.mem_straighteningSubgroup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_straighteningSubgroup_iff

#check TopComb.exists_equivariantDeformation_straighteningSubgroup
/-- info: 'TopComb.exists_equivariantDeformation_straighteningSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantDeformation_straighteningSubgroup

#check TopComb.contractibleSpace_straighteningSubgroup_quotient
/-- info: 'TopComb.contractibleSpace_straighteningSubgroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_straighteningSubgroup_quotient

#check TopComb.exists_section_straighteningSubgroup_quotient
/-- info: 'TopComb.exists_section_straighteningSubgroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_straighteningSubgroup_quotient

#check TopComb.exists_localSection_straighteningSubgroup_quotient
/-- info: 'TopComb.exists_localSection_straighteningSubgroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_straighteningSubgroup_quotient

#check TopComb.contractibleSpace_straighteningGroup_quotient
/-- info: 'TopComb.contractibleSpace_straighteningGroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_straighteningGroup_quotient

#check TopComb.exists_section_straighteningGroup_quotient
/-- info: 'TopComb.exists_section_straighteningGroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_straighteningGroup_quotient

#check TopComb.exists_localSection_straighteningGroup_quotient
/-- info: 'TopComb.exists_localSection_straighteningGroup_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_straighteningGroup_quotient

#check TopComb.frameSet
/-- info: 'TopComb.frameSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameSet

#check TopComb.FrameBundle
/-- info: 'TopComb.FrameBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle

#check TopComb.FrameBundle.proj
/-- info: 'TopComb.FrameBundle.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.proj

#check TopComb.FrameBundle.frame
/-- info: 'TopComb.FrameBundle.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.frame

#check TopComb.FrameBundle.continuous_proj
/-- info: 'TopComb.FrameBundle.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.continuous_proj

#check TopComb.FrameBundle.continuous_frame
/-- info: 'TopComb.FrameBundle.continuous_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.continuous_frame

#check TopComb.FrameBundle.exists_frame_eq
/-- info: 'TopComb.FrameBundle.exists_frame_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.exists_frame_eq

#check TopComb.FrameBundle.proj_frame
/-- info: 'TopComb.FrameBundle.proj_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.proj_frame

#check TopComb.FrameBundle.ext
/-- info: 'TopComb.FrameBundle.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.ext

#check TopComb.FrameBundle.smul_mem
/-- info: 'TopComb.FrameBundle.smul_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.smul_mem

#check TopComb.FrameBundle.mulAction
/-- info: 'TopComb.FrameBundle.mulAction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.mulAction

#check TopComb.FrameBundle.proj_smul
/-- info: 'TopComb.FrameBundle.proj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.proj_smul

#check TopComb.FrameBundle.frame_smul
/-- info: 'TopComb.FrameBundle.frame_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.frame_smul

#check TopComb.FrameBundle.frame_smul_left
/-- info: 'TopComb.FrameBundle.frame_smul_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.frame_smul_left

#check TopComb.FrameBundle.comp_frame
/-- info: 'TopComb.FrameBundle.comp_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameBundle.comp_frame

#check TopComb.frameProj
/-- info: 'TopComb.frameProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameProj

#check TopComb.exists_frame_eq_chart
/-- info: 'TopComb.exists_frame_eq_chart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frame_eq_chart

#check TopComb.chartFrame
/-- info: 'TopComb.chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFrame

#check TopComb.chartFrame_apply
/-- info: 'TopComb.chartFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFrame_apply

#check TopComb.chartPoint
/-- info: 'TopComb.chartPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartPoint

#check TopComb.proj_chartPoint
/-- info: 'TopComb.proj_chartPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_chartPoint

#check TopComb.frame_chartPoint
/-- info: 'TopComb.frame_chartPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_chartPoint

#check TopComb.continuousConstSMul_frameBundle
/-- info: 'TopComb.continuousConstSMul_frameBundle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_frameBundle

#check TopComb.continuous_chartPoint
/-- info: 'TopComb.continuous_chartPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_chartPoint

#check TopComb.chartPoint_mul
/-- info: 'TopComb.chartPoint_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartPoint_mul

#check TopComb.chartCoord
/-- info: 'TopComb.chartCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCoord

#check TopComb.frame_eq_chartCoord
/-- info: 'TopComb.frame_eq_chartCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_eq_chartCoord

#check TopComb.chartCoord_eq
/-- info: 'TopComb.chartCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartCoord_eq

#check TopComb.continuous_chartCoord
/-- info: 'TopComb.continuous_chartCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_chartCoord

#check TopComb.frameChart
/-- info: 'TopComb.frameChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameChart

#check TopComb.frameChart_apply
/-- info: 'TopComb.frameChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameChart_apply

#check TopComb.frameChart_isEquivariant
/-- info: 'TopComb.frameChart_isEquivariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameChart_isEquivariant

#check TopComb.hasEquivariantCharts_frameBundle
/-- info: 'TopComb.hasEquivariantCharts_frameBundle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_frameBundle

#check TopComb.frame_smul_apply_smul
/-- info: 'TopComb.frame_smul_apply_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_smul_apply_smul

#check TopComb.frameEval
/-- info: 'TopComb.frameEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameEval

#check TopComb.frameEval_mk
/-- info: 'TopComb.frameEval_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameEval_mk

#check TopComb.continuous_frameEval
/-- info: 'TopComb.continuous_frameEval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frameEval

#check TopComb.eq_mk_chartPoint
/-- info: 'TopComb.eq_mk_chartPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_mk_chartPoint

#check TopComb.injective_frameEval
/-- info: 'TopComb.injective_frameEval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_frameEval

#check TopComb.frameEval_mk_chartPoint
/-- info: 'TopComb.frameEval_mk_chartPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameEval_mk_chartPoint

#check TopComb.frameEquiv
/-- info: 'TopComb.frameEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameEquiv

#check TopComb.frameEquiv_mk
/-- info: 'TopComb.frameEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameEquiv_mk

#check TopComb.proj_frameEquiv
/-- info: 'TopComb.proj_frameEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_frameEquiv

#check TopComb.continuousSMul_homeomorph
/-- info: 'TopComb.continuousSMul_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_homeomorph

#check TopComb.isEmbedding_actionMap_homeomorphSubgroup
/-- info: 'TopComb.isEmbedding_actionMap_homeomorphSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_actionMap_homeomorphSubgroup

#check TopComb.hasEquivariantCharts_frameBundle_homeomorphSubgroup
/-- info: 'TopComb.hasEquivariantCharts_frameBundle_homeomorphSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_frameBundle_homeomorphSubgroup

#check TopComb.IsOrbitSection
/-- info: 'TopComb.IsOrbitSection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSection

#check TopComb.IsOrbitSection.exists_equivariant
/-- info: 'TopComb.IsOrbitSection.exists_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSection.exists_equivariant

#check TopComb.IsOrbitSection.exists_homeomorph
/-- info: 'TopComb.IsOrbitSection.exists_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSection.exists_homeomorph

#check TopComb.prodFstMulAction
/-- info: 'TopComb.prodFstMulAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodFstMulAction

#check TopComb.prodFst_smul
/-- info: 'TopComb.prodFst_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodFst_smul

#check TopComb.stabilizer_prodFst
/-- info: 'TopComb.stabilizer_prodFst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_prodFst

#check TopComb.continuousSMul_prodFst
/-- info: 'TopComb.continuousSMul_prodFst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_prodFst

#check TopComb.cylinderRetraction
/-- info: 'TopComb.cylinderRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderRetraction

#check TopComb.cylinderSection
/-- info: 'TopComb.cylinderSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderSection

#check TopComb.cylinderSection_apply
/-- info: 'TopComb.cylinderSection_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderSection_apply

#check TopComb.isOrbitSection_cylinderSection
/-- info: 'TopComb.isOrbitSection_cylinderSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitSection_cylinderSection

#check TopComb.stabilizer_cylinderSection
/-- info: 'TopComb.stabilizer_cylinderSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_cylinderSection

#check TopComb.exists_cylinderChart
/-- info: 'TopComb.exists_cylinderChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderChart

#check TopComb.cylinderProj
/-- info: 'TopComb.cylinderProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderProj

#check TopComb.continuous_cylinderProj
/-- info: 'TopComb.continuous_cylinderProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cylinderProj

#check TopComb.cylinderProj_smul
/-- info: 'TopComb.cylinderProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderProj_smul

#check TopComb.SpaceOver.exists_smul_eq_of_proj_eq
/-- info: 'TopComb.SpaceOver.exists_smul_eq_of_proj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_smul_eq_of_proj_eq

#check TopComb.cylinderCharts
/-- info: 'TopComb.cylinderCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderCharts

#check TopComb.mem_base_cylinderTransition
/-- info: 'TopComb.mem_base_cylinderTransition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_base_cylinderTransition

#check TopComb.mem_base_cylinderTransition'
/-- info: 'TopComb.mem_base_cylinderTransition'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_base_cylinderTransition'

#check TopComb.apply_inv_cylinderTransition
/-- info: 'TopComb.apply_inv_cylinderTransition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_inv_cylinderTransition

#check TopComb.cylinderTransitionHomeomorph
/-- info: 'TopComb.cylinderTransitionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTransitionHomeomorph

#check TopComb.cylinderTransitionHomeomorph_mem
/-- info: 'TopComb.cylinderTransitionHomeomorph_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTransitionHomeomorph_mem

#check TopComb.cylinderTransition
/-- info: 'TopComb.cylinderTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTransition

#check TopComb.cylinderTransition_spec
/-- info: 'TopComb.cylinderTransition_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTransition_spec

#check TopComb.isStructureBundle_cylinderCharts
/-- info: 'TopComb.isStructureBundle_cylinderCharts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_cylinderCharts

#check TopComb.HasCylinderSections
/-- info: 'TopComb.HasCylinderSections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCylinderSections

#check TopComb.t2Space_of_spaceOver
/-- info: 'TopComb.t2Space_of_spaceOver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_of_spaceOver

#check TopComb.cylinderRestrict
/-- info: 'TopComb.cylinderRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderRestrict

#check TopComb.exists_mem_cylinderCharts
/-- info: 'TopComb.exists_mem_cylinderCharts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_cylinderCharts

#check TopComb.isStructureBundle_cylinderCharts_of_hasCylinderSections
/-- info: 'TopComb.isStructureBundle_cylinderCharts_of_hasCylinderSections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_cylinderCharts_of_hasCylinderSections

#check TopComb.proj_cylinderFrame
/-- info: 'TopComb.proj_cylinderFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_cylinderFrame

#check TopComb.cylinderFrame_smul
/-- info: 'TopComb.cylinderFrame_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderFrame_smul

#check TopComb.exists_cylinderFrame
/-- info: 'TopComb.exists_cylinderFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderFrame

#check TopComb.exists_isOpen_fixed_subset_orbit_normalizer
/-- info: 'TopComb.exists_isOpen_fixed_subset_orbit_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_fixed_subset_orbit_normalizer

#check TopComb.stabilizer_coe_quotient
/-- info: 'TopComb.stabilizer_coe_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_coe_quotient

#check TopComb.mem_normalizer_of_map_conj_eq_self
/-- info: 'TopComb.mem_normalizer_of_map_conj_eq_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_map_conj_eq_self

#check TopComb.exists_ne_one_mem_of_mem_nhds
/-- info: 'TopComb.exists_ne_one_mem_of_mem_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_one_mem_of_mem_nhds

#check TopComb.exists_mem_normalizer_map_conj_eq
/-- info: 'TopComb.exists_mem_normalizer_map_conj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_normalizer_map_conj_eq

#check TopComb.BundleChart.proj_apply_mem
/-- info: 'TopComb.BundleChart.proj_apply_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.proj_apply_mem

#check TopComb.BundleChart.fiberHomeomorph
/-- info: 'TopComb.BundleChart.fiberHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.fiberHomeomorph

#check TopComb.BundleChart.apply_fiberHomeomorph
/-- info: 'TopComb.BundleChart.apply_fiberHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.apply_fiberHomeomorph

#check TopComb.HasCylinderSectionsAt
/-- info: 'TopComb.HasCylinderSectionsAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCylinderSectionsAt

#check TopComb.hasCylinderSections_iff
/-- info: 'TopComb.hasCylinderSections_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCylinderSections_iff

#check TopComb.HasCylinderSectionsAt.eventually
/-- info: 'TopComb.HasCylinderSectionsAt.eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCylinderSectionsAt.eventually

#check TopComb.HasCylinderSectionsAt.smul
/-- info: 'TopComb.HasCylinderSectionsAt.smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCylinderSectionsAt.smul

#check TopComb.HasCylinderSectionsAt.exists_mem_normalizer
/-- info: 'TopComb.HasCylinderSectionsAt.exists_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCylinderSectionsAt.exists_mem_normalizer

#check TopComb.hasCylinderSections_of_preconnectedSpace
/-- info: 'TopComb.hasCylinderSections_of_preconnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCylinderSections_of_preconnectedSpace

