module

import TopComb.TransformationGroups.MappingCylinderAction
import TopComb.TransformationGroups.MappingCylinderDisk
import TopComb.TransformationGroups.CodimensionOneCompact

/-! # Axiom audit of the library: mapping cylinders and compact orbit spaces of codimension one

Prints the results on group actions on mapping cylinders, on the disk bundles `G ×_K D` as
mapping cylinders (the remark after Theorem IV.8.1 of Bredon's *Introduction to Compact
Transformation Groups*) and on compact `G`-spaces with orbits of codimension one (Theorem IV.8.2),
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CodimensionOneCompact.lean`. -/

#check TopComb.MappingCylinder.smulMap
/-- info: 'TopComb.MappingCylinder.smulMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.smulMap

#check TopComb.MappingCylinder.instSMul
/-- info: 'TopComb.MappingCylinder.instSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.instSMul

#check TopComb.MappingCylinder.smul_mkCyl
/-- info: 'TopComb.MappingCylinder.smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.smul_mkCyl

#check TopComb.MappingCylinder.smul_mkBase
/-- info: 'TopComb.MappingCylinder.smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.smul_mkBase

#check TopComb.MappingCylinder.instMulAction
/-- info: 'TopComb.MappingCylinder.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.instMulAction

#check TopComb.MappingCylinder.instContinuousConstSMul
/-- info: 'TopComb.MappingCylinder.instContinuousConstSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.instContinuousConstSMul

#check TopComb.MappingCylinder.instContinuousSMul
/-- info: 'TopComb.MappingCylinder.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.instContinuousSMul

#check TopComb.MappingCylinder.incl_smul
/-- info: 'TopComb.MappingCylinder.incl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.incl_smul

#check TopComb.MappingCylinder.mkBase_smul
/-- info: 'TopComb.MappingCylinder.mkBase_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkBase_smul

#check TopComb.MappingCylinder.proj_smul
/-- info: 'TopComb.MappingCylinder.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_smul

#check TopComb.MappingCylinder.compactSpace
/-- info: 'TopComb.MappingCylinder.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.compactSpace

#check TopComb.equivariantHomeomorphOfBijective
/-- info: 'TopComb.equivariantHomeomorphOfBijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomeomorphOfBijective

#check TopComb.equivariantHomeomorphOfBijective_apply
/-- info: 'TopComb.equivariantHomeomorphOfBijective_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomeomorphOfBijective_apply

#check TopComb.cosetProjection
/-- info: 'TopComb.cosetProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProjection

#check TopComb.cosetProjection_mk
/-- info: 'TopComb.cosetProjection_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProjection_mk

#check TopComb.exists_mkCyl_eq
/-- info: 'TopComb.exists_mkCyl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mkCyl_eq

#check TopComb.closedBallSubMulAction
/-- info: 'TopComb.closedBallSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedBallSubMulAction

#check TopComb.mem_closedBallSubMulAction
/-- info: 'TopComb.mem_closedBallSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closedBallSubMulAction

#check TopComb.norm_orthogonalMulAction_smul
/-- info: 'TopComb.norm_orthogonalMulAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_orthogonalMulAction_smul

#check TopComb.orthogonalMulAction_smul_smul
/-- info: 'TopComb.orthogonalMulAction_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalMulAction_smul_smul

#check TopComb.TwistedProduct.t2Space
/-- info: 'TopComb.TwistedProduct.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.t2Space

#check TopComb.diskRay
/-- info: 'TopComb.diskRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskRay

#check TopComb.coe_diskRay
/-- info: 'TopComb.coe_diskRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskRay

#check TopComb.diskCenter
/-- info: 'TopComb.diskCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCenter

#check TopComb.coe_diskCenter
/-- info: 'TopComb.coe_diskCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskCenter

#check TopComb.smul_diskRay
/-- info: 'TopComb.smul_diskRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_diskRay

#check TopComb.smul_diskCenter
/-- info: 'TopComb.smul_diskCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_diskCenter

#check TopComb.diskCylinderMap
/-- info: 'TopComb.diskCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderMap

#check TopComb.diskCylinderMap_mk
/-- info: 'TopComb.diskCylinderMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderMap_mk

#check TopComb.continuous_diskCylinderMap
/-- info: 'TopComb.continuous_diskCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskCylinderMap

#check TopComb.diskBaseMap
/-- info: 'TopComb.diskBaseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBaseMap

#check TopComb.diskBaseMap_mk
/-- info: 'TopComb.diskBaseMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBaseMap_mk

#check TopComb.continuous_diskBaseMap
/-- info: 'TopComb.continuous_diskBaseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskBaseMap

#check TopComb.diskCylinderEquivMap
/-- info: 'TopComb.diskCylinderEquivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderEquivMap

#check TopComb.diskCylinderEquivMap_mkCyl
/-- info: 'TopComb.diskCylinderEquivMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderEquivMap_mkCyl

#check TopComb.diskCylinderEquivMap_mkBase
/-- info: 'TopComb.diskCylinderEquivMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderEquivMap_mkBase

#check TopComb.diskRay_one
/-- info: 'TopComb.diskRay_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskRay_one

#check TopComb.eq_of_diskRay_eq_smul
/-- info: 'TopComb.eq_of_diskRay_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_diskRay_eq_smul

#check TopComb.eq_mkCyl_of_diskCylinderEquivMap_eq
/-- info: 'TopComb.eq_mkCyl_of_diskCylinderEquivMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_mkCyl_of_diskCylinderEquivMap_eq

#check TopComb.injective_diskCylinderEquivMap
/-- info: 'TopComb.injective_diskCylinderEquivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_diskCylinderEquivMap

#check TopComb.surjective_diskCylinderEquivMap
/-- info: 'TopComb.surjective_diskCylinderEquivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_diskCylinderEquivMap

#check TopComb.diskCylinderEquivMap_smul
/-- info: 'TopComb.diskCylinderEquivMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCylinderEquivMap_smul

#check TopComb.exists_equivariantHomeomorph_mappingCylinder_twistedProduct
/-- info: 'TopComb.exists_equivariantHomeomorph_mappingCylinder_twistedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_mappingCylinder_twistedProduct

#check TopComb.sweep
/-- info: 'TopComb.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweep

#check TopComb.mem_sweep
/-- info: 'TopComb.mem_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sweep

#check TopComb.isClosed_sweep
/-- info: 'TopComb.isClosed_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_sweep

#check TopComb.sweepCyl
/-- info: 'TopComb.sweepCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepCyl

#check TopComb.sweepBase
/-- info: 'TopComb.sweepBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepBase

#check TopComb.continuous_sweepCyl
/-- info: 'TopComb.continuous_sweepCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sweepCyl

#check TopComb.continuous_sweepBase
/-- info: 'TopComb.continuous_sweepBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sweepBase

#check TopComb.sweepMap
/-- info: 'TopComb.sweepMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepMap

#check TopComb.sweepMap_mkCyl
/-- info: 'TopComb.sweepMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepMap_mkCyl

#check TopComb.sweepMap_smul
/-- info: 'TopComb.sweepMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepMap_smul

#check TopComb.sweepMap_injective
/-- info: 'TopComb.sweepMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepMap_injective

#check TopComb.range_sweepMap
/-- info: 'TopComb.range_sweepMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_sweepMap

#check TopComb.exists_equivariantHomeomorph_sweep
/-- info: 'TopComb.exists_equivariantHomeomorph_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_sweep

#check TopComb.exists_localSection_end
/-- info: 'TopComb.exists_localSection_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_end

#check TopComb.interiorPart
/-- info: 'TopComb.interiorPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interiorPart

#check TopComb.interiorPartIncl
/-- info: 'TopComb.interiorPartIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interiorPartIncl

#check TopComb.isOpenEmbedding_interiorPartIncl
/-- info: 'TopComb.isOpenEmbedding_interiorPartIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_interiorPartIncl

#check TopComb.exists_middleSection
/-- info: 'TopComb.exists_middleSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_middleSection

#check TopComb.exists_section_codimOne_arc
/-- info: 'TopComb.exists_section_codimOne_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_codimOne_arc

#check TopComb.orbitSpace_codimOne_compact_cases
/-- info: 'TopComb.orbitSpace_codimOne_compact_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpace_codimOne_compact_cases

#check TopComb.codimOne_compact_mappingCylinders
/-- info: 'TopComb.codimOne_compact_mappingCylinders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.codimOne_compact_mappingCylinders
