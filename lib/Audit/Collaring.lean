module

import TopComb.TransformationGroups.CollaringEquivariant
import TopComb.TransformationGroups.CollaringLemmas

/-! # Axiom audit of the library: the equivariant collaring theorem

Prints the statements of the modules `TopComb.TransformationGroups.Collaring*` (spindle maps,
collars of open subsets of `B`, the modification and gluing of collars, Lemmas V.1.1–V.1.3, the
collaring theorem V.1.4, locally smooth actions on manifolds with boundary and the equivariant
collaring theorem V.1.5 of Bredon's *Introduction to Compact Transformation Groups*) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Collaring.lean`. -/

#check TopComb.IsLinearBoundarySlice
/-- info: 'TopComb.IsLinearBoundarySlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearBoundarySlice

#check TopComb.IsLocallySmoothWithBoundary
/-- info: 'TopComb.IsLocallySmoothWithBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmoothWithBoundary

#check TopComb.Collaring.exists_local_collar_orbitSpace
/-- info: 'TopComb.Collaring.exists_local_collar_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_local_collar_orbitSpace

#check TopComb.Collaring.IsNormalOn
/-- info: 'TopComb.Collaring.IsNormalOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsNormalOn

#check TopComb.Collaring.IsTameAt
/-- info: 'TopComb.Collaring.IsTameAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsTameAt

#check TopComb.Collaring.IsTameOn
/-- info: 'TopComb.Collaring.IsTameOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsTameOn

#check TopComb.Collaring.PreservesStructureOn
/-- info: 'TopComb.Collaring.PreservesStructureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.PreservesStructureOn

#check TopComb.Collaring.extendCollar
/-- info: 'TopComb.Collaring.extendCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.extendCollar

#check TopComb.Collaring.invOn
/-- info: 'TopComb.Collaring.invOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.invOn

#check TopComb.Collaring.scale
/-- info: 'TopComb.Collaring.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale

#check TopComb.Collaring.toJ
/-- info: 'TopComb.Collaring.toJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.toJ

#check TopComb.Collaring.IsCollarOn
/-- info: 'TopComb.Collaring.IsCollarOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn

#check TopComb.Collaring.IsOpenEmbOn
/-- info: 'TopComb.Collaring.IsOpenEmbOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn

#check TopComb.Collaring.continuousOn_toJ_comp
/-- info: 'TopComb.Collaring.continuousOn_toJ_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuousOn_toJ_comp

#check TopComb.Collaring.IsCollarOn.apply_zero
/-- info: 'TopComb.Collaring.IsCollarOn.apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.apply_zero

#check TopComb.Collaring.IsCollarOn.comp
/-- info: 'TopComb.Collaring.IsCollarOn.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.comp

#check TopComb.Collaring.IsCollarOn.eventually_fst
/-- info: 'TopComb.Collaring.IsCollarOn.eventually_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.eventually_fst

#check TopComb.Collaring.IsCollarOn.isCollar
/-- info: 'TopComb.Collaring.IsCollarOn.isCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isCollar

#check TopComb.Collaring.IsCollarOn.isCollar_univ
/-- info: 'TopComb.Collaring.IsCollarOn.isCollar_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isCollar_univ

#check TopComb.Collaring.IsCollarOn.isNormalOn
/-- info: 'TopComb.Collaring.IsCollarOn.isNormalOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isNormalOn

#check TopComb.Collaring.IsCollarOn.isOpen
/-- info: 'TopComb.Collaring.IsCollarOn.isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isOpen

#check TopComb.Collaring.IsCollarOn.isOpen_prod
/-- info: 'TopComb.Collaring.IsCollarOn.isOpen_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isOpen_prod

#check TopComb.Collaring.IsCollarOn.isOpen_range
/-- info: 'TopComb.Collaring.IsCollarOn.isOpen_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isOpen_range

#check TopComb.Collaring.IsCollarOn.isTameAt
/-- info: 'TopComb.Collaring.IsCollarOn.isTameAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.isTameAt

#check TopComb.Collaring.IsCollarOn.mem_range
/-- info: 'TopComb.Collaring.IsCollarOn.mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.mem_range

#check TopComb.Collaring.IsCollarOn.mono
/-- info: 'TopComb.Collaring.IsCollarOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.mono

#check TopComb.Collaring.IsCollarOn.notMem_closure
/-- info: 'TopComb.Collaring.IsCollarOn.notMem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.notMem_closure

#check TopComb.Collaring.IsCollarOn.scale
/-- info: 'TopComb.Collaring.IsCollarOn.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.scale

#check TopComb.Collaring.IsCollarOn.toIsOpenEmbOn
/-- info: 'TopComb.Collaring.IsCollarOn.toIsOpenEmbOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsCollarOn.toIsOpenEmbOn

#check TopComb.Collaring.IsOpenEmbOn.comp
/-- info: 'TopComb.Collaring.IsOpenEmbOn.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.comp

#check TopComb.Collaring.IsOpenEmbOn.congr
/-- info: 'TopComb.Collaring.IsOpenEmbOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.congr

#check TopComb.Collaring.IsOpenEmbOn.continuousOn
/-- info: 'TopComb.Collaring.IsOpenEmbOn.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.continuousOn

#check TopComb.Collaring.IsOpenEmbOn.continuousOn_invOn
/-- info: 'TopComb.Collaring.IsOpenEmbOn.continuousOn_invOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.continuousOn_invOn

#check TopComb.Collaring.IsOpenEmbOn.injOn
/-- info: 'TopComb.Collaring.IsOpenEmbOn.injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.injOn

#check TopComb.Collaring.IsOpenEmbOn.invOn_apply
/-- info: 'TopComb.Collaring.IsOpenEmbOn.invOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.invOn_apply

#check TopComb.Collaring.IsOpenEmbOn.invOn_eq
/-- info: 'TopComb.Collaring.IsOpenEmbOn.invOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.invOn_eq

#check TopComb.Collaring.IsOpenEmbOn.isOpen_dom
/-- info: 'TopComb.Collaring.IsOpenEmbOn.isOpen_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.isOpen_dom

#check TopComb.Collaring.IsOpenEmbOn.isOpen_image
/-- info: 'TopComb.Collaring.IsOpenEmbOn.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.isOpen_image

#check TopComb.Collaring.IsOpenEmbOn.isOpen_image_dom
/-- info: 'TopComb.Collaring.IsOpenEmbOn.isOpen_image_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.isOpen_image_dom

#check TopComb.Collaring.IsOpenEmbOn.mem_nhds_image
/-- info: 'TopComb.Collaring.IsOpenEmbOn.mem_nhds_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.mem_nhds_image

#check TopComb.Collaring.IsOpenEmbOn.mono
/-- info: 'TopComb.Collaring.IsOpenEmbOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.mono

#check TopComb.Collaring.IsOpenEmbOn.of_leftInvOn
/-- info: 'TopComb.Collaring.IsOpenEmbOn.of_leftInvOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.of_leftInvOn

#check TopComb.Collaring.IsOpenEmbOn.union
/-- info: 'TopComb.Collaring.IsOpenEmbOn.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsOpenEmbOn.union

#check TopComb.Collaring.IsTameAt.comp_scale
/-- info: 'TopComb.Collaring.IsTameAt.comp_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsTameAt.comp_scale

#check TopComb.Collaring.IsTameAt.mono
/-- info: 'TopComb.Collaring.IsTameAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.IsTameAt.mono

#check TopComb.Collaring.box_mem_nhds
/-- info: 'TopComb.Collaring.box_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.box_mem_nhds

#check TopComb.Collaring.coe_scale_snd
/-- info: 'TopComb.Collaring.coe_scale_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.coe_scale_snd

#check TopComb.Collaring.coe_toJ
/-- info: 'TopComb.Collaring.coe_toJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.coe_toJ

#check TopComb.Collaring.continuousOn_toJ
/-- info: 'TopComb.Collaring.continuousOn_toJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuousOn_toJ

#check TopComb.Collaring.eventually_le_of_continuous
/-- info: 'TopComb.Collaring.eventually_le_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.eventually_le_of_continuous

#check TopComb.Collaring.exists_box
/-- info: 'TopComb.Collaring.exists_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_box

#check TopComb.Collaring.exists_isTameOn_scale
/-- info: 'TopComb.Collaring.exists_isTameOn_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isTameOn_scale

#check TopComb.Collaring.extendCollar_apply
/-- info: 'TopComb.Collaring.extendCollar_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.extendCollar_apply

#check TopComb.Collaring.invOn_spec
/-- info: 'TopComb.Collaring.invOn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.invOn_spec

#check TopComb.Collaring.isCollarOn_extendCollar
/-- info: 'TopComb.Collaring.isCollarOn_extendCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isCollarOn_extendCollar

#check TopComb.Collaring.isOpenEmbOn_scale
/-- info: 'TopComb.Collaring.isOpenEmbOn_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isOpenEmbOn_scale

#check TopComb.Collaring.scale_fst
/-- info: 'TopComb.Collaring.scale_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_fst

#check TopComb.Collaring.scale_le
/-- info: 'TopComb.Collaring.scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_le

#check TopComb.Collaring.scale_mem_spindle
/-- info: 'TopComb.Collaring.scale_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_mem_spindle

#check TopComb.Collaring.scale_mono
/-- info: 'TopComb.Collaring.scale_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_mono

#check TopComb.Collaring.scale_one
/-- info: 'TopComb.Collaring.scale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_one

#check TopComb.Collaring.scale_zero
/-- info: 'TopComb.Collaring.scale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.scale_zero

#check TopComb.Collaring.tendsto_of_snd_le
/-- info: 'TopComb.Collaring.tendsto_of_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.tendsto_of_snd_le

#check TopComb.Collaring.toJ_coe
/-- info: 'TopComb.Collaring.toJ_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.toJ_coe

#check TopComb.Collaring.exists_equivariant_collar
/-- info: 'TopComb.Collaring.exists_equivariant_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_equivariant_collar

#check TopComb.Collaring.exists_glue
/-- info: 'TopComb.Collaring.exists_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_glue

#check TopComb.Collaring.exists_collar_eq_near
/-- info: 'TopComb.Collaring.exists_collar_eq_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_collar_eq_near

#check TopComb.Collaring.exists_collar_union
/-- info: 'TopComb.Collaring.exists_collar_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_collar_union

#check TopComb.Collaring.exists_cozero_of_iUnion
/-- info: 'TopComb.Collaring.exists_cozero_of_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_cozero_of_iUnion

#check TopComb.Collaring.exists_cozero_separating
/-- info: 'TopComb.Collaring.exists_cozero_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_cozero_separating

#check TopComb.Collaring.exists_homeomorph_eq_id_near
/-- info: 'TopComb.Collaring.exists_homeomorph_eq_id_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_homeomorph_eq_id_near

#check TopComb.Collaring.modCollar
/-- info: 'TopComb.Collaring.modCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modCollar

#check TopComb.Collaring.modTheta
/-- info: 'TopComb.Collaring.modTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modTheta

#check TopComb.Collaring.modThetaInv
/-- info: 'TopComb.Collaring.modThetaInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modThetaInv

#check TopComb.Collaring.transition
/-- info: 'TopComb.Collaring.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition

#check TopComb.Collaring.transitionDom
/-- info: 'TopComb.Collaring.transitionDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transitionDom

#check TopComb.Collaring.ModData
/-- info: 'TopComb.Collaring.ModData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData

#check TopComb.Collaring.ModData.closure_A
/-- info: 'TopComb.Collaring.ModData.closure_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.closure_A

#check TopComb.Collaring.ModData.closure_C
/-- info: 'TopComb.Collaring.ModData.closure_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.closure_C

#check TopComb.Collaring.ModData.closure_subset
/-- info: 'TopComb.Collaring.ModData.closure_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.closure_subset

#check TopComb.Collaring.ModData.continuousOn_modTheta
/-- info: 'TopComb.Collaring.ModData.continuousOn_modTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.continuousOn_modTheta

#check TopComb.Collaring.ModData.continuousOn_modThetaInv
/-- info: 'TopComb.Collaring.ModData.continuousOn_modThetaInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.continuousOn_modThetaInv

#check TopComb.Collaring.ModData.hA
/-- info: 'TopComb.Collaring.ModData.hA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.hA

#check TopComb.Collaring.ModData.hC
/-- info: 'TopComb.Collaring.ModData.hC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.hC

#check TopComb.Collaring.ModData.halfSpindle_subset
/-- info: 'TopComb.Collaring.ModData.halfSpindle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.halfSpindle_subset

#check TopComb.Collaring.ModData.image_modCollar
/-- info: 'TopComb.Collaring.ModData.image_modCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.image_modCollar

#check TopComb.Collaring.ModData.image_modTheta
/-- info: 'TopComb.Collaring.ModData.image_modTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.image_modTheta

#check TopComb.Collaring.ModData.image_subset_dom
/-- info: 'TopComb.Collaring.ModData.image_subset_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.image_subset_dom

#check TopComb.Collaring.ModData.inv_mem_spindle
/-- info: 'TopComb.Collaring.ModData.inv_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.inv_mem_spindle

#check TopComb.Collaring.ModData.isCollarOn_modCollar
/-- info: 'TopComb.Collaring.ModData.isCollarOn_modCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.isCollarOn_modCollar

#check TopComb.Collaring.ModData.isOpenEmbOn_modTheta
/-- info: 'TopComb.Collaring.ModData.isOpenEmbOn_modTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.isOpenEmbOn_modTheta

#check TopComb.Collaring.ModData.isTameAt_modCollar
/-- info: 'TopComb.Collaring.ModData.isTameAt_modCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.isTameAt_modCollar

#check TopComb.Collaring.ModData.modCollar_eq
/-- info: 'TopComb.Collaring.ModData.modCollar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modCollar_eq

#check TopComb.Collaring.ModData.modCollar_of_mem
/-- info: 'TopComb.Collaring.ModData.modCollar_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modCollar_of_mem

#check TopComb.Collaring.ModData.modCollar_of_notMem
/-- info: 'TopComb.Collaring.ModData.modCollar_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modCollar_of_notMem

#check TopComb.Collaring.ModData.modThetaInv_mapsTo
/-- info: 'TopComb.Collaring.ModData.modThetaInv_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modThetaInv_mapsTo

#check TopComb.Collaring.ModData.modThetaInv_mem_spindle
/-- info: 'TopComb.Collaring.ModData.modThetaInv_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modThetaInv_mem_spindle

#check TopComb.Collaring.ModData.modThetaInv_modTheta
/-- info: 'TopComb.Collaring.ModData.modThetaInv_modTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modThetaInv_modTheta

#check TopComb.Collaring.ModData.modTheta_mapsTo
/-- info: 'TopComb.Collaring.ModData.modTheta_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modTheta_mapsTo

#check TopComb.Collaring.ModData.modTheta_mem_spindle
/-- info: 'TopComb.Collaring.ModData.modTheta_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modTheta_mem_spindle

#check TopComb.Collaring.ModData.modTheta_modThetaInv
/-- info: 'TopComb.Collaring.ModData.modTheta_modThetaInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modTheta_modThetaInv

#check TopComb.Collaring.ModData.modTheta_zero
/-- info: 'TopComb.Collaring.ModData.modTheta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.modTheta_zero

#check TopComb.Collaring.ModData.preservesStructureOn_modCollar
/-- info: 'TopComb.Collaring.ModData.preservesStructureOn_modCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.preservesStructureOn_modCollar

#check TopComb.Collaring.ModData.spindle_subset_A
/-- info: 'TopComb.Collaring.ModData.spindle_subset_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.spindle_subset_A

#check TopComb.Collaring.ModData.spindle_subset_C
/-- info: 'TopComb.Collaring.ModData.spindle_subset_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.spindle_subset_C

#check TopComb.Collaring.ModData.spindle_α_subset
/-- info: 'TopComb.Collaring.ModData.spindle_α_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.spindle_α_subset

#check TopComb.Collaring.ModData.spindle_μ_subset
/-- info: 'TopComb.Collaring.ModData.spindle_μ_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.spindle_μ_subset

#check TopComb.Collaring.ModData.straighten_inv_mapsTo
/-- info: 'TopComb.Collaring.ModData.straighten_inv_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.straighten_inv_mapsTo

#check TopComb.Collaring.ModData.straighten_inv_straighten
/-- info: 'TopComb.Collaring.ModData.straighten_inv_straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.straighten_inv_straighten

#check TopComb.Collaring.ModData.straighten_mapsTo
/-- info: 'TopComb.Collaring.ModData.straighten_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.straighten_mapsTo

#check TopComb.Collaring.ModData.straighten_straighten_inv
/-- info: 'TopComb.Collaring.ModData.straighten_straighten_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.straighten_straighten_inv

#check TopComb.Collaring.ModData.transition_inv_image
/-- info: 'TopComb.Collaring.ModData.transition_inv_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.transition_inv_image

#check TopComb.Collaring.ModData.transition_notMem_spindle
/-- info: 'TopComb.Collaring.ModData.transition_notMem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.transition_notMem_spindle

#check TopComb.Collaring.ModData.α_cont
/-- info: 'TopComb.Collaring.ModData.α_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.α_cont

#check TopComb.Collaring.ModData.α_pos
/-- info: 'TopComb.Collaring.ModData.α_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.α_pos

#check TopComb.Collaring.ModData.μ_cont
/-- info: 'TopComb.Collaring.ModData.μ_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.μ_cont

#check TopComb.Collaring.ModData.μ_le_one
/-- info: 'TopComb.Collaring.ModData.μ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.μ_le_one

#check TopComb.Collaring.ModData.μ_nonneg
/-- info: 'TopComb.Collaring.ModData.μ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.ModData.μ_nonneg

#check TopComb.Collaring.continuousOn_transition
/-- info: 'TopComb.Collaring.continuousOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuousOn_transition

#check TopComb.Collaring.exists_modData
/-- info: 'TopComb.Collaring.exists_modData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_modData

#check TopComb.Collaring.injOn_transition
/-- info: 'TopComb.Collaring.injOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.injOn_transition

#check TopComb.Collaring.isOpen_transitionDom
/-- info: 'TopComb.Collaring.isOpen_transitionDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isOpen_transitionDom

#check TopComb.Collaring.modThetaInv_of_mem
/-- info: 'TopComb.Collaring.modThetaInv_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modThetaInv_of_mem

#check TopComb.Collaring.modThetaInv_of_notMem
/-- info: 'TopComb.Collaring.modThetaInv_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modThetaInv_of_notMem

#check TopComb.Collaring.modTheta_of_mem
/-- info: 'TopComb.Collaring.modTheta_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modTheta_of_mem

#check TopComb.Collaring.modTheta_of_notMem
/-- info: 'TopComb.Collaring.modTheta_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.modTheta_of_notMem

#check TopComb.Collaring.transition_eq
/-- info: 'TopComb.Collaring.transition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition_eq

#check TopComb.Collaring.transition_mem_dom
/-- info: 'TopComb.Collaring.transition_mem_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition_mem_dom

#check TopComb.Collaring.transition_spec
/-- info: 'TopComb.Collaring.transition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition_spec

#check TopComb.Collaring.transition_transition
/-- info: 'TopComb.Collaring.transition_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition_transition

#check TopComb.Collaring.transition_zero
/-- info: 'TopComb.Collaring.transition_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.transition_zero

#check TopComb.Collaring.collapse
/-- info: 'TopComb.Collaring.collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse

#check TopComb.Collaring.expand
/-- info: 'TopComb.Collaring.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand

#check TopComb.Collaring.halfSpindle
/-- info: 'TopComb.Collaring.halfSpindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.halfSpindle

#check TopComb.Collaring.spindle
/-- info: 'TopComb.Collaring.spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.spindle

#check TopComb.Collaring.straighten
/-- info: 'TopComb.Collaring.straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten

#check TopComb.Collaring.zeroJ
/-- info: 'TopComb.Collaring.zeroJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.zeroJ

#check TopComb.Collaring.closure_spindle_subset
/-- info: 'TopComb.Collaring.closure_spindle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.closure_spindle_subset

#check TopComb.Collaring.coe_collapse_snd
/-- info: 'TopComb.Collaring.coe_collapse_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.coe_collapse_snd

#check TopComb.Collaring.coe_expand_snd
/-- info: 'TopComb.Collaring.coe_expand_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.coe_expand_snd

#check TopComb.Collaring.coe_zeroJ
/-- info: 'TopComb.Collaring.coe_zeroJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.coe_zeroJ

#check TopComb.Collaring.collapse_expand
/-- info: 'TopComb.Collaring.collapse_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_expand

#check TopComb.Collaring.collapse_fst
/-- info: 'TopComb.Collaring.collapse_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_fst

#check TopComb.Collaring.collapse_mem
/-- info: 'TopComb.Collaring.collapse_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_mem

#check TopComb.Collaring.collapse_mem_spindle
/-- info: 'TopComb.Collaring.collapse_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_mem_spindle

#check TopComb.Collaring.collapse_of_le
/-- info: 'TopComb.Collaring.collapse_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_of_le

#check TopComb.Collaring.collapse_of_le_half
/-- info: 'TopComb.Collaring.collapse_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_of_le_half

#check TopComb.Collaring.collapse_snd_le
/-- info: 'TopComb.Collaring.collapse_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_snd_le

#check TopComb.Collaring.collapse_snd_mono
/-- info: 'TopComb.Collaring.collapse_snd_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.collapse_snd_mono

#check TopComb.Collaring.continuous_collapse
/-- info: 'TopComb.Collaring.continuous_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuous_collapse

#check TopComb.Collaring.continuous_expand
/-- info: 'TopComb.Collaring.continuous_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuous_expand

#check TopComb.Collaring.exists_spindle_subset
/-- info: 'TopComb.Collaring.exists_spindle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_spindle_subset

#check TopComb.Collaring.expand_collapse
/-- info: 'TopComb.Collaring.expand_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_collapse

#check TopComb.Collaring.expand_fst
/-- info: 'TopComb.Collaring.expand_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_fst

#check TopComb.Collaring.expand_mem
/-- info: 'TopComb.Collaring.expand_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_mem

#check TopComb.Collaring.expand_mem_spindle
/-- info: 'TopComb.Collaring.expand_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_mem_spindle

#check TopComb.Collaring.expand_notMem_halfSpindle
/-- info: 'TopComb.Collaring.expand_notMem_halfSpindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_notMem_halfSpindle

#check TopComb.Collaring.expand_of_le
/-- info: 'TopComb.Collaring.expand_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_of_le

#check TopComb.Collaring.expand_snd_le
/-- info: 'TopComb.Collaring.expand_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_snd_le

#check TopComb.Collaring.expand_zero
/-- info: 'TopComb.Collaring.expand_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.expand_zero

#check TopComb.Collaring.fst_mem_closure_of_mem_closure_halfSpindle
/-- info: 'TopComb.Collaring.fst_mem_closure_of_mem_closure_halfSpindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.fst_mem_closure_of_mem_closure_halfSpindle

#check TopComb.Collaring.fst_mem_closure_of_mem_closure_spindle
/-- info: 'TopComb.Collaring.fst_mem_closure_of_mem_closure_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.fst_mem_closure_of_mem_closure_spindle

#check TopComb.Collaring.halfSpindle_subset_spindle
/-- info: 'TopComb.Collaring.halfSpindle_subset_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.halfSpindle_subset_spindle

#check TopComb.Collaring.isOpen_halfSpindle
/-- info: 'TopComb.Collaring.isOpen_halfSpindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isOpen_halfSpindle

#check TopComb.Collaring.isOpen_spindle
/-- info: 'TopComb.Collaring.isOpen_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isOpen_spindle

#check TopComb.Collaring.le_expand_snd
/-- info: 'TopComb.Collaring.le_expand_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.le_expand_snd

#check TopComb.Collaring.mapsTo_straighten
/-- info: 'TopComb.Collaring.mapsTo_straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mapsTo_straighten

#check TopComb.Collaring.mem_halfSpindle
/-- info: 'TopComb.Collaring.mem_halfSpindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mem_halfSpindle

#check TopComb.Collaring.mem_spindle
/-- info: 'TopComb.Collaring.mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mem_spindle

#check TopComb.Collaring.mem_spindle_of_le
/-- info: 'TopComb.Collaring.mem_spindle_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mem_spindle_of_le

#check TopComb.Collaring.mk_zero_mem_spindle
/-- info: 'TopComb.Collaring.mk_zero_mem_spindle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mk_zero_mem_spindle

#check TopComb.Collaring.spindle_mono
/-- info: 'TopComb.Collaring.spindle_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.spindle_mono

#check TopComb.Collaring.straighten_continuousOn
/-- info: 'TopComb.Collaring.straighten_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_continuousOn

#check TopComb.Collaring.straighten_eq_self
/-- info: 'TopComb.Collaring.straighten_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_eq_self

#check TopComb.Collaring.straighten_fst
/-- info: 'TopComb.Collaring.straighten_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_fst

#check TopComb.Collaring.straighten_of_mem
/-- info: 'TopComb.Collaring.straighten_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_of_mem

#check TopComb.Collaring.straighten_of_notMem
/-- info: 'TopComb.Collaring.straighten_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_of_notMem

#check TopComb.Collaring.straighten_straighten
/-- info: 'TopComb.Collaring.straighten_straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_straighten

#check TopComb.Collaring.straighten_zero
/-- info: 'TopComb.Collaring.straighten_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.straighten_zero

#check TopComb.Collaring.zeroJ_le
/-- info: 'TopComb.Collaring.zeroJ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.zeroJ_le

#check TopComb.Collaring.milnorFun
/-- info: 'TopComb.Collaring.milnorFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.milnorFun

#check TopComb.Collaring.milnorSet
/-- info: 'TopComb.Collaring.milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.milnorSet

#check TopComb.Collaring.CollarStep
/-- info: 'TopComb.Collaring.CollarStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep

#check TopComb.Collaring.CollarStep.collar
/-- info: 'TopComb.Collaring.CollarStep.collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.collar

#check TopComb.Collaring.CollarStep.cont
/-- info: 'TopComb.Collaring.CollarStep.cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.cont

#check TopComb.Collaring.CollarStep.nonneg
/-- info: 'TopComb.Collaring.CollarStep.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.nonneg

#check TopComb.Collaring.CollarStep.pos_iff
/-- info: 'TopComb.Collaring.CollarStep.pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.pos_iff

#check TopComb.Collaring.CollarStep.pres
/-- info: 'TopComb.Collaring.CollarStep.pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.pres

#check TopComb.Collaring.CollarStep.tame
/-- info: 'TopComb.Collaring.CollarStep.tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.CollarStep.tame

#check TopComb.Collaring.continuous_milnorFun
/-- info: 'TopComb.Collaring.continuous_milnorFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.continuous_milnorFun

#check TopComb.Collaring.disjoint_milnorSet
/-- info: 'TopComb.Collaring.disjoint_milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.disjoint_milnorSet

#check TopComb.Collaring.exists_isCollarOn_iUnion
/-- info: 'TopComb.Collaring.exists_isCollarOn_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isCollarOn_iUnion

#check TopComb.Collaring.exists_isCollarOn_of_isOpenEmbedding
/-- info: 'TopComb.Collaring.exists_isCollarOn_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isCollarOn_of_isOpenEmbedding

#check TopComb.Collaring.exists_isCollarOn_univ
/-- info: 'TopComb.Collaring.exists_isCollarOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isCollarOn_univ

#check TopComb.Collaring.exists_isCollar_of_locally
/-- info: 'TopComb.Collaring.exists_isCollar_of_locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isCollar_of_locally

#check TopComb.Collaring.finsupport_nonempty
/-- info: 'TopComb.Collaring.finsupport_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.finsupport_nonempty

#check TopComb.Collaring.isCollarOn_empty
/-- info: 'TopComb.Collaring.isCollarOn_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isCollarOn_empty

#check TopComb.Collaring.isOpen_milnorSet
/-- info: 'TopComb.Collaring.isOpen_milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isOpen_milnorSet

#check TopComb.Collaring.isTameOn_empty
/-- info: 'TopComb.Collaring.isTameOn_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.isTameOn_empty

#check TopComb.Collaring.le_of_mem_milnorSet
/-- info: 'TopComb.Collaring.le_of_mem_milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.le_of_mem_milnorSet

#check TopComb.Collaring.locallyFinite_milnorSet
/-- info: 'TopComb.Collaring.locallyFinite_milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.locallyFinite_milnorSet

#check TopComb.Collaring.mem_milnorSet_finsupport
/-- info: 'TopComb.Collaring.mem_milnorSet_finsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.mem_milnorSet_finsupport

#check TopComb.Collaring.milnorFun_nonneg
/-- info: 'TopComb.Collaring.milnorFun_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.milnorFun_nonneg

#check TopComb.Collaring.milnorFun_pos_iff
/-- info: 'TopComb.Collaring.milnorFun_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.milnorFun_pos_iff

#check TopComb.Collaring.milnorSet_subset_tsupport
/-- info: 'TopComb.Collaring.milnorSet_subset_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.milnorSet_subset_tsupport

#check TopComb.Collaring.pos_of_mem_milnorSet
/-- info: 'TopComb.Collaring.pos_of_mem_milnorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.pos_of_mem_milnorSet

#check TopComb.Collaring.sum_le_one
/-- info: 'TopComb.Collaring.sum_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.sum_le_one
