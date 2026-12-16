module

import TopComb.TransformationGroups.ConicalOrbit

/-! # Axiom audit of the library: open cones and conical orbit structures

Prints the results on open cones and conical labelled spaces (Bredon, *Introduction to Compact
Transformation Groups*, Definition II.8.1 and Theorem II.8.2) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ConicalOrbit.lean`. -/

#check TopComb.LocallyFinite.exists_continuous_glue
/-- info: 'TopComb.LocallyFinite.exists_continuous_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyFinite.exists_continuous_glue

#check TopComb.OpenCone
/-- info: 'TopComb.OpenCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone

#check TopComb.OpenCone.instTopologicalSpace
/-- info: 'TopComb.OpenCone.instTopologicalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.instTopologicalSpace

#check TopComb.OpenCone.setoid
/-- info: 'TopComb.OpenCone.setoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.setoid

#check TopComb.OpenCone.mk
/-- info: 'TopComb.OpenCone.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk

#check TopComb.OpenCone.mk_eq_mk
/-- info: 'TopComb.OpenCone.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_eq_mk

#check TopComb.OpenCone.mk_zero_eq
/-- info: 'TopComb.OpenCone.mk_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_zero_eq

#check TopComb.OpenCone.mk_eq_mk_of_ne_zero
/-- info: 'TopComb.OpenCone.mk_eq_mk_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_eq_mk_of_ne_zero

#check TopComb.OpenCone.ind
/-- info: 'TopComb.OpenCone.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.ind

#check TopComb.OpenCone.exists_eq_mk
/-- info: 'TopComb.OpenCone.exists_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.exists_eq_mk

#check TopComb.OpenCone.vertex
/-- info: 'TopComb.OpenCone.vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.vertex

#check TopComb.OpenCone.mk_zero
/-- info: 'TopComb.OpenCone.mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_zero

#check TopComb.OpenCone.instNonempty
/-- info: 'TopComb.OpenCone.instNonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.instNonempty

#check TopComb.OpenCone.lift
/-- info: 'TopComb.OpenCone.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.lift

#check TopComb.OpenCone.lift_mk
/-- info: 'TopComb.OpenCone.lift_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.lift_mk

#check TopComb.OpenCone.radius
/-- info: 'TopComb.OpenCone.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.radius

#check TopComb.OpenCone.radius_mk
/-- info: 'TopComb.OpenCone.radius_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.radius_mk

#check TopComb.OpenCone.eq_mk_zero_of_radius_eq_zero
/-- info: 'TopComb.OpenCone.eq_mk_zero_of_radius_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.eq_mk_zero_of_radius_eq_zero

#check TopComb.OpenCone.label
/-- info: 'TopComb.OpenCone.label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.label

#check TopComb.OpenCone.label_mk
/-- info: 'TopComb.OpenCone.label_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.label_mk

#check TopComb.OpenCone.label_mk_of_ne_zero
/-- info: 'TopComb.OpenCone.label_mk_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.label_mk_of_ne_zero

#check TopComb.OpenCone.label_eq_none_iff
/-- info: 'TopComb.OpenCone.label_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.label_eq_none_iff

#check TopComb.OpenCone.eq_mk_of_label_eq_some
/-- info: 'TopComb.OpenCone.eq_mk_of_label_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.eq_mk_of_label_eq_some

#check TopComb.OpenCone.scale
/-- info: 'TopComb.OpenCone.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale

#check TopComb.OpenCone.scale_mk
/-- info: 'TopComb.OpenCone.scale_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale_mk

#check TopComb.OpenCone.radius_scale
/-- info: 'TopComb.OpenCone.radius_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.radius_scale

#check TopComb.OpenCone.scale_scale
/-- info: 'TopComb.OpenCone.scale_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale_scale

#check TopComb.OpenCone.scale_one
/-- info: 'TopComb.OpenCone.scale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale_one

#check TopComb.OpenCone.scale_inv_scale
/-- info: 'TopComb.OpenCone.scale_inv_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale_inv_scale

#check TopComb.OpenCone.scale_scale_inv
/-- info: 'TopComb.OpenCone.scale_scale_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scale_scale_inv

#check TopComb.OpenCone.label_scale
/-- info: 'TopComb.OpenCone.label_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.label_scale

#check TopComb.OpenCone.below
/-- info: 'TopComb.OpenCone.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.below

#check TopComb.OpenCone.atMost
/-- info: 'TopComb.OpenCone.atMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.atMost

#check TopComb.OpenCone.mk_mem_below
/-- info: 'TopComb.OpenCone.mk_mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_mem_below

#check TopComb.OpenCone.mk_mem_atMost
/-- info: 'TopComb.OpenCone.mk_mem_atMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_mem_atMost

#check TopComb.OpenCone.isQuotientMap_mk
/-- info: 'TopComb.OpenCone.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isQuotientMap_mk

#check TopComb.OpenCone.continuous_mk
/-- info: 'TopComb.OpenCone.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_mk

#check TopComb.OpenCone.continuous_lift
/-- info: 'TopComb.OpenCone.continuous_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_lift

#check TopComb.OpenCone.continuous_radius
/-- info: 'TopComb.OpenCone.continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_radius

#check TopComb.OpenCone.continuous_scale
/-- info: 'TopComb.OpenCone.continuous_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_scale

#check TopComb.OpenCone.scaleHomeomorph
/-- info: 'TopComb.OpenCone.scaleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.scaleHomeomorph

#check TopComb.OpenCone.isOpen_iff
/-- info: 'TopComb.OpenCone.isOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isOpen_iff

#check TopComb.OpenCone.isOpen_below
/-- info: 'TopComb.OpenCone.isOpen_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isOpen_below

#check TopComb.OpenCone.exists_atMost_subset
/-- info: 'TopComb.OpenCone.exists_atMost_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.exists_atMost_subset

#check TopComb.OpenCone.RadialData
/-- info: 'TopComb.OpenCone.RadialData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData

#check TopComb.OpenCone.RadialData.bwd_mono
/-- info: 'TopComb.OpenCone.RadialData.bwd_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.bwd_mono

#check TopComb.OpenCone.RadialData.symm
/-- info: 'TopComb.OpenCone.RadialData.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.symm

#check TopComb.OpenCone.RadialData.fwd_le_fwd_iff
/-- info: 'TopComb.OpenCone.RadialData.fwd_le_fwd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.fwd_le_fwd_iff

#check TopComb.OpenCone.RadialData.fwd_lt_fwd_iff
/-- info: 'TopComb.OpenCone.RadialData.fwd_lt_fwd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.fwd_lt_fwd_iff

#check TopComb.OpenCone.RadialData.fwd_pos
/-- info: 'TopComb.OpenCone.RadialData.fwd_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.fwd_pos

#check TopComb.OpenCone.RadialData.map
/-- info: 'TopComb.OpenCone.RadialData.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.map

#check TopComb.OpenCone.RadialData.map_mk
/-- info: 'TopComb.OpenCone.RadialData.map_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.map_mk

#check TopComb.OpenCone.RadialData.map_mk_of_fwd_eq
/-- info: 'TopComb.OpenCone.RadialData.map_mk_of_fwd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.map_mk_of_fwd_eq

#check TopComb.OpenCone.RadialData.coe_radius_map_mk
/-- info: 'TopComb.OpenCone.RadialData.coe_radius_map_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.coe_radius_map_mk

#check TopComb.OpenCone.RadialData.symm_map_map
/-- info: 'TopComb.OpenCone.RadialData.symm_map_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.symm_map_map

#check TopComb.OpenCone.RadialData.map_symm_map
/-- info: 'TopComb.OpenCone.RadialData.map_symm_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.map_symm_map

#check TopComb.OpenCone.RadialData.continuous_map
/-- info: 'TopComb.OpenCone.RadialData.continuous_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.continuous_map

#check TopComb.OpenCone.RadialData.toHomeomorph
/-- info: 'TopComb.OpenCone.RadialData.toHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.toHomeomorph

#check TopComb.OpenCone.RadialData.label_map
/-- info: 'TopComb.OpenCone.RadialData.label_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.RadialData.label_map

#check TopComb.OpenCone.plFun
/-- info: 'TopComb.OpenCone.plFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun

#check TopComb.OpenCone.plFun_of_le
/-- info: 'TopComb.OpenCone.plFun_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_of_le

#check TopComb.OpenCone.plFun_of_mem
/-- info: 'TopComb.OpenCone.plFun_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_of_mem

#check TopComb.OpenCone.plFun_of_ge
/-- info: 'TopComb.OpenCone.plFun_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_of_ge

#check TopComb.OpenCone.plFun_mono
/-- info: 'TopComb.OpenCone.plFun_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_mono

#check TopComb.OpenCone.plFun_zero
/-- info: 'TopComb.OpenCone.plFun_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_zero

#check TopComb.OpenCone.plFun_plFun
/-- info: 'TopComb.OpenCone.plFun_plFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plFun_plFun

#check TopComb.OpenCone.continuous_plFun
/-- info: 'TopComb.OpenCone.continuous_plFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_plFun

#check TopComb.OpenCone.plData
/-- info: 'TopComb.OpenCone.plData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plData

#check TopComb.OpenCone.plData_fwd_left
/-- info: 'TopComb.OpenCone.plData_fwd_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plData_fwd_left

#check TopComb.OpenCone.plData_fwd_right
/-- info: 'TopComb.OpenCone.plData_fwd_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.plData_fwd_right

#check TopComb.OpenCone.IsNormalEmbedding
/-- info: 'TopComb.OpenCone.IsNormalEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.IsNormalEmbedding

#check TopComb.OpenCone.IsNormalEmbedding.exists_homeomorph
/-- info: 'TopComb.OpenCone.IsNormalEmbedding.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.IsNormalEmbedding.exists_homeomorph

#check TopComb.OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding
/-- info: 'TopComb.OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding

#check TopComb.IsConical
/-- info: 'TopComb.IsConical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConical

#check TopComb.IsConical.exists_homeomorph_eventuallyEq
/-- info: 'TopComb.IsConical.exists_homeomorph_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConical.exists_homeomorph_eventuallyEq
