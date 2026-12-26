module

import TopComb.FiniteOrder.DetectedPoints
import TopComb.FiniteOrder.IndexMultiple
import TopComb.FiniteOrder.InteriorFilling
import TopComb.FiniteOrder.PairAdditivity
import TopComb.FiniteOrder.RemovingPoints
import TopComb.FiniteOrder.StandardSpheres
import TopComb.FiniteOrder.SumBoundary
import TopComb.FiniteOrder.SumCollapse
import TopComb.FiniteOrder.SumCollar
import TopComb.FiniteOrder.SumFilling
import TopComb.FiniteOrder.SumFraming
import TopComb.FiniteOrder.SumIndex
import TopComb.FiniteOrder.SumSign

/-! # Axiom audit of the library: homotopy spheres that bound parallelizable manifolds

Prints the statements on connected sums of framed fillings with almost framed closed manifolds that
are used for Section VI.9 of Bredon's *Introduction to Compact Transformation Groups* and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/FiniteOrder.lean`. -/

#check TopComb.exists_strictMono_squeeze
/-- info: 'TopComb.exists_strictMono_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strictMono_squeeze

#check TopComb.OpenCollar.squeeze
/-- info: 'TopComb.OpenCollar.squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.squeeze

#check TopComb.OpenCollar.squeeze_apply
/-- info: 'TopComb.OpenCollar.squeeze_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.squeeze_apply

#check TopComb.OpenCollar.squeeze_eq_self
/-- info: 'TopComb.OpenCollar.squeeze_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.squeeze_eq_self

#check TopComb.OpenCollar.squeeze_mem_strip
/-- info: 'TopComb.OpenCollar.squeeze_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.squeeze_mem_strip

#check TopComb.OpenCollar.dist_squeeze
/-- info: 'TopComb.OpenCollar.dist_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.dist_squeeze

#check TopComb.OpenCollar.injective_squeeze
/-- info: 'TopComb.OpenCollar.injective_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.injective_squeeze

#check TopComb.OpenCollar.lt_dist_squeeze
/-- info: 'TopComb.OpenCollar.lt_dist_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.lt_dist_squeeze

#check TopComb.OpenCollar.paramDiffeomorph
/-- info: 'TopComb.OpenCollar.paramDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.paramDiffeomorph

#check TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_param
/-- info: 'TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_param

#check TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_dist_proj
/-- info: 'TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_dist_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.isLocalDiffeomorphAt_dist_proj

#check TopComb.OpenCollar.IsSmooth.isLocalDiffeomorph_squeeze
/-- info: 'TopComb.OpenCollar.IsSmooth.isLocalDiffeomorph_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.isLocalDiffeomorph_squeeze

#check TopComb.OpenCollar.exists_injective_avoiding_point
/-- info: 'TopComb.OpenCollar.exists_injective_avoiding_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_injective_avoiding_point

#check TopComb.OpenCollar.exists_injective_avoiding
/-- info: 'TopComb.OpenCollar.exists_injective_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_injective_avoiding

#check TopComb.OpenCollar.hasFraming_of_finite_compl
/-- info: 'TopComb.OpenCollar.hasFraming_of_finite_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.hasFraming_of_finite_compl

#check TopComb.FiniteOrder.cupPull_eq_zero_of_restrict
/-- info: 'TopComb.FiniteOrder.cupPull_eq_zero_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.cupPull_eq_zero_of_restrict

#check TopComb.FiniteOrder.mapsTo_id_of_subset
/-- info: 'TopComb.FiniteOrder.mapsTo_id_of_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_id_of_subset

#check TopComb.FiniteOrder.restrictPair
/-- info: 'TopComb.FiniteOrder.restrictPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.restrictPair

#check TopComb.FiniteOrder.restrictPair_pairCup
/-- info: 'TopComb.FiniteOrder.restrictPair_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.restrictPair_pairCup

#check TopComb.FiniteOrder.toAbs_restrictPair
/-- info: 'TopComb.FiniteOrder.toAbs_restrictPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.toAbs_restrictPair

#check TopComb.FiniteOrder.pairCup_restrictPair_eq_zero
/-- info: 'TopComb.FiniteOrder.pairCup_restrictPair_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairCup_restrictPair_eq_zero

#check TopComb.FiniteOrder.pairIndex_eq_add
/-- info: 'TopComb.FiniteOrder.pairIndex_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairIndex_eq_add

#check TopComb.FiniteOrder.subsingleton_absH_of_disjoint
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_of_disjoint

#check TopComb.FiniteOrder.bijective_toAbs
/-- info: 'TopComb.FiniteOrder.bijective_toAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_toAbs

#check TopComb.FiniteOrder.finiteDimensional_absH_of_collar
/-- info: 'TopComb.FiniteOrder.finiteDimensional_absH_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.finiteDimensional_absH_of_collar

#check TopComb.FiniteOrder.pointInversion
/-- info: 'TopComb.FiniteOrder.pointInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pointInversion

#check TopComb.FiniteOrder.pointInversion_infty
/-- info: 'TopComb.FiniteOrder.pointInversion_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pointInversion_infty

#check TopComb.FiniteOrder.pointInversion_coe
/-- info: 'TopComb.FiniteOrder.pointInversion_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pointInversion_coe

#check TopComb.FiniteOrder.norm_inversion_zero_one
/-- info: 'TopComb.FiniteOrder.norm_inversion_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.norm_inversion_zero_one

#check TopComb.FiniteOrder.inversion_ne_zero
/-- info: 'TopComb.FiniteOrder.inversion_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversion_ne_zero

#check TopComb.FiniteOrder.inversionFun
/-- info: 'TopComb.FiniteOrder.inversionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversionFun

#check TopComb.FiniteOrder.inversionFun_zero
/-- info: 'TopComb.FiniteOrder.inversionFun_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversionFun_zero

#check TopComb.FiniteOrder.inversionFun_infty
/-- info: 'TopComb.FiniteOrder.inversionFun_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversionFun_infty

#check TopComb.FiniteOrder.inversionFun_coe
/-- info: 'TopComb.FiniteOrder.inversionFun_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversionFun_coe

#check TopComb.FiniteOrder.inversionFun_inversionFun
/-- info: 'TopComb.FiniteOrder.inversionFun_inversionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inversionFun_inversionFun

#check TopComb.FiniteOrder.continuousOn_pointInversion
/-- info: 'TopComb.FiniteOrder.continuousOn_pointInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.continuousOn_pointInversion

#check TopComb.FiniteOrder.continuous_inversionFun
/-- info: 'TopComb.FiniteOrder.continuous_inversionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.continuous_inversionFun

#check TopComb.FiniteOrder.sphereInversion
/-- info: 'TopComb.FiniteOrder.sphereInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.sphereInversion

#check TopComb.FiniteOrder.flipBall
/-- info: 'TopComb.FiniteOrder.flipBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.flipBall

#check TopComb.FiniteOrder.flipBall_apply
/-- info: 'TopComb.FiniteOrder.flipBall_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.flipBall_apply

#check TopComb.FiniteOrder.flipBall_of_notMem
/-- info: 'TopComb.FiniteOrder.flipBall_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.flipBall_of_notMem

#check TopComb.FiniteOrder.flipBall_mem_range
/-- info: 'TopComb.FiniteOrder.flipBall_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.flipBall_mem_range

#check TopComb.FiniteOrder.openCollapse_eq_zero_iff
/-- info: 'TopComb.FiniteOrder.openCollapse_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.openCollapse_eq_zero_iff

#check TopComb.FiniteOrder.continuous_flipBall
/-- info: 'TopComb.FiniteOrder.continuous_flipBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.continuous_flipBall

#check TopComb.FiniteOrder.collapseLeft
/-- info: 'TopComb.FiniteOrder.collapseLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseLeft

#check TopComb.FiniteOrder.collapseRight
/-- info: 'TopComb.FiniteOrder.collapseRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseRight

#check TopComb.FiniteOrder.collapseLeft_inl
/-- info: 'TopComb.FiniteOrder.collapseLeft_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseLeft_inl

#check TopComb.FiniteOrder.collapseLeft_inr
/-- info: 'TopComb.FiniteOrder.collapseLeft_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseLeft_inr

#check TopComb.FiniteOrder.collapseRight_inl
/-- info: 'TopComb.FiniteOrder.collapseRight_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseRight_inl

#check TopComb.FiniteOrder.collapseRight_inr
/-- info: 'TopComb.FiniteOrder.collapseRight_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseRight_inr

#check TopComb.FiniteOrder.mem_range_inl_or_inr
/-- info: 'TopComb.FiniteOrder.mem_range_inl_or_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mem_range_inl_or_inr

#check TopComb.FiniteOrder.inl_mem_range_inr_iff
/-- info: 'TopComb.FiniteOrder.inl_mem_range_inr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inl_mem_range_inr_iff

#check TopComb.FiniteOrder.inr_mem_range_inl_iff
/-- info: 'TopComb.FiniteOrder.inr_mem_range_inl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.inr_mem_range_inl_iff

#check TopComb.FiniteOrder.collapseLeft_mem_range_iff
/-- info: 'TopComb.FiniteOrder.collapseLeft_mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseLeft_mem_range_iff

#check TopComb.FiniteOrder.collapseRight_mem_range_iff
/-- info: 'TopComb.FiniteOrder.collapseRight_mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.collapseRight_mem_range_iff

#check TopComb.FiniteOrder.openCollapse_collapseRight
/-- info: 'TopComb.FiniteOrder.openCollapse_collapseRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.openCollapse_collapseRight

#check TopComb.FiniteOrder.bijective_pairPull_of_comp_left
/-- info: 'TopComb.FiniteOrder.bijective_pairPull_of_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_pairPull_of_comp_left

#check TopComb.FiniteOrder.restrictPair_pairPull
/-- info: 'TopComb.FiniteOrder.restrictPair_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.restrictPair_pairPull

#check TopComb.FiniteOrder.pairPull_restrictPair
/-- info: 'TopComb.FiniteOrder.pairPull_restrictPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairPull_restrictPair

#check TopComb.FiniteOrder.pairIndex_restrict
/-- info: 'TopComb.FiniteOrder.pairIndex_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairIndex_restrict

#check TopComb.FiniteOrder.subsingleton_absH_of_range
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_of_range

#check TopComb.FiniteOrder.subsingleton_absH_compl_zero
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_compl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_compl_zero

#check TopComb.FiniteOrder.subsingleton_absH_ball
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_ball

#check TopComb.FiniteOrder.bijective_pairPull_collapseLeft
/-- info: 'TopComb.FiniteOrder.bijective_pairPull_collapseLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_pairPull_collapseLeft

#check TopComb.FiniteOrder.bijective_pairPull_collapseRight
/-- info: 'TopComb.FiniteOrder.bijective_pairPull_collapseRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_pairPull_collapseRight

#check TopComb.FiniteOrder.subsingleton_absH_union_ball
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_union_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_union_ball

#check TopComb.FiniteOrder.subsingleton_absH_neck
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_neck

#check TopComb.FiniteOrder.subsingleton_absH_preimage
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_preimage

#check TopComb.FiniteOrder.mapsTo_collapseRight
/-- info: 'TopComb.FiniteOrder.mapsTo_collapseRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_collapseRight

#check TopComb.FiniteOrder.pairIndex_connectedSum
/-- info: 'TopComb.FiniteOrder.pairIndex_connectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairIndex_connectedSum

#check TopComb.FiniteOrder.exists_relRepresents_coboundary
/-- info: 'TopComb.FiniteOrder.exists_relRepresents_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_relRepresents_coboundary

#check TopComb.FiniteOrder.pairPull_reflection
/-- info: 'TopComb.FiniteOrder.pairPull_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairPull_reflection

#check TopComb.FiniteOrder.mapsTo_openCollapse
/-- info: 'TopComb.FiniteOrder.mapsTo_openCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_openCollapse

#check TopComb.FiniteOrder.mapsTo_openCollapse_range
/-- info: 'TopComb.FiniteOrder.mapsTo_openCollapse_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_openCollapse_range

#check TopComb.FiniteOrder.bijective_pairPull_openCollapse
/-- info: 'TopComb.FiniteOrder.bijective_pairPull_openCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_pairPull_openCollapse

#check TopComb.FiniteOrder.mapsTo_sphereInversion
/-- info: 'TopComb.FiniteOrder.mapsTo_sphereInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_sphereInversion

#check TopComb.FiniteOrder.bijective_pairPull_sphereInversion
/-- info: 'TopComb.FiniteOrder.bijective_pairPull_sphereInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_pairPull_sphereInversion

#check TopComb.FiniteOrder.bijective_toAbs_compl_infty
/-- info: 'TopComb.FiniteOrder.bijective_toAbs_compl_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_toAbs_compl_infty

#check TopComb.FiniteOrder.bijective_toAbs_compl_zero
/-- info: 'TopComb.FiniteOrder.bijective_toAbs_compl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.bijective_toAbs_compl_zero

#check TopComb.FiniteOrder.absPull_onePoint_reflection
/-- info: 'TopComb.FiniteOrder.absPull_onePoint_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.absPull_onePoint_reflection

#check TopComb.FiniteOrder.IsGoodPoint
/-- info: 'TopComb.FiniteOrder.IsGoodPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.IsGoodPoint

#check TopComb.FiniteOrder.ballCollapse
/-- info: 'TopComb.FiniteOrder.ballCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.ballCollapse

#check TopComb.FiniteOrder.mapsTo_ballCollapse
/-- info: 'TopComb.FiniteOrder.mapsTo_ballCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_ballCollapse

#check TopComb.FiniteOrder.mapsTo_ballCollapse_range
/-- info: 'TopComb.FiniteOrder.mapsTo_ballCollapse_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.mapsTo_ballCollapse_range

#check TopComb.FiniteOrder.rightClass
/-- info: 'TopComb.FiniteOrder.rightClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.rightClass

#check TopComb.FiniteOrder.leftClass
/-- info: 'TopComb.FiniteOrder.leftClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.leftClass

#check TopComb.FiniteOrder.pairPull_rightClass
/-- info: 'TopComb.FiniteOrder.pairPull_rightClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairPull_rightClass

#check TopComb.FiniteOrder.exists_ball_index
/-- info: 'TopComb.FiniteOrder.exists_ball_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_ball_index

#check TopComb.FramedManifolds.HasBoundaryValue.eq
/-- info: 'TopComb.FramedManifolds.HasBoundaryValue.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.HasBoundaryValue.eq

#check TopComb.FiniteOrder.IsDetected
/-- info: 'TopComb.FiniteOrder.IsDetected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.IsDetected

#check TopComb.FiniteOrder.isChainOf_zsmul
/-- info: 'TopComb.FiniteOrder.isChainOf_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.isChainOf_zsmul

#check TopComb.FiniteOrder.IsDetected.of_comp
/-- info: 'TopComb.FiniteOrder.IsDetected.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.IsDetected.of_comp

#check TopComb.FiniteOrder.pairEval_zsmul
/-- info: 'TopComb.FiniteOrder.pairEval_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.pairEval_zsmul

#check TopComb.FiniteOrder.subsingleton_absH_of_noncompact
/-- info: 'TopComb.FiniteOrder.subsingleton_absH_of_noncompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.subsingleton_absH_of_noncompact

#check TopComb.FiniteOrder.IsDetected.isGoodPoint
/-- info: 'TopComb.FiniteOrder.IsDetected.isGoodPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.IsDetected.isGoodPoint

#check TopComb.FiniteOrder.homology_eq_zero_of_contractible
/-- info: 'TopComb.FiniteOrder.homology_eq_zero_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.homology_eq_zero_of_contractible

#check TopComb.FiniteOrder.homMap_compl_eq_zero
/-- info: 'TopComb.FiniteOrder.homMap_compl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.homMap_compl_eq_zero

#check TopComb.FiniteOrder.homMap_inl_eq_zero
/-- info: 'TopComb.FiniteOrder.homMap_inl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.homMap_inl_eq_zero

#check TopComb.FiniteOrder.exists_collar_connectedSum
/-- info: 'TopComb.FiniteOrder.exists_collar_connectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_collar_connectedSum

#check TopComb.FiniteOrder.exists_ball_subset
/-- info: 'TopComb.FiniteOrder.exists_ball_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_ball_subset

#check TopComb.FiniteOrder.hasFraming_connectedSum_of_finite_compl
/-- info: 'TopComb.FiniteOrder.hasFraming_connectedSum_of_finite_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.hasFraming_connectedSum_of_finite_compl

#check TopComb.FiniteOrder.noncompactSpace_of_collar
/-- info: 'TopComb.FiniteOrder.noncompactSpace_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.noncompactSpace_of_collar

#check TopComb.FiniteOrder.IsDetected.shrink
/-- info: 'TopComb.FiniteOrder.IsDetected.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.IsDetected.shrink

#check TopComb.FiniteOrder.detectedPoints
/-- info: 'TopComb.FiniteOrder.detectedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.detectedPoints

#check TopComb.FiniteOrder.exists_sum_filling
/-- info: 'TopComb.FiniteOrder.exists_sum_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_sum_filling

#check TopComb.FiniteOrder.connectedSpace_interior
/-- info: 'TopComb.FiniteOrder.connectedSpace_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.connectedSpace_interior

#check TopComb.FiniteOrder.homMap_squeeze_injective
/-- info: 'TopComb.FiniteOrder.homMap_squeeze_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.homMap_squeeze_injective

#check TopComb.FiniteOrder.homMap_slice_interior
/-- info: 'TopComb.FiniteOrder.homMap_slice_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.homMap_slice_interior

#check TopComb.FiniteOrder.isDetected_interior
/-- info: 'TopComb.FiniteOrder.isDetected_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.isDetected_interior

#check TopComb.FiniteOrder.infinite_le_dist
/-- info: 'TopComb.FiniteOrder.infinite_le_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.infinite_le_dist

#check TopComb.FiniteOrder.isDetected_of_isRelFundamentalClass
/-- info: 'TopComb.FiniteOrder.isDetected_of_isRelFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.isDetected_of_isRelFundamentalClass

#check TopComb.FiniteOrder.exists_filling_of_isParallelizable
/-- info: 'TopComb.FiniteOrder.exists_filling_of_isParallelizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_filling_of_isParallelizable

#check TopComb.FiniteOrder.exists_index_eq_zero
/-- info: 'TopComb.FiniteOrder.exists_index_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_index_eq_zero

#check TopComb.FiniteOrder.fundamentalClass_ne_zero
/-- info: 'TopComb.FiniteOrder.fundamentalClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.fundamentalClass_ne_zero

#check TopComb.FiniteOrder.exists_connected_filling
/-- info: 'TopComb.FiniteOrder.exists_connected_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_connected_filling

#check TopComb.FiniteOrder.exists_index_multiple
/-- info: 'TopComb.FiniteOrder.exists_index_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteOrder.exists_index_multiple

#check @TopComb.SemifreeCorollaries.hasStandardIndexMultiple
/-- info: 'TopComb.SemifreeCorollaries.hasStandardIndexMultiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SemifreeCorollaries.hasStandardIndexMultiple
