module

import TopComb.BaseBordism.SmoothIdempotents
import TopComb.BaseBordism.TransverseSections
import TopComb.BaseBordism.ThomSpaces
import TopComb.BaseBordism.GysinMaps
import TopComb.BaseBordism.BoundaryForms
import TopComb.BaseBordism.NormalClasses
import TopComb.BaseBordism.SectionCharts
import TopComb.BaseBordism.RelativeProducts
import TopComb.BaseBordism.Nonvanishing
import TopComb.BaseBordism.ComponentForms
import TopComb.BaseBordism.NullHomotopies
import TopComb.BaseBordism.Copies
import TopComb.BaseBordism.LinearProducts
import TopComb.BaseBordism.TransverseZeroSets
import TopComb.BaseBordism.SectionCollapses
import TopComb.BaseBordism.ThomConnectivity
import TopComb.BaseBordism.ThomHomology
import TopComb.BaseBordism.IndexVanishing

/-! # Axiom audit of the library: zero sets of sections over a rationally trivial base

Prints the main statements of `TopComb.BaseBordism` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BaseBordism.lean`. -/

#check TopComb.BaseBordism.exists_smooth_sqrt
/-- info: 'TopComb.BaseBordism.exists_smooth_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_smooth_sqrt

#check TopComb.BaseBordism.exists_retraction_idempotents
/-- info: 'TopComb.BaseBordism.exists_retraction_idempotents' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_retraction_idempotents

#check TopComb.BaseBordism.exists_uniform_retraction
/-- info: 'TopComb.BaseBordism.exists_uniform_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_uniform_retraction

#check TopComb.BaseBordism.exists_smooth_approx
/-- info: 'TopComb.BaseBordism.exists_smooth_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_smooth_approx

#check TopComb.BaseBordism.exists_regular_vector
/-- info: 'TopComb.BaseBordism.exists_regular_vector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_regular_vector

#check TopComb.BaseBordism.exists_transverse_section
/-- info: 'TopComb.BaseBordism.exists_transverse_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_transverse_section

#check TopComb.BaseBordism.Tot.pt_of
/-- info: 'TopComb.BaseBordism.Tot.pt_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.pt_of

#check TopComb.BaseBordism.Tot.vec_of
/-- info: 'TopComb.BaseBordism.Tot.vec_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.vec_of

#check TopComb.BaseBordism.Tot.apply_vec
/-- info: 'TopComb.BaseBordism.Tot.apply_vec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.apply_vec

#check TopComb.BaseBordism.Tot.ext
/-- info: 'TopComb.BaseBordism.Tot.ext' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.ext

#check TopComb.BaseBordism.Tot.continuous_pt
/-- info: 'TopComb.BaseBordism.Tot.continuous_pt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.continuous_pt

#check TopComb.BaseBordism.Tot.continuous_vec
/-- info: 'TopComb.BaseBordism.Tot.continuous_vec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.continuous_vec

#check TopComb.BaseBordism.Tot.continuous_iff
/-- info: 'TopComb.BaseBordism.Tot.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.Tot.continuous_iff

#check TopComb.BaseBordism.ThomSpace.coe_injective
/-- info: 'TopComb.BaseBordism.ThomSpace.coe_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.coe_injective

#check TopComb.BaseBordism.ThomSpace.coe_ne_infty
/-- info: 'TopComb.BaseBordism.ThomSpace.coe_ne_infty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.coe_ne_infty

#check TopComb.BaseBordism.ThomSpace.exists_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.exists_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.exists_coe

#check TopComb.BaseBordism.ThomSpace.isOpen_iff
/-- info: 'TopComb.BaseBordism.ThomSpace.isOpen_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.isOpen_iff

#check TopComb.BaseBordism.ThomSpace.isOpenEmbedding_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.isOpenEmbedding_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.isOpenEmbedding_coe

#check TopComb.BaseBordism.ThomSpace.continuous_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.continuous_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.continuous_coe

#check TopComb.BaseBordism.ThomSpace.isClosed_norm_le
/-- info: 'TopComb.BaseBordism.ThomSpace.isClosed_norm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.isClosed_norm_le

#check TopComb.BaseBordism.ThomSpace.isOpen_ne_infty
/-- info: 'TopComb.BaseBordism.ThomSpace.isOpen_ne_infty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.isOpen_ne_infty

#check TopComb.BaseBordism.ThomSpace.continuous_iff
/-- info: 'TopComb.BaseBordism.ThomSpace.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.continuous_iff

#check TopComb.BaseBordism.ThomSpace.vec_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.vec_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.vec_coe

#check TopComb.BaseBordism.ThomSpace.proj_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.proj_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.proj_coe

#check TopComb.BaseBordism.ThomSpace.coe_toTot
/-- info: 'TopComb.BaseBordism.ThomSpace.coe_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.coe_toTot

#check TopComb.BaseBordism.ThomSpace.toTot_coe
/-- info: 'TopComb.BaseBordism.ThomSpace.toTot_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.toTot_coe

#check TopComb.BaseBordism.ThomSpace.vec_toTot
/-- info: 'TopComb.BaseBordism.ThomSpace.vec_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.vec_toTot

#check TopComb.BaseBordism.ThomSpace.proj_toTot
/-- info: 'TopComb.BaseBordism.ThomSpace.proj_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.proj_toTot

#check TopComb.BaseBordism.ThomSpace.continuous_toTot
/-- info: 'TopComb.BaseBordism.ThomSpace.continuous_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.continuous_toTot

#check TopComb.BaseBordism.ThomSpace.continuousOn_vec
/-- info: 'TopComb.BaseBordism.ThomSpace.continuousOn_vec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.continuousOn_vec

#check TopComb.BaseBordism.ThomSpace.continuousOn_proj
/-- info: 'TopComb.BaseBordism.ThomSpace.continuousOn_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.continuousOn_proj

#check TopComb.BaseBordism.ThomSpace.proj_vec
/-- info: 'TopComb.BaseBordism.ThomSpace.proj_vec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.proj_vec

#check TopComb.BaseBordism.mapsTo_res
/-- info: 'TopComb.BaseBordism.mapsTo_res' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mapsTo_res

#check TopComb.BaseBordism.bijective_res
/-- info: 'TopComb.BaseBordism.bijective_res' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.bijective_res

#check TopComb.BaseBordism.mapsTo_inclusionMap
/-- info: 'TopComb.BaseBordism.mapsTo_inclusionMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mapsTo_inclusionMap

#check TopComb.BaseBordism.pairPull_inclusionMap_res
/-- info: 'TopComb.BaseBordism.pairPull_inclusionMap_res' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_inclusionMap_res

#check TopComb.BaseBordism.pairPull_cupRel
/-- info: 'TopComb.BaseBordism.pairPull_cupRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_cupRel

#check TopComb.BaseBordism.IsGysin.comp
/-- info: 'TopComb.BaseBordism.IsGysin.comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsGysin.comp

#check TopComb.BaseBordism.res_gysin
/-- info: 'TopComb.BaseBordism.res_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.res_gysin

#check TopComb.BaseBordism.isGysin_gysin
/-- info: 'TopComb.BaseBordism.isGysin_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isGysin_gysin

#check TopComb.BaseBordism.isOpen_forall_unitInterval
/-- info: 'TopComb.BaseBordism.isOpen_forall_unitInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isOpen_forall_unitInterval

#check TopComb.BaseBordism.IsGysin.eq_gysin
/-- info: 'TopComb.BaseBordism.IsGysin.eq_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsGysin.eq_gysin

#check TopComb.BaseBordism.HasCylinderEnd.isCompact_end
/-- info: 'TopComb.BaseBordism.HasCylinderEnd.isCompact_end' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.HasCylinderEnd.isCompact_end

#check TopComb.BaseBordism.HasCylinderEnd.exists_push
/-- info: 'TopComb.BaseBordism.HasCylinderEnd.exists_push' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.HasCylinderEnd.exists_push

#check TopComb.BaseBordism.HasCylinderEnd.absPull_endMap_endProj
/-- info: 'TopComb.BaseBordism.HasCylinderEnd.absPull_endMap_endProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.HasCylinderEnd.absPull_endMap_endProj

#check TopComb.BaseBordism.HasCylinderEnd.absPull_endProj_endMap
/-- info: 'TopComb.BaseBordism.HasCylinderEnd.absPull_endProj_endMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.HasCylinderEnd.absPull_endProj_endMap

#check TopComb.BaseBordism.HasCylinderEnd.mapsTo_slice
/-- info: 'TopComb.BaseBordism.HasCylinderEnd.mapsTo_slice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.HasCylinderEnd.mapsTo_slice

#check TopComb.BaseBordism.cupIndex_gysin_eq_zero
/-- info: 'TopComb.BaseBordism.cupIndex_gysin_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_gysin_eq_zero

#check TopComb.BaseBordism.IsThomChart.isOpenEmbedding_zeroChart
/-- info: 'TopComb.BaseBordism.IsThomChart.isOpenEmbedding_zeroChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsThomChart.isOpenEmbedding_zeroChart

#check TopComb.BaseBordism.IsThomChart.pairPull_eq
/-- info: 'TopComb.BaseBordism.IsThomChart.pairPull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsThomChart.pairPull_eq

#check TopComb.BaseBordism.IsThomChart.homotopicWith_smul
/-- info: 'TopComb.BaseBordism.IsThomChart.homotopicWith_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsThomChart.homotopicWith_smul

#check TopComb.BaseBordism.IsThomChart.localOrientationEquiv_eq
/-- info: 'TopComb.BaseBordism.IsThomChart.localOrientationEquiv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsThomChart.localOrientationEquiv_eq

#check TopComb.BaseBordism.nonempty_orientation_of_isThomChart
/-- info: 'TopComb.BaseBordism.nonempty_orientation_of_isThomChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.nonempty_orientation_of_isThomChart

#check TopComb.BaseBordism.eq_zero_of_dist_lt_one
/-- info: 'TopComb.BaseBordism.eq_zero_of_dist_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.eq_zero_of_dist_lt_one

#check TopComb.BaseBordism.finrank_range_le_of_dist_lt_one
/-- info: 'TopComb.BaseBordism.finrank_range_le_of_dist_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.finrank_range_le_of_dist_lt_one

#check TopComb.BaseBordism.mapsTo_fibreMap
/-- info: 'TopComb.BaseBordism.mapsTo_fibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mapsTo_fibreMap

#check TopComb.BaseBordism.exists_generator
/-- info: 'TopComb.BaseBordism.exists_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_generator

#check TopComb.BaseBordism.exists_det_neg
/-- info: 'TopComb.BaseBordism.exists_det_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_det_neg

#check TopComb.BaseBordism.IsTransverseSection.continuous_section
/-- info: 'TopComb.BaseBordism.IsTransverseSection.continuous_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.continuous_section

#check TopComb.BaseBordism.IsTransverseSection.continuous_proj
/-- info: 'TopComb.BaseBordism.IsTransverseSection.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.continuous_proj

#check TopComb.BaseBordism.IsTransverseSection.proj_proj
/-- info: 'TopComb.BaseBordism.IsTransverseSection.proj_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.proj_proj

#check TopComb.BaseBordism.IsTransverseSection.mapsTo_toTot
/-- info: 'TopComb.BaseBordism.IsTransverseSection.mapsTo_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.mapsTo_toTot

#check TopComb.BaseBordism.IsTransverseSection.exists_isThomChart
/-- info: 'TopComb.BaseBordism.IsTransverseSection.exists_isThomChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.exists_isThomChart

#check TopComb.BaseBordism.IsTransverseSection.isLinearTransition
/-- info: 'TopComb.BaseBordism.IsTransverseSection.isLinearTransition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.isLinearTransition

#check TopComb.BaseBordism.IsTransverseSection.exists_orientation_zeros
/-- info: 'TopComb.BaseBordism.IsTransverseSection.exists_orientation_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseSection.exists_orientation_zeros

#check TopComb.BaseBordism.pairPull_relCup
/-- info: 'TopComb.BaseBordism.pairPull_relCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_relCup

#check TopComb.BaseBordism.relCup_pairPull
/-- info: 'TopComb.BaseBordism.relCup_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_pairPull

#check TopComb.BaseBordism.relCup_eq_of_homotopy
/-- info: 'TopComb.BaseBordism.relCup_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_eq_of_homotopy

#check TopComb.BaseBordism.relCup_eq_cupPull
/-- info: 'TopComb.BaseBordism.relCup_eq_cupPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_eq_cupPull

#check TopComb.BaseBordism.injective_toAbs_onePoint
/-- info: 'TopComb.BaseBordism.injective_toAbs_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.injective_toAbs_onePoint

#check TopComb.BaseBordism.exists_onePoint_class_ne_zero
/-- info: 'TopComb.BaseBordism.exists_onePoint_class_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_onePoint_class_ne_zero

#check TopComb.BaseBordism.relCup_ne_zero
/-- info: 'TopComb.BaseBordism.relCup_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_ne_zero

#check TopComb.BaseBordism.pairPull_relCup_id
/-- info: 'TopComb.BaseBordism.pairPull_relCup_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_relCup_id

#check TopComb.BaseBordism.res_pairPull_id
/-- info: 'TopComb.BaseBordism.res_pairPull_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.res_pairPull_id

#check TopComb.BaseBordism.mem_or_mem_of_ne
/-- info: 'TopComb.BaseBordism.mem_or_mem_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mem_or_mem_of_ne

#check TopComb.BaseBordism.exists_gysin_eq
/-- info: 'TopComb.BaseBordism.exists_gysin_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_gysin_eq

#check TopComb.BaseBordism.pairPull_chart_relCup
/-- info: 'TopComb.BaseBordism.pairPull_chart_relCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_chart_relCup

#check TopComb.BaseBordism.exists_gysin_ne_zero
/-- info: 'TopComb.BaseBordism.exists_gysin_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_gysin_ne_zero

#check TopComb.BaseBordism.exists_components
/-- info: 'TopComb.BaseBordism.exists_components' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_components

#check TopComb.BaseBordism.cohomologyCup_eq_zero_of_mem_radical
/-- info: 'TopComb.BaseBordism.cohomologyCup_eq_zero_of_mem_radical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cohomologyCup_eq_zero_of_mem_radical

#check TopComb.BaseBordism.isOpen_finiteSet
/-- info: 'TopComb.BaseBordism.isOpen_finiteSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isOpen_finiteSet

#check TopComb.BaseBordism.zeroSet_subset
/-- info: 'TopComb.BaseBordism.zeroSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.zeroSet_subset

#check TopComb.BaseBordism.isClosed_vec_le
/-- info: 'TopComb.BaseBordism.isClosed_vec_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isClosed_vec_le

#check TopComb.BaseBordism.isClosed_zeroSet
/-- info: 'TopComb.BaseBordism.isClosed_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isClosed_zeroSet

#check TopComb.BaseBordism.coe_finiteMap
/-- info: 'TopComb.BaseBordism.coe_finiteMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.coe_finiteMap

#check TopComb.BaseBordism.mapsTo_finiteMap
/-- info: 'TopComb.BaseBordism.mapsTo_finiteMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mapsTo_finiteMap

#check TopComb.BaseBordism.res_thomPull
/-- info: 'TopComb.BaseBordism.res_thomPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.res_thomPull

#check TopComb.BaseBordism.apply_baseMap
/-- info: 'TopComb.BaseBordism.apply_baseMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.apply_baseMap

#check TopComb.BaseBordism.IsTransverse.isTransverseSection
/-- info: 'TopComb.BaseBordism.IsTransverse.isTransverseSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.isTransverseSection

#check TopComb.BaseBordism.IsTransverse.mapsTo_toTot
/-- info: 'TopComb.BaseBordism.IsTransverse.mapsTo_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.mapsTo_toTot

#check TopComb.BaseBordism.IsTransverse.toTot_eq
/-- info: 'TopComb.BaseBordism.IsTransverse.toTot_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.toTot_eq

#check TopComb.BaseBordism.IsTransverse.res_thomPull_eq
/-- info: 'TopComb.BaseBordism.IsTransverse.res_thomPull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.res_thomPull_eq

#check TopComb.BaseBordism.cupIndex_zero
/-- info: 'TopComb.BaseBordism.cupIndex_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_zero

#check TopComb.BaseBordism.IsTransverse.exists_orientation
/-- info: 'TopComb.BaseBordism.IsTransverse.exists_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.exists_orientation

#check TopComb.BaseBordism.IsTransverse.exists_gysinEval_ne_zero
/-- info: 'TopComb.BaseBordism.IsTransverse.exists_gysinEval_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverse.exists_gysinEval_ne_zero

#check TopComb.BaseBordism.isClosed_zeros_of_le
/-- info: 'TopComb.BaseBordism.isClosed_zeros_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isClosed_zeros_of_le

#check TopComb.BaseBordism.exists_bordism_section
/-- info: 'TopComb.BaseBordism.exists_bordism_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_bordism_section

#check TopComb.BaseBordism.exists_bordism
/-- info: 'TopComb.BaseBordism.exists_bordism' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_bordism

#check TopComb.BaseBordism.cupIndex_eq_zero_of_homotopy
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_homotopy

#check TopComb.BaseBordism.mapsTo_zeroSet_comp
/-- info: 'TopComb.BaseBordism.mapsTo_zeroSet_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mapsTo_zeroSet_comp

#check TopComb.BaseBordism.pairPull_thomPull
/-- info: 'TopComb.BaseBordism.pairPull_thomPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_thomPull

#check TopComb.BaseBordism.pairPull_thomPull_of_eq
/-- info: 'TopComb.BaseBordism.pairPull_thomPull_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_thomPull_of_eq

#check TopComb.BaseBordism.pairPull_gysin
/-- info: 'TopComb.BaseBordism.pairPull_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_gysin

#check TopComb.BaseBordism.isTransverse_of_local
/-- info: 'TopComb.BaseBordism.isTransverse_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isTransverse_of_local

#check TopComb.BaseBordism.exists_openEmbedding_cube
/-- info: 'TopComb.BaseBordism.exists_openEmbedding_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_openEmbedding_cube

#check TopComb.BaseBordism.IsCopyMap.mem_openCube
/-- info: 'TopComb.BaseBordism.IsCopyMap.mem_openCube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.mem_openCube

#check TopComb.BaseBordism.IsCopyMap.apply_homeo
/-- info: 'TopComb.BaseBordism.IsCopyMap.apply_homeo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.apply_homeo

#check TopComb.BaseBordism.IsCopyMap.mem_zeroSet
/-- info: 'TopComb.BaseBordism.IsCopyMap.mem_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.mem_zeroSet

#check TopComb.BaseBordism.IsCopyMap.isOpenEmbedding_copyMap
/-- info: 'TopComb.BaseBordism.IsCopyMap.isOpenEmbedding_copyMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.isOpenEmbedding_copyMap

#check TopComb.BaseBordism.IsCopyMap.bijective_copyMap
/-- info: 'TopComb.BaseBordism.IsCopyMap.bijective_copyMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.bijective_copyMap

#check TopComb.BaseBordism.IsCopyMap.isTransverse
/-- info: 'TopComb.BaseBordism.IsCopyMap.isTransverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.isTransverse

#check TopComb.BaseBordism.IsCopyMap.mapsTo_homeo_symm
/-- info: 'TopComb.BaseBordism.IsCopyMap.mapsTo_homeo_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.mapsTo_homeo_symm

#check TopComb.BaseBordism.IsCopyMap.gysin_eq_sum
/-- info: 'TopComb.BaseBordism.IsCopyMap.gysin_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.gysin_eq_sum

#check TopComb.BaseBordism.IsCopyMap.zeroSet_subset_openCube
/-- info: 'TopComb.BaseBordism.IsCopyMap.zeroSet_subset_openCube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.zeroSet_subset_openCube

#check TopComb.BaseBordism.IsCopyMap.pairPull_homeo_symm
/-- info: 'TopComb.BaseBordism.IsCopyMap.pairPull_homeo_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.pairPull_homeo_symm

#check TopComb.BaseBordism.IsCopyMap.cupIndex_copies
/-- info: 'TopComb.BaseBordism.IsCopyMap.cupIndex_copies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsCopyMap.cupIndex_copies

#check TopComb.BaseBordism.cubeLoop_clamp
/-- info: 'TopComb.BaseBordism.cubeLoop_clamp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cubeLoop_clamp

#check TopComb.BaseBordism.isCopyMap_of_isCopies
/-- info: 'TopComb.BaseBordism.isCopyMap_of_isCopies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isCopyMap_of_isCopies

#check TopComb.BaseBordism.exists_eq_comp_pairPull
/-- info: 'TopComb.BaseBordism.exists_eq_comp_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_eq_comp_pairPull

#check TopComb.BaseBordism.exists_gysinEval_eq
/-- info: 'TopComb.BaseBordism.exists_gysinEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_gysinEval_eq

#check TopComb.BaseBordism.cupIndex_eq_zero_of_pow_eq_one
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_pow_eq_one

#check TopComb.BaseBordism.relativeDiagonal_eq_familyDiagonal
/-- info: 'TopComb.BaseBordism.relativeDiagonal_eq_familyDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relativeDiagonal_eq_familyDiagonal

#check TopComb.BaseBordism.singularRelativeCup_eq_excisiveCup
/-- info: 'TopComb.BaseBordism.singularRelativeCup_eq_excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.singularRelativeCup_eq_excisiveCup

#check TopComb.BaseBordism.isExcisiveFamily_union
/-- info: 'TopComb.BaseBordism.isExcisiveFamily_union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isExcisiveFamily_union

#check TopComb.BaseBordism.relCup_cupRel
/-- info: 'TopComb.BaseBordism.relCup_cupRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_cupRel

#check TopComb.BaseBordism.relCup_pairPull_left
/-- info: 'TopComb.BaseBordism.relCup_pairPull_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_pairPull_left

#check TopComb.BaseBordism.relCup_congr
/-- info: 'TopComb.BaseBordism.relCup_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_congr

#check TopComb.BaseBordism.relCup_cupRel_left
/-- info: 'TopComb.BaseBordism.relCup_cupRel_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_cupRel_left

#check TopComb.BaseBordism.forall_mem_compl_zero
/-- info: 'TopComb.BaseBordism.forall_mem_compl_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.forall_mem_compl_zero

#check TopComb.BaseBordism.relCup_fst_snd_ne_zero
/-- info: 'TopComb.BaseBordism.relCup_fst_snd_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.relCup_fst_snd_ne_zero

#check TopComb.BaseBordism.IsTransverseZeroSet.subset
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.subset

#check TopComb.BaseBordism.IsTransverseZeroSet.isClosed
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.isClosed

#check TopComb.BaseBordism.IsTransverseZeroSet.continuous_section
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.continuous_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.continuous_section

#check TopComb.BaseBordism.IsTransverseZeroSet.apply_section
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.apply_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.apply_section

#check TopComb.BaseBordism.IsTransverseZeroSet.mapsTo_toTot
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.mapsTo_toTot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.mapsTo_toTot

#check TopComb.BaseBordism.isOpen_vec_ne_zero
/-- info: 'TopComb.BaseBordism.isOpen_vec_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isOpen_vec_ne_zero

#check TopComb.BaseBordism.sumId_apply
/-- info: 'TopComb.BaseBordism.sumId_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.sumId_apply

#check TopComb.BaseBordism.contDiff_sumId
/-- info: 'TopComb.BaseBordism.contDiff_sumId' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.contDiff_sumId

#check TopComb.BaseBordism.stabProj_apply
/-- info: 'TopComb.BaseBordism.stabProj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.stabProj_apply

#check TopComb.BaseBordism.isIdempotentElem_stabProj
/-- info: 'TopComb.BaseBordism.isIdempotentElem_stabProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isIdempotentElem_stabProj

#check TopComb.BaseBordism.norm_stabProj_le
/-- info: 'TopComb.BaseBordism.norm_stabProj_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.norm_stabProj_le

#check TopComb.BaseBordism.finrank_range_stabProj
/-- info: 'TopComb.BaseBordism.finrank_range_stabProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.finrank_range_stabProj

#check TopComb.BaseBordism.totFst_or_totSnd
/-- info: 'TopComb.BaseBordism.totFst_or_totSnd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.totFst_or_totSnd

#check TopComb.BaseBordism.isFibrewiseNonzero_stabClass
/-- info: 'TopComb.BaseBordism.isFibrewiseNonzero_stabClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isFibrewiseNonzero_stabClass

#check TopComb.BaseBordism.IsTransverseZeroSet.stabilize
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.stabilize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.stabilize

#check TopComb.BaseBordism.mem_or_mem_of_notMem_prod
/-- info: 'TopComb.BaseBordism.mem_or_mem_of_notMem_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.mem_or_mem_of_notMem_prod

#check TopComb.BaseBordism.overFst_or
/-- info: 'TopComb.BaseBordism.overFst_or' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.overFst_or

#check TopComb.BaseBordism.isOpen_notMem
/-- info: 'TopComb.BaseBordism.isOpen_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isOpen_notMem

#check TopComb.BaseBordism.res_timesFibre
/-- info: 'TopComb.BaseBordism.res_timesFibre' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.res_timesFibre

#check TopComb.BaseBordism.isGysin_timesFibre
/-- info: 'TopComb.BaseBordism.isGysin_timesFibre' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.isGysin_timesFibre

#check TopComb.BaseBordism.res_timesFibre_eq
/-- info: 'TopComb.BaseBordism.res_timesFibre_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.res_timesFibre_eq

#check TopComb.BaseBordism.exists_functional_timesFibre
/-- info: 'TopComb.BaseBordism.exists_functional_timesFibre' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_functional_timesFibre

#check TopComb.BaseBordism.exists_cupIndex_stabilize
/-- info: 'TopComb.BaseBordism.exists_cupIndex_stabilize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_cupIndex_stabilize

#check TopComb.BaseBordism.pairPull_thomPull_of_smul
/-- info: 'TopComb.BaseBordism.pairPull_thomPull_of_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_thomPull_of_smul

#check TopComb.BaseBordism.pairPull_eq_thomPull_comp
/-- info: 'TopComb.BaseBordism.pairPull_eq_thomPull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_eq_thomPull_comp

#check TopComb.BaseBordism.IsTransverseZeroSet.exists_collapse
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.exists_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.exists_collapse

#check TopComb.BaseBordism.pairPull_symm_pairPull
/-- info: 'TopComb.BaseBordism.pairPull_symm_pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_symm_pairPull

#check TopComb.BaseBordism.gysinFunctional_comp_absPull
/-- info: 'TopComb.BaseBordism.gysinFunctional_comp_absPull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.gysinFunctional_comp_absPull

#check TopComb.BaseBordism.cupIndex_gysinFunctional_homeomorph
/-- info: 'TopComb.BaseBordism.cupIndex_gysinFunctional_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_gysinFunctional_homeomorph

#check TopComb.BaseBordism.exists_affine_cube
/-- info: 'TopComb.BaseBordism.exists_affine_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_affine_cube

#check TopComb.BaseBordism.IsTransverseZeroSet.exists_cube
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.exists_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.exists_cube

#check TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion

#check TopComb.BaseBordism.ThomSpace.exists_extension
/-- info: 'TopComb.BaseBordism.ThomSpace.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.ThomSpace.exists_extension

#check TopComb.BaseBordism.exists_nonvanishing_section
/-- info: 'TopComb.BaseBordism.exists_nonvanishing_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_nonvanishing_section

#check TopComb.BaseBordism.exists_nullHomotopy
/-- info: 'TopComb.BaseBordism.exists_nullHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_nullHomotopy

#check TopComb.BaseBordism.subsingleton_homotopyGroup_thomSpace
/-- info: 'TopComb.BaseBordism.subsingleton_homotopyGroup_thomSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_homotopyGroup_thomSpace

#check TopComb.BaseBordism.coe_mem_thomZero
/-- info: 'TopComb.BaseBordism.coe_mem_thomZero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.coe_mem_thomZero

#check TopComb.BaseBordism.infty_notMem_thomZero
/-- info: 'TopComb.BaseBordism.infty_notMem_thomZero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.infty_notMem_thomZero

#check TopComb.BaseBordism.subsingleton_homology_rat
/-- info: 'TopComb.BaseBordism.subsingleton_homology_rat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_homology_rat

#check TopComb.BaseBordism.subsingleton_absH_of_rat
/-- info: 'TopComb.BaseBordism.subsingleton_absH_of_rat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_absH_of_rat

#check TopComb.BaseBordism.contractibleSpace_zeroSection_compl
/-- info: 'TopComb.BaseBordism.contractibleSpace_zeroSection_compl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.contractibleSpace_zeroSection_compl

#check TopComb.BaseBordism.pairPull_symm_pairPull_self
/-- info: 'TopComb.BaseBordism.pairPull_symm_pairPull_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_symm_pairPull_self

#check TopComb.BaseBordism.pairPull_comp_three
/-- info: 'TopComb.BaseBordism.pairPull_comp_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.pairPull_comp_three

#check TopComb.BaseBordism.span_pairPull_eq_top
/-- info: 'TopComb.BaseBordism.span_pairPull_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.span_pairPull_eq_top

#check TopComb.BaseBordism.subsingleton_pairH_totalSpace
/-- info: 'TopComb.BaseBordism.subsingleton_pairH_totalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_pairH_totalSpace

#check TopComb.BaseBordism.subsingleton_pairH_of_homeomorph
/-- info: 'TopComb.BaseBordism.subsingleton_pairH_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_pairH_of_homeomorph

#check TopComb.BaseBordism.subsingleton_pairH_tot
/-- info: 'TopComb.BaseBordism.subsingleton_pairH_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_pairH_tot

#check TopComb.BaseBordism.subsingleton_absH_thomSpace
/-- info: 'TopComb.BaseBordism.subsingleton_absH_thomSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.subsingleton_absH_thomSpace

#check TopComb.BaseBordism.exists_pow_eq_one_thomSpace
/-- info: 'TopComb.BaseBordism.exists_pow_eq_one_thomSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_pow_eq_one_thomSpace

#check TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton

#check TopComb.BaseBordism.exists_gysinFunctional_eq
/-- info: 'TopComb.BaseBordism.exists_gysinFunctional_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_gysinFunctional_eq

#check TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion_stable
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion_stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion_stable

#check TopComb.BaseBordism.exists_pow_eq_one_stabProj
/-- info: 'TopComb.BaseBordism.exists_pow_eq_one_stabProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.exists_pow_eq_one_stabProj

#check TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton_cohomology
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton_cohomology

#check TopComb.BaseBordism.IsTransverseZeroSet.exists_class
/-- info: 'TopComb.BaseBordism.IsTransverseZeroSet.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.IsTransverseZeroSet.exists_class

#check TopComb.BaseBordism.cupIndex_eq_zero_of_isGysin
/-- info: 'TopComb.BaseBordism.cupIndex_eq_zero_of_isGysin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BaseBordism.cupIndex_eq_zero_of_isGysin
