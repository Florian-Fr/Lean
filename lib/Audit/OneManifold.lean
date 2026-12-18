module

import TopComb.Manifold.WithBoundary
import TopComb.Manifold.OneManifoldCharts
import TopComb.Manifold.OneManifold

/-!
# Axiom audit for manifolds with boundary and one-dimensional manifolds

`Manifold/WithBoundary.lean`: the chart-free predicate `IsManifoldWithBoundaryOfDim`, the boundary
`manifoldBoundary` and the bridge to `ChartedSpace`. `Manifold/OneManifoldCharts.lean`: arcs,
transitions between arcs and the two-chart lemma. `Manifold/OneManifold.lean`: connected
one-manifolds without boundary are lines or circles, and the classification of one-dimensional
manifolds with boundary. Every guarded axiom list is `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.isManifoldWithBoundaryOfDim_iff_forall_exists_chart

/--
info: 'TopComb.isManifoldWithBoundaryOfDim_iff_forall_exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_iff_forall_exists_chart

#check @TopComb.mem_manifoldBoundary_iff_exists_chart

/--
info: 'TopComb.mem_manifoldBoundary_iff_exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_manifoldBoundary_iff_exists_chart

#check @TopComb.isManifoldWithBoundaryOfDim_of_chartedSpace

/--
info: 'TopComb.isManifoldWithBoundaryOfDim_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_of_chartedSpace

#check @TopComb.isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace

/--
info: 'TopComb.isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace

#check @TopComb.isBoundaryPoint_iff_of_chart

/--
info: 'TopComb.isBoundaryPoint_iff_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBoundaryPoint_iff_of_chart

#check @TopComb.manifoldBoundary_eq_boundary

/--
info: 'TopComb.manifoldBoundary_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.manifoldBoundary_eq_boundary

#check @TopComb.mem_manifoldBoundary_iff_of_chart

/--
info: 'TopComb.mem_manifoldBoundary_iff_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_manifoldBoundary_iff_of_chart

#check @TopComb.mem_manifoldBoundary_iff_of_homeomorph

/--
info: 'TopComb.mem_manifoldBoundary_iff_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_manifoldBoundary_iff_of_homeomorph

#check @TopComb.isClosed_manifoldBoundary

/--
info: 'TopComb.isClosed_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_manifoldBoundary

#check @TopComb.IsManifoldWithBoundaryOfDim.of_isOpenEmbedding

/--
info: 'TopComb.IsManifoldWithBoundaryOfDim.of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.of_isOpenEmbedding

#check @TopComb.mem_manifoldBoundary_iff_of_isOpenEmbedding

/--
info: 'TopComb.mem_manifoldBoundary_iff_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_manifoldBoundary_iff_of_isOpenEmbedding

#check @TopComb.IsManifoldWithBoundaryOfDim.subtype

/--
info: 'TopComb.IsManifoldWithBoundaryOfDim.subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.subtype

#check @TopComb.manifoldBoundary_subtype

/--
info: 'TopComb.manifoldBoundary_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.manifoldBoundary_subtype

#check @TopComb.isManifoldWithBoundaryOfDim_congr

/--
info: 'TopComb.isManifoldWithBoundaryOfDim_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_congr

#check @TopComb.preimage_manifoldBoundary_of_homeomorph

/--
info: 'TopComb.preimage_manifoldBoundary_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_manifoldBoundary_of_homeomorph

#check @TopComb.OneManifold.isOpen_image_of_continuousOn_of_injOn

/--
info: 'TopComb.OneManifold.isOpen_image_of_continuousOn_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isOpen_image_of_continuousOn_of_injOn

#check @TopComb.OneManifold.eq_Ioo_of_isOpen_of_isPreconnected

/--
info: 'TopComb.OneManifold.eq_Ioo_of_isOpen_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.eq_Ioo_of_isOpen_of_isPreconnected

#check @TopComb.OneManifold.image_Ioo_eq_Ioo

/--
info: 'TopComb.OneManifold.image_Ioo_eq_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_Ioo_eq_Ioo

#check @TopComb.OneManifold.not_strictMonoOn_and_strictAntiOn

/--
info: 'TopComb.OneManifold.not_strictMonoOn_and_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.not_strictMonoOn_and_strictAntiOn

#check @TopComb.OneManifold.coe_mkArc

/--
info: 'TopComb.OneManifold.coe_mkArc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.coe_mkArc

#check @TopComb.OneManifold.mkArc_source

/--
info: 'TopComb.OneManifold.mkArc_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.mkArc_source

#check @TopComb.OneManifold.mkArc_target

/--
info: 'TopComb.OneManifold.mkArc_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.mkArc_target

#check @TopComb.OneManifold.reflect_apply

/--
info: 'TopComb.OneManifold.reflect_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_apply

#check @TopComb.OneManifold.reflect_symm_apply

/--
info: 'TopComb.OneManifold.reflect_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_symm_apply

#check @TopComb.OneManifold.reflect_source

/--
info: 'TopComb.OneManifold.reflect_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_source

#check @TopComb.OneManifold.reflect_target

/--
info: 'TopComb.OneManifold.reflect_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_target

#check @TopComb.OneManifold.reflect_reflect_apply

/--
info: 'TopComb.OneManifold.reflect_reflect_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_reflect_apply

#check @TopComb.OneManifold.isOpen_overlap

/--
info: 'TopComb.OneManifold.isOpen_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isOpen_overlap

#check @TopComb.OneManifold.continuousOn_trans'

/--
info: 'TopComb.OneManifold.continuousOn_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.continuousOn_trans'

#check @TopComb.OneManifold.trans'_mem_source

/--
info: 'TopComb.OneManifold.trans'_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.trans'_mem_source

#check @TopComb.OneManifold.apply_trans'

/--
info: 'TopComb.OneManifold.apply_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.apply_trans'

#check @TopComb.OneManifold.injOn_trans'

/--
info: 'TopComb.OneManifold.injOn_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.injOn_trans'

#check @TopComb.OneManifold.mem_target_iff

/--
info: 'TopComb.OneManifold.mem_target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.mem_target_iff

#check @TopComb.OneManifold.reflect_overlap

/--
info: 'TopComb.OneManifold.reflect_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.reflect_overlap

#check @TopComb.OneManifold.trans'_reflect_left

/--
info: 'TopComb.OneManifold.trans'_reflect_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.trans'_reflect_left

#check @TopComb.OneManifold.trans'_reflect_right

/--
info: 'TopComb.OneManifold.trans'_reflect_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.trans'_reflect_right

#check @TopComb.OneManifold.overlap_reflect_right

/--
info: 'TopComb.OneManifold.overlap_reflect_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.overlap_reflect_right

#check @TopComb.OneManifold.overlap_reflect_reflect

/--
info: 'TopComb.OneManifold.overlap_reflect_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.overlap_reflect_reflect

#check @TopComb.OneManifold.trans'_reflect_reflect

/--
info: 'TopComb.OneManifold.trans'_reflect_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.trans'_reflect_reflect

#check @TopComb.OneManifold.image_trans'_reflect_right

/--
info: 'TopComb.OneManifold.image_trans'_reflect_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_trans'_reflect_right

#check @TopComb.OneManifold.strictMonoOn_trans'_reflect_right

/--
info: 'TopComb.OneManifold.strictMonoOn_trans'_reflect_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.strictMonoOn_trans'_reflect_right

#check @TopComb.OneManifold.disjoint_image_trans'

/--
info: 'TopComb.OneManifold.disjoint_image_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.disjoint_image_trans'

#check @TopComb.OneManifold.image_subset_target

/--
info: 'TopComb.OneManifold.image_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_subset_target

#check @TopComb.OneManifold.image_overlap_subset_target

/--
info: 'TopComb.OneManifold.image_overlap_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_overlap_subset_target

#check @TopComb.OneManifold.trans'_mem_Ioo

/--
info: 'TopComb.OneManifold.trans'_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.trans'_mem_Ioo

#check @TopComb.OneManifold.bddBelow_image_trans'

/--
info: 'TopComb.OneManifold.bddBelow_image_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.bddBelow_image_trans'

#check @TopComb.OneManifold.bddAbove_image_trans'

/--
info: 'TopComb.OneManifold.bddAbove_image_trans'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.bddAbove_image_trans'

#check @TopComb.OneManifold.image_trans'_Ioo

/--
info: 'TopComb.OneManifold.image_trans'_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_trans'_Ioo

#check @TopComb.OneManifold.strictMonoOn_or_strictAntiOn

/--
info: 'TopComb.OneManifold.strictMonoOn_or_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.strictMonoOn_or_strictAntiOn

#check @TopComb.OneManifold.mem_target_of_tendsto

/--
info: 'TopComb.OneManifold.mem_target_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.mem_target_of_tendsto

#check @TopComb.OneManifold.endpoint_left

/--
info: 'TopComb.OneManifold.endpoint_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.endpoint_left

#check @TopComb.OneManifold.endpoint_right

/--
info: 'TopComb.OneManifold.endpoint_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.endpoint_right

#check @TopComb.OneManifold.exists_outside_overlap_left

/--
info: 'TopComb.OneManifold.exists_outside_overlap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_outside_overlap_left

#check @TopComb.OneManifold.exists_outside_overlap_right

/--
info: 'TopComb.OneManifold.exists_outside_overlap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_outside_overlap_right

#check @TopComb.OneManifold.target_subset_of_between

/--
info: 'TopComb.OneManifold.target_subset_of_between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.target_subset_of_between

#check @TopComb.OneManifold.exists_extendTop

/--
info: 'TopComb.OneManifold.exists_extendTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_extendTop

#check @TopComb.OneManifold.exists_extendBot

/--
info: 'TopComb.OneManifold.exists_extendBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_extendBot

#check @TopComb.OneManifold.exists_glue_top

/--
info: 'TopComb.OneManifold.exists_glue_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_glue_top

#check @TopComb.OneManifold.exists_glue_bot

/--
info: 'TopComb.OneManifold.exists_glue_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_glue_bot

#check @TopComb.OneManifold.exists_glue_inside

/--
info: 'TopComb.OneManifold.exists_glue_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_glue_inside

#check @TopComb.OneManifold.nonempty_homeomorph_circle_of_two_ends

/--
info: 'TopComb.OneManifold.nonempty_homeomorph_circle_of_two_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.nonempty_homeomorph_circle_of_two_ends

#check @TopComb.OneManifold.exists_glue

/--
info: 'TopComb.OneManifold.exists_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_glue

#check @TopComb.OneManifold.Arc.Extends.refl

/--
info: 'TopComb.OneManifold.Arc.Extends.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.Arc.Extends.refl

#check @TopComb.OneManifold.Arc.Extends.trans

/--
info: 'TopComb.OneManifold.Arc.Extends.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.Arc.Extends.trans

#check @TopComb.OneManifold.Arc.Extends.target_subset

/--
info: 'TopComb.OneManifold.Arc.Extends.target_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.Arc.Extends.target_subset

#check @TopComb.OneManifold.exists_step

/--
info: 'TopComb.OneManifold.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_step

#check @TopComb.OneManifold.nonempty_homeomorph_real_or_circle

/--
info: 'TopComb.OneManifold.nonempty_homeomorph_real_or_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.nonempty_homeomorph_real_or_circle

#check @TopComb.OneManifold.halfLine_coord

/--
info: 'TopComb.OneManifold.halfLine_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.halfLine_coord

#check @TopComb.OneManifold.continuous_halfLine

/--
info: 'TopComb.OneManifold.continuous_halfLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.continuous_halfLine

#check @TopComb.OneManifold.continuous_coord

/--
info: 'TopComb.OneManifold.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.continuous_coord

#check @TopComb.OneManifold.halfLine_coord_self

/--
info: 'TopComb.OneManifold.halfLine_coord_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.halfLine_coord_self

#check @TopComb.OneManifold.halfLine_of_nonpos

/--
info: 'TopComb.OneManifold.halfLine_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.halfLine_of_nonpos

#check @TopComb.OneManifold.image_halfLine

/--
info: 'TopComb.OneManifold.image_halfLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.image_halfLine

#check @TopComb.OneManifold.isOpen_preimage_target

/--
info: 'TopComb.OneManifold.isOpen_preimage_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isOpen_preimage_target

#check @TopComb.OneManifold.continuousOn_chartLine

/--
info: 'TopComb.OneManifold.continuousOn_chartLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.continuousOn_chartLine

#check @TopComb.OneManifold.chartLine_mem_source

/--
info: 'TopComb.OneManifold.chartLine_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.chartLine_mem_source

#check @TopComb.OneManifold.apply_chartLine

/--
info: 'TopComb.OneManifold.apply_chartLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.apply_chartLine

#check @TopComb.OneManifold.injOn_chartLine

/--
info: 'TopComb.OneManifold.injOn_chartLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.injOn_chartLine

#check @TopComb.OneManifold.isOpen_image_chartLine

/--
info: 'TopComb.OneManifold.isOpen_image_chartLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isOpen_image_chartLine

#check @TopComb.OneManifold.chartLine_coord

/--
info: 'TopComb.OneManifold.chartLine_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.chartLine_coord

#check @TopComb.OneManifold.exists_arc_of_not_mem_manifoldBoundary

/--
info: 'TopComb.OneManifold.exists_arc_of_not_mem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_arc_of_not_mem_manifoldBoundary

#check @TopComb.OneManifold.exists_halfArc_of_mem_manifoldBoundary

/--
info: 'TopComb.OneManifold.exists_halfArc_of_mem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_halfArc_of_mem_manifoldBoundary

#check @TopComb.OneManifold.exists_arc_subtype

/--
info: 'TopComb.OneManifold.exists_arc_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_arc_subtype

#check @TopComb.OneManifold.isEndAtBot_of_strictMonoOn

/--
info: 'TopComb.OneManifold.isEndAtBot_of_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isEndAtBot_of_strictMonoOn

#check @TopComb.OneManifold.isPreconnected_compl_manifoldBoundary

/--
info: 'TopComb.OneManifold.isPreconnected_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isPreconnected_compl_manifoldBoundary

#check @TopComb.OneManifold.nonempty_compl_manifoldBoundary

/--
info: 'TopComb.OneManifold.nonempty_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.nonempty_compl_manifoldBoundary

#check @TopComb.OneManifold.nonempty_homeomorph_compl_manifoldBoundary

/--
info: 'TopComb.OneManifold.nonempty_homeomorph_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.nonempty_homeomorph_compl_manifoldBoundary

#check @TopComb.OneManifold.manifoldBoundary_eq_empty_of_homeomorph_circle

/--
info: 'TopComb.OneManifold.manifoldBoundary_eq_empty_of_homeomorph_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.manifoldBoundary_eq_empty_of_homeomorph_circle

#check @TopComb.OneManifold.isEndAtBot_or_of_mem_manifoldBoundary

/--
info: 'TopComb.OneManifold.isEndAtBot_or_of_mem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.isEndAtBot_or_of_mem_manifoldBoundary

#check @TopComb.OneManifold.exists_homeomorph_Ici

/--
info: 'TopComb.OneManifold.exists_homeomorph_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_homeomorph_Ici

#check @TopComb.OneManifold.exists_homeomorph_Icc

/--
info: 'TopComb.OneManifold.exists_homeomorph_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_homeomorph_Icc

#check @TopComb.classification_oneManifold

/--
info: 'TopComb.classification_oneManifold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classification_oneManifold

#check @TopComb.classification_oneManifold_of_compactSpace

/--
info: 'TopComb.classification_oneManifold_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classification_oneManifold_of_compactSpace

#check @TopComb.classification_oneManifold_of_noncompactSpace

/--
info: 'TopComb.classification_oneManifold_of_noncompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classification_oneManifold_of_noncompactSpace
