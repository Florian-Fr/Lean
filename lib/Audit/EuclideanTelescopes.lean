module

import TopComb.EuclideanTelescopes.Engulfing
import TopComb.EuclideanTelescopes.Radial
import TopComb.EuclideanTelescopes.OpenCells
import TopComb.EuclideanTelescopes.Telescope
import TopComb.EuclideanTelescopes.GraphTubes
import TopComb.EuclideanTelescopes.Shear
import TopComb.EuclideanTelescopes.OpenModel
import TopComb.EuclideanTelescopes.Gauge
import TopComb.EuclideanTelescopes.LinkGauge

/-! # Axiom audit of the library: euclidean telescopes

Prints the statements of the modules `TopComb.EuclideanTelescopes.*` and checks that none depends
on axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/EuclideanTelescopes.lean`.

Brown's theorem on increasing unions of open cells, telescopes of open embeddings, products with
contractible open sets, and disks from gauges. Used for Section I.8 of Bredon's *Introduction to
Compact Transformation Groups*. -/

#check TopComb.nonempty_homeomorph_of_engulfing
/-- info: 'TopComb.nonempty_homeomorph_of_engulfing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_of_engulfing

#check TopComb.norm_radial
/-- info: 'TopComb.norm_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radial

#check TopComb.radial_bijective
/-- info: 'TopComb.radial_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radial_bijective

#check TopComb.exists_homeomorph_of_tendsto_norm
/-- info: 'TopComb.exists_homeomorph_of_tendsto_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_tendsto_norm

#check TopComb.exists_radial_homeomorph
/-- info: 'TopComb.exists_radial_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radial_homeomorph

#check TopComb.exists_radial_squeeze
/-- info: 'TopComb.exists_radial_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radial_squeeze

#check TopComb.exists_radial_squeeze_rel
/-- info: 'TopComb.exists_radial_squeeze_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radial_squeeze_rel

#check TopComb.exists_homeomorph_extend
/-- info: 'TopComb.exists_homeomorph_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_extend

#check TopComb.exists_isOpenEmbedding_eqOn_closedBall
/-- info: 'TopComb.exists_isOpenEmbedding_eqOn_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_eqOn_closedBall

#check TopComb.nonempty_homeomorph_of_forall_compact_subset_cell
/-- info: 'TopComb.nonempty_homeomorph_of_forall_compact_subset_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_of_forall_compact_subset_cell

#check TopComb.nonempty_homeomorph_of_monotone_union
/-- info: 'TopComb.nonempty_homeomorph_of_monotone_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_of_monotone_union

#check TopComb.nonempty_homeomorph_compl_singleton_of_two_cells
/-- info: 'TopComb.nonempty_homeomorph_compl_singleton_of_two_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_compl_singleton_of_two_cells

#check TopComb.nonempty_onePoint_homeomorph_of_two_cells
/-- info: 'TopComb.nonempty_onePoint_homeomorph_of_two_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_onePoint_homeomorph_of_two_cells

#check TopComb.nonempty_homeomorph_sphere_of_two_cells
/-- info: 'TopComb.nonempty_homeomorph_sphere_of_two_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphere_of_two_cells

#check TopComb.telescopeSetoid
/-- info: 'TopComb.telescopeSetoid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.telescopeSetoid

#check TopComb.Telescope
/-- info: 'TopComb.Telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope

#check TopComb.Telescope.stage
/-- info: 'TopComb.Telescope.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage

#check TopComb.Telescope.stage_eq_stage_iff
/-- info: 'TopComb.Telescope.stage_eq_stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage_eq_stage_iff

#check TopComb.Telescope.stage_add
/-- info: 'TopComb.Telescope.stage_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage_add

#check TopComb.Telescope.stage_succ
/-- info: 'TopComb.Telescope.stage_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage_succ

#check TopComb.Telescope.exists_stage
/-- info: 'TopComb.Telescope.exists_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.exists_stage

#check TopComb.Telescope.stage_injective
/-- info: 'TopComb.Telescope.stage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage_injective

#check TopComb.Telescope.continuous_stage
/-- info: 'TopComb.Telescope.continuous_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.continuous_stage

#check TopComb.Telescope.isOpen_iff
/-- info: 'TopComb.Telescope.isOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.isOpen_iff

#check TopComb.Telescope.isOpenEmbedding_iterate
/-- info: 'TopComb.Telescope.isOpenEmbedding_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.isOpenEmbedding_iterate

#check TopComb.Telescope.isOpenEmbedding_stage
/-- info: 'TopComb.Telescope.isOpenEmbedding_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.isOpenEmbedding_stage

#check TopComb.Telescope.monotone_range_stage
/-- info: 'TopComb.Telescope.monotone_range_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.monotone_range_stage

#check TopComb.Telescope.iUnion_range_stage
/-- info: 'TopComb.Telescope.iUnion_range_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.iUnion_range_stage

#check TopComb.Telescope.exists_subset_range_stage
/-- info: 'TopComb.Telescope.exists_subset_range_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.exists_subset_range_stage

#check TopComb.Telescope.mulAction
/-- info: 'TopComb.Telescope.mulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.mulAction

#check TopComb.Telescope.smul_stage
/-- info: 'TopComb.Telescope.smul_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.smul_stage

#check TopComb.Telescope.continuousSMul
/-- info: 'TopComb.Telescope.continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.continuousSMul

#check TopComb.Telescope.stage_mem_fixedPoints
/-- info: 'TopComb.Telescope.stage_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Telescope.stage_mem_fixedPoints

#check TopComb.ballSquash
/-- info: 'TopComb.ballSquash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballSquash

#check TopComb.isOpenEmbedding_ballSquash
/-- info: 'TopComb.isOpenEmbedding_ballSquash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_ballSquash

#check TopComb.norm_ballSquash_lt
/-- info: 'TopComb.norm_ballSquash_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_ballSquash_lt

#check TopComb.continuous_ballSquash
/-- info: 'TopComb.continuous_ballSquash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballSquash

#check TopComb.exists_extend_of_nullhomotopic
/-- info: 'TopComb.exists_extend_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend_of_nullhomotopic

#check TopComb.isOpenEmbedding_tube
/-- info: 'TopComb.isOpenEmbedding_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_tube

#check TopComb.graphTube_mem
/-- info: 'TopComb.graphTube_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphTube_mem

#check TopComb.graphTube
/-- info: 'TopComb.graphTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphTube

#check TopComb.isOpenEmbedding_graphTube
/-- info: 'TopComb.isOpenEmbedding_graphTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_graphTube

#check TopComb.exists_cell_graphTube
/-- info: 'TopComb.exists_cell_graphTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cell_graphTube

#check TopComb.nonempty_homeomorph_telescope_graphTube
/-- info: 'TopComb.nonempty_homeomorph_telescope_graphTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_telescope_graphTube

#check TopComb.bijective_add_of_lipschitz
/-- info: 'TopComb.bijective_add_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_add_of_lipschitz

#check TopComb.exists_homeomorph_eqOn_ballSquash
/-- info: 'TopComb.exists_homeomorph_eqOn_ballSquash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_eqOn_ballSquash

#check TopComb.exists_homeomorph_restrict
/-- info: 'TopComb.exists_homeomorph_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_restrict

#check TopComb.exists_homeomorph_translate
/-- info: 'TopComb.exists_homeomorph_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_translate

#check TopComb.exists_homeomorph_eqOn_graphTube
/-- info: 'TopComb.exists_homeomorph_eqOn_graphTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_eqOn_graphTube

#check TopComb.nonempty_homeomorph_of_stages
/-- info: 'TopComb.nonempty_homeomorph_of_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_of_stages

#check TopComb.exists_continuous_radius
/-- info: 'TopComb.exists_continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_radius

#check TopComb.nonempty_homeomorph_prod_of_contractible
/-- info: 'TopComb.nonempty_homeomorph_prod_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_prod_of_contractible

#check TopComb.argmaxSet
/-- info: 'TopComb.argmaxSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet

#check TopComb.mem_argmaxSet
/-- info: 'TopComb.mem_argmaxSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_argmaxSet

#check TopComb.argmaxSet_nonempty
/-- info: 'TopComb.argmaxSet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet_nonempty

#check TopComb.argmaxSet_comp
/-- info: 'TopComb.argmaxSet_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet_comp

#check TopComb.superlevel
/-- info: 'TopComb.superlevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.superlevel

#check TopComb.mem_superlevel
/-- info: 'TopComb.mem_superlevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_superlevel

#check TopComb.openModelRel
/-- info: 'TopComb.openModelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openModelRel

#check TopComb.polyhedronRel
/-- info: 'TopComb.polyhedronRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polyhedronRel

#check TopComb.openModel
/-- info: 'TopComb.openModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openModel

#check TopComb.isOpen_openModel
/-- info: 'TopComb.isOpen_openModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_openModel

#check TopComb.thresholdTerm
/-- info: 'TopComb.thresholdTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thresholdTerm

#check TopComb.threshold
/-- info: 'TopComb.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold

#check TopComb.continuous_threshold
/-- info: 'TopComb.continuous_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_threshold

#check TopComb.threshold_lt
/-- info: 'TopComb.threshold_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_lt

#check TopComb.superlevel_threshold_mem
/-- info: 'TopComb.superlevel_threshold_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.superlevel_threshold_mem

#check TopComb.excess
/-- info: 'TopComb.excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excess

#check TopComb.excess_pos
/-- info: 'TopComb.excess_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excess_pos

#check TopComb.retractCoord
/-- info: 'TopComb.retractCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractCoord

#check TopComb.retractCoord_nonneg
/-- info: 'TopComb.retractCoord_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractCoord_nonneg

#check TopComb.retractCoord_pos_iff
/-- info: 'TopComb.retractCoord_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractCoord_pos_iff

#check TopComb.sum_retractCoord
/-- info: 'TopComb.sum_retractCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_retractCoord

#check TopComb.retractCoord_lt
/-- info: 'TopComb.retractCoord_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractCoord_lt

#check TopComb.continuousOn_retractCoord
/-- info: 'TopComb.continuousOn_retractCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_retractCoord

#check TopComb.polyhedronRel_subset
/-- info: 'TopComb.polyhedronRel_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polyhedronRel_subset

#check TopComb.retract_mem
/-- info: 'TopComb.retract_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retract_mem

#check TopComb.line_mem_openModelRel
/-- info: 'TopComb.line_mem_openModelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.line_mem_openModelRel

#check TopComb.line_mem_polyhedronRel
/-- info: 'TopComb.line_mem_polyhedronRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.line_mem_polyhedronRel

#check TopComb.openModelRelEquiv
/-- info: 'TopComb.openModelRelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openModelRelEquiv

#check TopComb.nonempty_openModelRel_homotopyEquiv
/-- info: 'TopComb.nonempty_openModelRel_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_openModelRel_homotopyEquiv

#check TopComb.realizationHomeomorphPolyhedron
/-- info: 'TopComb.realizationHomeomorphPolyhedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationHomeomorphPolyhedron

#check TopComb.nonempty_homotopyEquiv_openModel
/-- info: 'TopComb.nonempty_homotopyEquiv_openModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_openModel

#check TopComb.Gauge
/-- info: 'TopComb.Gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge

#check TopComb.Gauge.norm
/-- info: 'TopComb.Gauge.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.norm

#check TopComb.Gauge.prod
/-- info: 'TopComb.Gauge.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.prod

#check TopComb.Gauge.flow_neg_flow
/-- info: 'TopComb.Gauge.flow_neg_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.flow_neg_flow

#check TopComb.Gauge.flow_flow_neg
/-- info: 'TopComb.Gauge.flow_flow_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.flow_flow_neg

#check TopComb.Gauge.apply_flow_log
/-- info: 'TopComb.Gauge.apply_flow_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.apply_flow_log

#check TopComb.Gauge.apply_flow_neg_log
/-- info: 'TopComb.Gauge.apply_flow_neg_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.apply_flow_neg_log

#check TopComb.Gauge.continuous_flow_comp
/-- info: 'TopComb.Gauge.continuous_flow_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.continuous_flow_comp

#check TopComb.Gauge.sublevelHomeomorph
/-- info: 'TopComb.Gauge.sublevelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.sublevelHomeomorph

#check TopComb.Gauge.double
/-- info: 'TopComb.Gauge.double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.double

#check TopComb.Gauge.abs_param
/-- info: 'TopComb.Gauge.abs_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.abs_param

#check TopComb.Gauge.param_pos
/-- info: 'TopComb.Gauge.param_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.param_pos

#check TopComb.Gauge.upperCell
/-- info: 'TopComb.Gauge.upperCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.upperCell

#check TopComb.Gauge.isOpenEmbedding_upperCell
/-- info: 'TopComb.Gauge.isOpenEmbedding_upperCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.isOpenEmbedding_upperCell

#check TopComb.Gauge.range_upperCell
/-- info: 'TopComb.Gauge.range_upperCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.range_upperCell

#check TopComb.Gauge.reflect
/-- info: 'TopComb.Gauge.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.reflect

#check TopComb.Gauge.compactSpace_double
/-- info: 'TopComb.Gauge.compactSpace_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.compactSpace_double

#check TopComb.Gauge.nonempty_homeomorph_sphere
/-- info: 'TopComb.Gauge.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.nonempty_homeomorph_sphere

#check TopComb.Gauge.collar
/-- info: 'TopComb.Gauge.collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.collar

#check TopComb.Gauge.apply_collar
/-- info: 'TopComb.Gauge.apply_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.apply_collar

#check TopComb.Gauge.collarHomeomorph
/-- info: 'TopComb.Gauge.collarHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.collarHomeomorph

#check TopComb.Gauge.isOpenEmbedding_collar
/-- info: 'TopComb.Gauge.isOpenEmbedding_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.isOpenEmbedding_collar

#check TopComb.Gauge.range_collar
/-- info: 'TopComb.Gauge.range_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.range_collar

#check TopComb.Gauge.exists_cell
/-- info: 'TopComb.Gauge.exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.exists_cell

#check TopComb.Gauge.exists_homeomorph_avoiding
/-- info: 'TopComb.Gauge.exists_homeomorph_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.exists_homeomorph_avoiding

#check TopComb.Gauge.nonempty_homeomorph_closedBall_of_sphere
/-- info: 'TopComb.Gauge.nonempty_homeomorph_closedBall_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.nonempty_homeomorph_closedBall_of_sphere

#check TopComb.Gauge.nonempty_homeomorph_closedBall
/-- info: 'TopComb.Gauge.nonempty_homeomorph_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.nonempty_homeomorph_closedBall

#check TopComb.threshold_le_iff
/-- info: 'TopComb.threshold_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_le_iff

#check TopComb.threshold_nonneg
/-- info: 'TopComb.threshold_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_nonneg

#check TopComb.threshold_comp_perm
/-- info: 'TopComb.threshold_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_comp_perm

#check TopComb.threshold_rpow
/-- info: 'TopComb.threshold_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_rpow

#check TopComb.boundaryModel
/-- info: 'TopComb.boundaryModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryModel

#check TopComb.threshold_lt_one_iff
/-- info: 'TopComb.threshold_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threshold_lt_one_iff

#check TopComb.invLog
/-- info: 'TopComb.invLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invLog

#check TopComb.continuousAt_invLog
/-- info: 'TopComb.continuousAt_invLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_invLog

#check TopComb.invLog_nonneg
/-- info: 'TopComb.invLog_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invLog_nonneg

#check TopComb.invLog_rpow
/-- info: 'TopComb.invLog_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invLog_rpow

#check TopComb.le_exp_of_invLog_le
/-- info: 'TopComb.le_exp_of_invLog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_exp_of_invLog_le

#check TopComb.argmaxSet_rpow
/-- info: 'TopComb.argmaxSet_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet_rpow

#check TopComb.linkGauge
/-- info: 'TopComb.linkGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkGauge

#check TopComb.linkGauge_comp_perm
/-- info: 'TopComb.linkGauge_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkGauge_comp_perm

#check TopComb.exists_linkGauge_eq_zero
/-- info: 'TopComb.exists_linkGauge_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linkGauge_eq_zero

#check TopComb.argmaxSet_affine
/-- info: 'TopComb.argmaxSet_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet_affine

#check TopComb.lowestCoord
/-- info: 'TopComb.lowestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowestCoord

#check TopComb.highestCoord
/-- info: 'TopComb.highestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.highestCoord

#check TopComb.lowestCoord_le
/-- info: 'TopComb.lowestCoord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowestCoord_le

#check TopComb.le_highestCoord
/-- info: 'TopComb.le_highestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_highestCoord

#check TopComb.exists_eq_lowestCoord
/-- info: 'TopComb.exists_eq_lowestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_lowestCoord

#check TopComb.exists_eq_highestCoord
/-- info: 'TopComb.exists_eq_highestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_highestCoord

#check TopComb.lowestCoord_lt_highestCoord
/-- info: 'TopComb.lowestCoord_lt_highestCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowestCoord_lt_highestCoord

#check TopComb.lowestCoord_affine
/-- info: 'TopComb.lowestCoord_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowestCoord_affine

#check TopComb.highestCoord_affine
/-- info: 'TopComb.highestCoord_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.highestCoord_affine

#check TopComb.boundaryModelHomeomorph
/-- info: 'TopComb.boundaryModelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryModelHomeomorph

#check TopComb.coe_boundaryModelHomeomorph
/-- info: 'TopComb.coe_boundaryModelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_boundaryModelHomeomorph
