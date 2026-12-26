module

import TopComb.GenusIntegrality.InvolutionOrder

/-! # Axiom audit of the library: the index of almost framed manifolds

Prints the results of `TopComb.GenusIntegrality` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/GenusIntegrality.lean`.

The main results are the divisibility of the index of a closed manifold with a stably framed open
subset, `TopComb.exists_cupIndex_eq`, the integrality of the last power sum of its tangent bundle,
`TopComb.exists_powerSum_eq_two_mul`, the value of classes that are carried by a normal bundle,
`TopComb.TubeValue.exists_topEval_eq`, and the value of the Chern character of the class of a
Clifford bundle on the fibres, `TopComb.TubeValue.isUnitOnFibres_chernPart`. The order of the
involutions on the Brieskorn spheres is `TopComb.FixedSetClosing.dvd_addOrderOf_signsInvolution`. -/

#check TopComb.ProjectionBundle.Cap.len_pos
/-- info: 'TopComb.ProjectionBundle.Cap.len_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.len_pos

#check TopComb.ProjectionBundle.Cap.lift_congr
/-- info: 'TopComb.ProjectionBundle.Cap.lift_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.lift_congr

#check TopComb.ProjectionBundle.Cap.southSet_subset
/-- info: 'TopComb.ProjectionBundle.Cap.southSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.southSet_subset

#check TopComb.ProjectionBundle.Cap.mapsTo_id_southSet
/-- info: 'TopComb.ProjectionBundle.Cap.mapsTo_id_southSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.mapsTo_id_southSet

#check TopComb.ProjectionBundle.Cap.fst_eq_zero
/-- info: 'TopComb.ProjectionBundle.Cap.fst_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.fst_eq_zero

#check TopComb.ProjectionBundle.Cap.south_mem
/-- info: 'TopComb.ProjectionBundle.Cap.south_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.south_mem

#check TopComb.ProjectionBundle.Cap.south_pt
/-- info: 'TopComb.ProjectionBundle.Cap.south_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.south_pt

#check TopComb.ProjectionBundle.Cap.ht_eq_neg_one
/-- info: 'TopComb.ProjectionBundle.Cap.ht_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.ht_eq_neg_one

#check TopComb.ProjectionBundle.Cap.injective_toAbs_southSet
/-- info: 'TopComb.ProjectionBundle.Cap.injective_toAbs_southSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.injective_toAbs_southSet

#check TopComb.ProjectionBundle.Cap.northHomotopy_mem
/-- info: 'TopComb.ProjectionBundle.Cap.northHomotopy_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.northHomotopy_mem

#check TopComb.ProjectionBundle.Cap.injective_toAbs_northCompl
/-- info: 'TopComb.ProjectionBundle.Cap.injective_toAbs_northCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.injective_toAbs_northCompl

#check TopComb.ProjectionBundle.Cap.exists_toAbs_eq
/-- info: 'TopComb.ProjectionBundle.Cap.exists_toAbs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.exists_toAbs_eq

#check TopComb.ProjectionBundle.Cap.chart_pos
/-- info: 'TopComb.ProjectionBundle.Cap.chart_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.chart_pos

#check TopComb.ProjectionBundle.Cap.collapse_pos
/-- info: 'TopComb.ProjectionBundle.Cap.collapse_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.collapse_pos

#check TopComb.ProjectionBundle.Cap.collapse_eq_south
/-- info: 'TopComb.ProjectionBundle.Cap.collapse_eq_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.collapse_eq_south

#check TopComb.ProjectionBundle.Cap.mapsTo_collapse
/-- info: 'TopComb.ProjectionBundle.Cap.mapsTo_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.mapsTo_collapse

#check TopComb.ProjectionBundle.Cap.lift_mem_northCompl
/-- info: 'TopComb.ProjectionBundle.Cap.lift_mem_northCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.lift_mem_northCompl

#check TopComb.ProjectionBundle.Cap.liftHomotopy_mem_northCompl
/-- info: 'TopComb.ProjectionBundle.Cap.liftHomotopy_mem_northCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.liftHomotopy_mem_northCompl

#check TopComb.ProjectionBundle.Cap.mapsTo_chart
/-- info: 'TopComb.ProjectionBundle.Cap.mapsTo_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.mapsTo_chart

#check TopComb.ProjectionBundle.Cap.norm_gt_subset
/-- info: 'TopComb.ProjectionBundle.Cap.norm_gt_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.norm_gt_subset

#check TopComb.ProjectionBundle.Cap.mapsTo_id_norm_gt
/-- info: 'TopComb.ProjectionBundle.Cap.mapsTo_id_norm_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.mapsTo_id_norm_gt

#check TopComb.ProjectionBundle.Cap.pairPull_collapse
/-- info: 'TopComb.ProjectionBundle.Cap.pairPull_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pairPull_collapse

#check TopComb.TubeValue.isClosed_core
/-- info: 'TopComb.TubeValue.isClosed_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.isClosed_core

#check TopComb.TubeValue.core_subset
/-- info: 'TopComb.TubeValue.core_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.core_subset

#check TopComb.TubeValue.zeroSet_subset_core
/-- info: 'TopComb.TubeValue.zeroSet_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.zeroSet_subset_core

#check TopComb.TubeValue.one_lt_of_notMem_core
/-- info: 'TopComb.TubeValue.one_lt_of_notMem_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.one_lt_of_notMem_core

#check TopComb.TubeValue.tubeFun_of_mem
/-- info: 'TopComb.TubeValue.tubeFun_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.tubeFun_of_mem

#check TopComb.TubeValue.tubeFun_of_notMem
/-- info: 'TopComb.TubeValue.tubeFun_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.tubeFun_of_notMem

#check TopComb.TubeValue.mapsTo_tubeMap
/-- info: 'TopComb.TubeValue.mapsTo_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.mapsTo_tubeMap

#check TopComb.TubeValue.mapsTo_southSet
/-- info: 'TopComb.TubeValue.mapsTo_southSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.mapsTo_southSet

#check TopComb.TubeValue.pairPull_tubeMap
/-- info: 'TopComb.TubeValue.pairPull_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.pairPull_tubeMap

#check TopComb.TubeValue.extendFun_apply
/-- info: 'TopComb.TubeValue.extendFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.extendFun_apply

#check TopComb.TubeValue.extendFun_of_notMem
/-- info: 'TopComb.TubeValue.extendFun_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.extendFun_of_notMem

#check TopComb.TubeValue.extend_apply
/-- info: 'TopComb.TubeValue.extend_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.extend_apply

#check TopComb.TubeValue.mapsTo_extend
/-- info: 'TopComb.TubeValue.mapsTo_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.mapsTo_extend

#check TopComb.TubeValue.exists_generator_of_isOpenEmbedding
/-- info: 'TopComb.TubeValue.exists_generator_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.exists_generator_of_isOpenEmbedding

#check TopComb.TubeValue.topEval_extend
/-- info: 'TopComb.TubeValue.topEval_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.topEval_extend

#check TopComb.TubeValue.isIdempotentElem_pr
/-- info: 'TopComb.TubeValue.isIdempotentElem_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.isIdempotentElem_pr

#check TopComb.TubeValue.exists_topEval_eq
/-- info: 'TopComb.TubeValue.exists_topEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.exists_topEval_eq

#check TopComb.fromCols_mul_fromRows_compl
/-- info: 'TopComb.fromCols_mul_fromRows_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fromCols_mul_fromRows_compl

#check TopComb.fromCols_mul_compl
/-- info: 'TopComb.fromCols_mul_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fromCols_mul_compl

#check TopComb.compl_mul_fromRows
/-- info: 'TopComb.compl_mul_fromRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compl_mul_fromRows

#check TopComb.glueMatrix_mul
/-- info: 'TopComb.glueMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMatrix_mul

#check TopComb.glueMatrix_transpose
/-- info: 'TopComb.glueMatrix_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMatrix_transpose

#check TopComb.glueMatrix_self
/-- info: 'TopComb.glueMatrix_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMatrix_self

#check TopComb.glueMatrix_map
/-- info: 'TopComb.glueMatrix_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMatrix_map

#check TopComb.continuous_fromRows'
/-- info: 'TopComb.continuous_fromRows'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fromRows'

#check TopComb.continuous_fromCols'
/-- info: 'TopComb.continuous_fromCols'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fromCols'

#check TopComb.continuous_glueMatrix
/-- info: 'TopComb.continuous_glueMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_glueMatrix

#check TopComb.KTheory.IdemFamily.toK_glue
/-- info: 'TopComb.KTheory.IdemFamily.toK_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.toK_glue

#check TopComb.RealIdem.pull_taut
/-- info: 'TopComb.RealIdem.pull_taut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealIdem.pull_taut

#check TopComb.CliffordBundle.realPlus_transpose
/-- info: 'TopComb.CliffordBundle.realPlus_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.realPlus_transpose

#check TopComb.CliffordBundle.realMinus_transpose
/-- info: 'TopComb.CliffordBundle.realMinus_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.realMinus_transpose

#check TopComb.CliffordBundle.realPlus_south
/-- info: 'TopComb.CliffordBundle.realPlus_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.realPlus_south

#check TopComb.CliffordBundle.plus_apply_complexify
/-- info: 'TopComb.CliffordBundle.plus_apply_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.plus_apply_complexify

#check TopComb.CliffordBundle.minus_apply_complexify
/-- info: 'TopComb.CliffordBundle.minus_apply_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.minus_apply_complexify

#check TopComb.CliffordBundle.realPlus_mul
/-- info: 'TopComb.CliffordBundle.realPlus_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.realPlus_mul

#check TopComb.CliffordBundle.realMinus_mul
/-- info: 'TopComb.CliffordBundle.realMinus_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.realMinus_mul

#check TopComb.CliffordBundle.symbol_complexify
/-- info: 'TopComb.CliffordBundle.symbol_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.symbol_complexify

#check TopComb.CliffordBundle.tubeFamily_south
/-- info: 'TopComb.CliffordBundle.tubeFamily_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.tubeFamily_south

#check TopComb.CliffordBundle.pull_tubeFamily
/-- info: 'TopComb.CliffordBundle.pull_tubeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pull_tubeFamily

#check TopComb.KTheory.IsPrimitive.mul_bottK
/-- info: 'TopComb.KTheory.IsPrimitive.mul_bottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsPrimitive.mul_bottK

#check TopComb.KTheory.isPrimitive_of_rankAt
/-- info: 'TopComb.KTheory.isPrimitive_of_rankAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isPrimitive_of_rankAt

#check TopComb.KTheory.IdemFamily.rankAt_toK
/-- info: 'TopComb.KTheory.IdemFamily.rankAt_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.rankAt_toK

#check TopComb.CliffordBundle.exists_pull_lineModule_eq
/-- info: 'TopComb.CliffordBundle.exists_pull_lineModule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_pull_lineModule_eq

#check TopComb.CliffordBundle.exists_pull_lineModule_eq_bottK
/-- info: 'TopComb.CliffordBundle.exists_pull_lineModule_eq_bottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_pull_lineModule_eq_bottK

#check TopComb.CliffordBundle.isPrimitive_of_trace_eq_one
/-- info: 'TopComb.CliffordBundle.isPrimitive_of_trace_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isPrimitive_of_trace_eq_one

#check TopComb.CliffordBundle.hasRank_spanBundle
/-- info: 'TopComb.CliffordBundle.hasRank_spanBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.hasRank_spanBundle

#check TopComb.CliffordBundle.exists_isPrimitive_pull
/-- info: 'TopComb.CliffordBundle.exists_isPrimitive_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_isPrimitive_pull

#check TopComb.CliffordBundle.isPrimitive_symbol
/-- info: 'TopComb.CliffordBundle.isPrimitive_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isPrimitive_symbol

#check TopComb.KTheory.IsPrimitive.of_pull
/-- info: 'TopComb.KTheory.IsPrimitive.of_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsPrimitive.of_pull

#check TopComb.ProjectionBundle.Cap.finrank_point
/-- info: 'TopComb.ProjectionBundle.Cap.finrank_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.finrank_point

#check TopComb.CliffordBundle.isPrimitive_symbol_of_rank
/-- info: 'TopComb.CliffordBundle.isPrimitive_symbol_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isPrimitive_symbol_of_rank

#check TopComb.TubeValue.subsingleton_point
/-- info: 'TopComb.TubeValue.subsingleton_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.subsingleton_point

#check TopComb.TubeValue.abs_pairEval_eq_one
/-- info: 'TopComb.TubeValue.abs_pairEval_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.abs_pairEval_eq_one

#check TopComb.TubeValue.pointChart_fst
/-- info: 'TopComb.TubeValue.pointChart_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.pointChart_fst

#check TopComb.TubeValue.pointChart_ht
/-- info: 'TopComb.TubeValue.pointChart_ht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.pointChart_ht

#check TopComb.TubeValue.len_chart
/-- info: 'TopComb.TubeValue.len_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.len_chart

#check TopComb.TubeValue.injective_pointChart
/-- info: 'TopComb.TubeValue.injective_pointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.injective_pointChart

#check TopComb.TubeValue.isOpenEmbedding_pointChart
/-- info: 'TopComb.TubeValue.isOpenEmbedding_pointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.isOpenEmbedding_pointChart

#check TopComb.TubeValue.mapsTo_pointChart
/-- info: 'TopComb.TubeValue.mapsTo_pointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.mapsTo_pointChart

#check TopComb.TubeValue.mapsTo_pullMap
/-- info: 'TopComb.TubeValue.mapsTo_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.mapsTo_pullMap

#check TopComb.TubeValue.isUnitOnFibres_chernPart
/-- info: 'TopComb.TubeValue.isUnitOnFibres_chernPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeValue.isUnitOnFibres_chernPart

#check TopComb.exists_continuous_leftInverse
/-- info: 'TopComb.exists_continuous_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_leftInverse

#check TopComb.exists_isSmoothEmbedding_prod
/-- info: 'TopComb.exists_isSmoothEmbedding_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothEmbedding_prod

#check TopComb.exists_normal_spinorBundle
/-- info: 'TopComb.exists_normal_spinorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normal_spinorBundle

#check TopComb.expSeries_eq
/-- info: 'TopComb.expSeries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expSeries_eq

#check TopComb.logOf_exp
/-- info: 'TopComb.logOf_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.logOf_exp

#check TopComb.logCoeff_expSeries
/-- info: 'TopComb.logCoeff_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.logCoeff_expSeries

#check TopComb.coeff_of_mul_self
/-- info: 'TopComb.coeff_of_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_of_mul_self

#check TopComb.ComplexProjectionBundle.HasRank.two_mul_coeff_eq
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.two_mul_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.two_mul_coeff_eq

#check TopComb.trace_eq_rank_real
/-- info: 'TopComb.trace_eq_rank_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_rank_real

#check TopComb.topEval_chernPart
/-- info: 'TopComb.topEval_chernPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topEval_chernPart

#check TopComb.exists_topEval_chernPart_eq
/-- info: 'TopComb.exists_topEval_chernPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_topEval_chernPart_eq

#check TopComb.exists_topEval_classOf_even
/-- info: 'TopComb.exists_topEval_classOf_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_topEval_classOf_even

#check TopComb.absPull_chernPart_eq
/-- info: 'TopComb.absPull_chernPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.absPull_chernPart_eq

#check TopComb.exists_powerSum_eq_two_mul
/-- info: 'TopComb.exists_powerSum_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_powerSum_eq_two_mul

#check TopComb.exists_cupIndex_eq_of_dim
/-- info: 'TopComb.exists_cupIndex_eq_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cupIndex_eq_of_dim

#check TopComb.exists_cupIndex_eq
/-- info: 'TopComb.exists_cupIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cupIndex_eq

#check @TopComb.FixedSetClosing.IsClosing.dvd
/-- info: 'TopComb.FixedSetClosing.IsClosing.dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosing.dvd

#check @TopComb.FixedSetClosing.dvd_addOrderOf_signsInvolution
/-- info: 'TopComb.FixedSetClosing.dvd_addOrderOf_signsInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.dvd_addOrderOf_signsInvolution
