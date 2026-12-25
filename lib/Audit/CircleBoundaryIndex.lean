module

import TopComb.CircleBoundaryIndex.BoundaryAverage
import TopComb.CircleBoundaryIndex.CochainsOfPairs
import TopComb.CircleBoundaryIndex.PairEvaluation
import TopComb.CircleBoundaryIndex.GluedIndex
import TopComb.CircleBoundaryIndex.BoundaryValues
import TopComb.CircleBoundaryIndex.SphereFamilies
import TopComb.CircleBoundaryIndex.LinearFamilies
import TopComb.CircleBoundaryIndex.ClutchingBundles
import TopComb.CircleBoundaryIndex.OpenGluing
import TopComb.CircleBoundaryIndex.OpenCollars
import TopComb.CircleBoundaryIndex.CollarCohomology
import TopComb.CircleBoundaryIndex.CollapseCohomology
import TopComb.CircleBoundaryIndex.FramedGluing
import TopComb.CircleBoundaryIndex.EquivariantRetraction
import TopComb.CircleBoundaryIndex.EquivariantCollar
import TopComb.CircleBoundaryIndex.InteriorManifold
import TopComb.CircleBoundaryIndex.PuncturedCollar
import TopComb.CircleBoundaryIndex.DoubleFraming
import TopComb.CircleBoundaryIndex.DoubleIndex
import TopComb.CircleBoundaryIndex.FramedOrientation
import TopComb.CircleBoundaryIndex.StableClutching
import TopComb.CircleBoundaryIndex.DoubleVanishing
import TopComb.CircleBoundaryIndex.Fillings
import TopComb.CircleBoundaryIndex.TangentComparison
import TopComb.CircleBoundaryIndex.PowerSumIndex
import TopComb.CircleBoundaryIndex.SphereFillings

/-! # Axiom audit of the library: the index of fillings of circle actions

Checks that the results of `TopComb/CircleBoundaryIndex/` on the union of two equivariant fillings, on
almost parallelizable manifolds and on the index of parallelizable fillings of a circle action on a
homotopy sphere depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircleBoundaryIndex.lean`. -/

/-- info: 'TopComb.isBoundaryPoint_smul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBoundaryPoint_smul_iff

/-- info: 'TopComb.SmoothParam.exists_tendsto_div_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.exists_tendsto_div_pos

/-- info: 'TopComb.contMDiff_integral_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_integral_of_boundary

/-- info: 'TopComb.SmoothParam.tendsto_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.tendsto_div

/-- info: 'TopComb.exists_invariant_boundaryDefiningFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_boundaryDefiningFunction

/-- info: 'TopComb.SmoothParam.tendsto_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.tendsto_div_zero

/-- info: 'TopComb.SimplexCochains.relValues_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.relValues_d

/-- info: 'TopComb.SimplexCochains.RelRepresents.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.push

/-- info: 'TopComb.SimplexCochains.exists_relRepresents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.exists_relRepresents

/-- info: 'TopComb.SimplexCochains.VanishesOn.exists_relValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.VanishesOn.exists_relValues

/-- info: 'TopComb.SimplexCochains.relValues_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.relValues_injective

/-- info: 'TopComb.SimplexCochains.RelRepresents.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.eq_zero_iff

/-- info: 'TopComb.SimplexCochains.RelRepresents.vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.vanishesOn

/-- info: 'TopComb.SimplexCochains.relValues_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.relValues_smul

/-- info: 'TopComb.SimplexCochains.RelRepresents.isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.isCocycle

/-- info: 'TopComb.SimplexCochains.shortExact_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.shortExact_eval

/-- info: 'TopComb.SimplexCochains.values_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.values_restrict

/-- info: 'TopComb.SimplexCochains.IsCocycle.exists_relRepresents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.IsCocycle.exists_relRepresents

/-- info: 'TopComb.SimplexCochains.RelRepresents.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.smul

/-- info: 'TopComb.SimplexCochains.vanishesOn_relValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.vanishesOn_relValues

/-- info: 'TopComb.SimplexCochains.relValues_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.relValues_pull

/-- info: 'TopComb.SimplexCochains.RelRepresents.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.represents

/-- info: 'TopComb.SimplexCochains.RelRepresents.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.RelRepresents.add

/-- info: 'TopComb.SimplexCochains.relValues_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.relValues_add

/-- info: 'TopComb.FramedManifolds.exists_isChainOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_isChainOf

/-- info: 'TopComb.FramedManifolds.cycleValue_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cycleValue_push

/-- info: 'TopComb.FramedManifolds.exists_isChainOf_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_isChainOf_boundary

/-- info: 'TopComb.FramedManifolds.chainValue_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainValue_subspace

/-- info: 'TopComb.FramedManifolds.IsChainOf.chainValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsChainOf.chainValue_eq

/-- info: 'TopComb.FramedManifolds.chainValue_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainValue_push

/-- info: 'TopComb.FramedManifolds.chainValue_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainValue_add

/-- info: 'TopComb.FramedManifolds.pairEval_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairEval_of_coboundary

/-- info: 'TopComb.FramedManifolds.chainValue_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainValue_smul

/-- info: 'TopComb.FramedManifolds.shortExact_pairChains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.shortExact_pairChains

/-- info: 'TopComb.FramedManifolds.IsChainOf.chainValue_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsChainOf.chainValue_congr

/-- info: 'TopComb.FramedManifolds.cycleValue_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cycleValue_homologyπ

/-- info: 'TopComb.FramedManifolds.chainValue_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainValue_coboundary

/-- info: 'TopComb.FramedManifolds.shortExact_pairChains_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.shortExact_pairChains_eval

/-- info: 'TopComb.FramedManifolds.pairEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairEval_eq

/-- info: 'TopComb.FramedManifolds.exists_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_functional

/-- info: 'TopComb.FramedManifolds.hasBoundaryValue_pairEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.hasBoundaryValue_pairEval

/-- info: 'TopComb.FramedManifolds.exists_cupIndex_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_cupIndex_eq_add

/-- info: 'TopComb.FramedManifolds.HasBoundaryValue.comp_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.HasBoundaryValue.comp_pairPull

/-- info: 'TopComb.FramedManifolds.VanishesOn.push_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.VanishesOn.push_eq_zero

/-- info: 'TopComb.FramedManifolds.isCocycle_push_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.isCocycle_push_of_mem

/-- info: 'TopComb.FramedManifolds.HasBoundaryValue.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.HasBoundaryValue.neg

/-- info: 'TopComb.FramedManifolds.exists_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_primitive

/-- info: 'TopComb.FramedManifolds.exists_extension_cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_extension_cochain

/-- info: 'TopComb.FramedManifolds.eq_zero_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.eq_zero_of_restrict

/-- info: 'TopComb.FramedManifolds.exists_boundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_boundaryValue

/-- info: 'TopComb.homotopic_one_of_reflections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_one_of_reflections

/-- info: 'TopComb.homotopic_pushHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_pushHalf

/-- info: 'TopComb.homotopic_mul_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_mul_reflection

/-- info: 'TopComb.segment_neg_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segment_neg_ne_zero

/-- info: 'TopComb.inner_unitSphereReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_unitSphereReflection

/-- info: 'ContinuousMap.Homotopic.group_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.Homotopic.group_inv

/-- info: 'TopComb.homotopic_of_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_segment

/-- info: 'TopComb.inner_sphereFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereFold

/-- info: 'ContinuousMap.Homotopic.group_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.Homotopic.group_mul

/-- info: 'TopComb.continuousMul_endomorphisms_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousMul_endomorphisms_prod

/-- info: 'TopComb.involutive_reflectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutive_reflectionMap

/-- info: 'TopComb.partialReflection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialReflection_apply

/-- info: 'TopComb.partialReflection_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialReflection_left

/-- info: 'TopComb.continuousMul_endomorphisms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousMul_endomorphisms

/-- info: 'TopComb.unitsFamily_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitsFamily_apply

/-- info: 'TopComb.isContinuousFamily_partialReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_partialReflection

/-- info: 'TopComb.IsContinuousFamily.units_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.units_apply

/-- info: 'TopComb.norm_sq_add_sq_pos_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_add_sq_pos_of_ne

/-- info: 'TopComb.isContinuousFamily_unitsFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_unitsFamily

/-- info: 'TopComb.exists_clutchingFrame_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_clutchingFrame_eq_iff

/-- info: 'TopComb.exists_clutchingBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_clutchingBundle

/-- info: 'TopComb.clutchingFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingFrame_apply

/-- info: 'TopComb.exists_projectionBundle_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_projectionBundle_of_frames

/-- info: 'TopComb.cutoff_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoff_le_one

/-- info: 'TopComb.continuous_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cutoff

/-- info: 'TopComb.cutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoff_eq_zero

/-- info: 'TopComb.cutoff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoff_nonneg

/-- info: 'TopComb.continuous_cutoffClutching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cutoffClutching

/-- info: 'TopComb.cutoffClutching_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoffClutching_apply

/-- info: 'TopComb.continuous_clutchingFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchingFrame

/-- info: 'TopComb.cutoffClutching_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoffClutching_eq_zero

/-- info: 'TopComb.injective_clutchingFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_clutchingFrame

/-- info: 'TopComb.cutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutoff_eq_one

/-- info: 'TopComb.extendInfty_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendInfty_of_notMem

/-- info: 'TopComb.exists_chartedSpace_of_openCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chartedSpace_of_openCover

/-- info: 'TopComb.exists_openGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_openGluing

/-- info: 'TopComb.extendInfty_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendInfty_of_mem

/-- info: 'TopComb.continuous_extendInfty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extendInfty

/-- info: 'TopComb.OpenCollar.IsEquivariant.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsEquivariant.dist

/-- info: 'TopComb.OpenCollar.IsSmooth.param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.param

/-- info: 'TopComb.OpenCollar.IsSmooth.neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.neck

/-- info: 'TopComb.OpenCollar.neck_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.neck_symm

/-- info: 'TopComb.OpenCollar.size_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.size_pos

/-- info: 'TopComb.OpenCollar.isOpen_collarSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.isOpen_collarSet

/-- info: 'TopComb.OpenCollar.neck_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.neck_slice

/-- info: 'TopComb.exists_mulAction_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_union

/-- info: 'TopComb.contMDiffSMul_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_union

/-- info: 'TopComb.OpenCollar.dist_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.dist_param

/-- info: 'TopComb.OpenCollar.proj_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.proj_param

/-- info: 'TopComb.OpenCollar.param_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.param_dist

/-- info: 'TopComb.OpenCollar.IsEquivariant.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsEquivariant.proj

/-- info: 'TopComb.OpenCollar.continuous_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.continuous_dist

/-- info: 'TopComb.OpenCollar.dist_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.dist_pos

/-- info: 'TopComb.OpenCollar.isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.isCompact

/-- info: 'TopComb.OpenCollar.neck_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.neck_param

/-- info: 'TopComb.OpenCollar.IsSmooth.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.dist

/-- info: 'TopComb.OpenCollar.IsEquivariant.neck_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsEquivariant.neck_smul

/-- info: 'TopComb.OpenCollar.exists_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_gluing

/-- info: 'TopComb.OpenCollar.slice_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.slice_mem

/-- info: 'TopComb.OpenCollar.exists_gluing_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_gluing_top

/-- info: 'TopComb.OpenCollar.continuousOn_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.continuousOn_proj

/-- info: 'TopComb.OpenCollar.IsSmooth.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsSmooth.proj

/-- info: 'TopComb.OpenCollar.IsEquivariant.smul_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.IsEquivariant.smul_param

/-- info: 'TopComb.OpenCollar.dist_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.dist_neck

/-- info: 'TopComb.OpenCollar.param_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.param_mem

/-- info: 'TopComb.OpenCollar.continuousOn_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.continuousOn_param

/-- info: 'TopComb.OpenCollar.isClosed_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.isClosed_neck

/-- info: 'TopComb.ClosedCollar.exists_param_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.exists_param_eq

/-- info: 'TopComb.bijective_pairPull_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairPull_of_comp

/-- info: 'TopComb.ClosedCollar.continuous_pushIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.continuous_pushIn

/-- info: 'TopComb.ClosedCollar.pushIn_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.pushIn_bounds

/-- info: 'TopComb.ClosedCollar.bijective_pairPull_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.bijective_pairPull_boundary

/-- info: 'TopComb.bijective_pairPull_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairPull_of_union

/-- info: 'TopComb.ClosedCollar.apply_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.apply_squeeze

/-- info: 'TopComb.ClosedCollar.apply_param_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.apply_param_interior

/-- info: 'TopComb.ClosedCollar.pushIn_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.pushIn_of_ge

/-- info: 'TopComb.ClosedCollar.squeeze_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.squeeze_incl

/-- info: 'TopComb.ClosedCollar.dist_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.dist_param

/-- info: 'TopComb.ClosedCollar.proj_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.proj_param

/-- info: 'TopComb.ClosedCollar.param_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.param_dist

/-- info: 'TopComb.ClosedCollar.dist_pushIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.dist_pushIn

/-- info: 'TopComb.ClosedCollar.continuousOn_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.continuousOn_param

/-- info: 'TopComb.OpenCollar.projCollar_comp_sliceCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.projCollar_comp_sliceCollar

/-- info: 'TopComb.ClosedCollar.size_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.size_pos

/-- info: 'TopComb.OpenCollar.bijective_absPull_sliceCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.bijective_absPull_sliceCollar

/-- info: 'TopComb.ClosedCollar.pushIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.pushIn_zero

/-- info: 'TopComb.ClosedCollar.exists_pushIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.exists_pushIn_eq

/-- info: 'TopComb.ClosedCollar.mapsTo_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.mapsTo_squeeze

/-- info: 'TopComb.ClosedCollar.bijective_pairPull_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.bijective_pairPull_squeeze

/-- info: 'TopComb.ClosedCollar.pushIn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.pushIn_of_le

/-- info: 'TopComb.ClosedCollar.continuousOn_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.continuousOn_proj

/-- info: 'TopComb.ClosedCollar.dist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.dist_nonneg

/-- info: 'TopComb.ClosedCollar.mapsTo_id_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.mapsTo_id_collar

/-- info: 'TopComb.OpenCollar.subsingleton_collarSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.subsingleton_collarSet

/-- info: 'TopComb.OpenCollar.exists_cupIndex_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_cupIndex_eq_add

/-- info: 'TopComb.ClosedCollar.continuous_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.continuous_dist

/-- info: 'TopComb.subsingleton_absH_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_absH_compl_point

/-- info: 'TopComb.finrank_absH_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_absH_onePoint

/-- info: 'TopComb.subsingleton_of_complexification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_complexification

/-- info: 'TopComb.injective_absPull_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_absPull_collapse

/-- info: 'TopComb.injective_changeRing_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_changeRing_ofReal

/-- info: 'TopComb.OpenCollar.hasFraming_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.hasFraming_gluing

/-- info: 'TopComb.OpenCollar.hasFraming_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.hasFraming_compl_point

/-- info: 'TopComb.IsFraming.continuous_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFraming.continuous_symm

/-- info: 'TopComb.OpenCollar.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_extension

/-- info: 'TopComb.IsFraming.exists_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFraming.exists_comparison

/-- info: 'TopComb.OpenCollar.contMDiffAt_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.contMDiffAt_neck

/-- info: 'TopComb.IsFraming.comp_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFraming.comp_isLocalDiffeomorph

/-- info: 'TopComb.isLocalDiffeomorphAt_invFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_invFun

/-- info: 'TopComb.OpenCollar.exists_comparison_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_comparison_neck

/-- info: 'TopComb.exists_equivariant_collar_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_collar_extension

/-- info: 'TopComb.exists_equivariant_boundaryRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_boundaryRetraction

/-- info: 'TopComb.IsSmoothlyEmbedded.of_isSmoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.of_isSmoothEmbedding

/-- info: 'TopComb.exists_equivariant_smoothCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_smoothCollar

/-- info: 'TopComb.exists_collar_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collar_of_retraction

/-- info: 'TopComb.exists_collar_inverse_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collar_inverse_near

/-- info: 'TopComb.exists_defining_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_defining_extension

/-- info: 'TopComb.contMDiffWithinAt_of_comp_isLocalDiffeomorphAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffWithinAt_of_comp_isLocalDiffeomorphAt

/-- info: 'TopComb.exists_interiorManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_interiorManifold

/-- info: 'TopComb.puncturedCollar_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.puncturedCollar_param

/-- info: 'TopComb.punctureDist_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.punctureDist_pos

/-- info: 'TopComb.coe_radialDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_radialDirection

/-- info: 'TopComb.puncturedCollar_param_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.puncturedCollar_param_neck

/-- info: 'TopComb.OpenCollar.exists_gluing_of_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_gluing_of_neck

/-- info: 'TopComb.unitVector_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVector_smul

/-- info: 'TopComb.exists_of_punctureDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_punctureDist_lt

/-- info: 'TopComb.continuousOn_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_unitVector

/-- info: 'TopComb.norm_smul_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_smul_unitVector

/-- info: 'TopComb.contMDiffOn_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffOn_neck

/-- info: 'TopComb.exists_punctureMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_punctureMap_eq

/-- info: 'TopComb.punctureDist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.punctureDist_apply

/-- info: 'TopComb.punctureNeckMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.punctureNeckMap_ne_zero

/-- info: 'TopComb.continuous_punctureDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_punctureDist

/-- info: 'TopComb.contDiffAt_punctureNeckMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_punctureNeckMap

/-- info: 'TopComb.continuous_extend_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extend_const

/-- info: 'TopComb.IsBallComparison.apply_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.apply_mfderiv

/-- info: 'TopComb.IsBallComparison.hasFraming_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.hasFraming_double

/-- info: 'TopComb.IsBallComparison.clutching_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.clutching_apply

/-- info: 'TopComb.isLocalDiffeomorph_puncturedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_puncturedBall

/-- info: 'TopComb.IsBallComparison.isContinuousFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.isContinuousFamily

/-- info: 'TopComb.IsBallComparison.apply_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.apply_neck

/-- info: 'TopComb.fderiv_punctureNeckMap_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_punctureNeckMap_half

/-- info: 'TopComb.exists_isBallComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBallComparison

/-- info: 'TopComb.sphereHomeomorph_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereHomeomorph_reflection

/-- info: 'TopComb.FramedManifolds.exists_puncturedFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_puncturedFunctional

/-- info: 'TopComb.FramedManifolds.exists_cupIndex_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_cupIndex_double

/-- info: 'TopComb.FramedManifolds.absPull_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.absPull_reflection

/-- info: 'TopComb.nonempty_homologicalOrientation_of_hasFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologicalOrientation_of_hasFraming

/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_framing

/-- info: 'TopComb.continuous_outerRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_outerRay

/-- info: 'TopComb.outerRay_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerRay_of_ne

/-- info: 'TopComb.homotopic_sq_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_sq_single

/-- info: 'TopComb.isContinuousFamily_doubleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_doubleFamily

/-- info: 'TopComb.exists_stable_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stable_homotopy

/-- info: 'TopComb.isContinuousFamily_singleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_singleFamily

/-- info: 'TopComb.homotopic_one_of_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_one_of_double

/-- info: 'TopComb.outerRay_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerRay_zero

/-- info: 'TopComb.realPart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realPart_eq_zero

/-- info: 'TopComb.continuous_realPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_realPart

/-- info: 'TopComb.isContinuousFamily_rotationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_rotationFamily

/-- info: 'TopComb.IsBallComparison.cupIndex_eq_zero_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.cupIndex_eq_zero_of_stable

/-- info: 'TopComb.IsBallComparison.cupIndex_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.cupIndex_eq_zero

/-- info: 'TopComb.ClosedCollar.exists_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCollar.exists_functional

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.isRelFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.isRelFundamentalClass

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.exists_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.exists_interior

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.map_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.map_smul

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.boundary_eq

/-- info: 'TopComb.IsParallelizable.hasFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsParallelizable.hasFraming

/-- info: 'TopComb.FramedManifolds.mapsTo_boundary_compl_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.mapsTo_boundary_compl_singleton

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.range_eq

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.isSmoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.isSmoothEmbedding

/-- info: 'TopComb.FramedManifolds.exists_closed_of_fillings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_closed_of_fillings

/-- info: 'TopComb.bijective_mfderiv_of_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_mfderiv_of_isLocalDiffeomorph

/-- info: 'TopComb.isOpenEmbedding_halfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_halfBall

/-- info: 'TopComb.IsBallComparison.symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.symm_apply

/-- info: 'TopComb.outerTangentMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerTangentMap_apply

/-- info: 'TopComb.continuous_outerCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_outerCutoff

/-- info: 'TopComb.IsBallComparison.exists_tangentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallComparison.exists_tangentMap

/-- info: 'TopComb.continuous_outerTangentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_outerTangentMap

/-- info: 'TopComb.continuous_innerTangentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_innerTangentMap

/-- info: 'TopComb.powerSum_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSum_eq_zero_iff

/-- info: 'TopComb.hasRank_clutchingBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasRank_clutchingBundle

/-- info: 'TopComb.StageTangent.TangentModel.cupIndex_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.cupIndex_eq_zero

/-- info: 'TopComb.FramedManifolds.fillingIndex_eq_of_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.fillingIndex_eq_of_diffeomorph

/-- info: 'TopComb.FramedManifolds.fillingIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.fillingIndex_eq

/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_connected

/-- info: 'TopComb.FramedManifolds.IsCircleFilling.comp_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.comp_diffeomorph

/-- info: 'TopComb.contractibleSpace_compl_of_homotopyEquiv_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_compl_of_homotopyEquiv_sphere

/-- info: 'TopComb.subsingleton_absH_of_homotopyEquiv_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_absH_of_homotopyEquiv_sphere

/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_circleAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_circleAction
