module

import TopComb.Manifold.Multijet.Baire
import TopComb.Manifold.Multijet.Dimension
import TopComb.Manifold.Multijet.Interpolate

/-!
# Axiom audit of transversality for finite configurations

Run with `lake env lean -DwarningAsError=true Audit/Multijet.lean` from `lib/`.
-/

/-! ## Baire -/

#check TopComb.Multijet.exists_weakClosed_strong_nhds

/--
info: 'TopComb.Multijet.exists_weakClosed_strong_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.exists_weakClosed_strong_nhds

#check TopComb.Multijet.completelyMetrizable_smoothMaps_weak

/--
info: 'TopComb.Multijet.completelyMetrizable_smoothMaps_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.completelyMetrizable_smoothMaps_weak

#check TopComb.Multijet.baireSpace_smoothMaps_weak

/--
info: 'TopComb.Multijet.baireSpace_smoothMaps_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.baireSpace_smoothMaps_weak

#check TopComb.Multijet.baireSpace_smoothMaps_strong

/--
info: 'TopComb.Multijet.baireSpace_smoothMaps_strong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.baireSpace_smoothMaps_strong

/-! ## Bumps -/

#check TopComb.Multijet.exists_local_bumps

/--
info: 'TopComb.Multijet.exists_local_bumps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.exists_local_bumps

/-! ## Cover -/

#check TopComb.Multijet.exists_subordinate_compact_cover

/--
info: 'TopComb.Multijet.exists_subordinate_compact_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.exists_subordinate_compact_cover

/-! ## Dimension -/

#check TopComb.Multijet.IsEmbeddedOfDimension.of_open

/--
info: 'TopComb.Multijet.IsEmbeddedOfDimension.of_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.IsEmbeddedOfDimension.of_open

#check TopComb.Multijet.regular_zero_eq_empty_of_finrank_lt

/--
info: 'TopComb.Multijet.regular_zero_eq_empty_of_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.regular_zero_eq_empty_of_finrank_lt

#check TopComb.Multijet.isEmbeddedOfDimension_regular_zero

/--
info: 'TopComb.Multijet.isEmbeddedOfDimension_regular_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.isEmbeddedOfDimension_regular_zero

#check TopComb.Multijet.range_mfderiv_regular_zero

/--
info: 'TopComb.Multijet.range_mfderiv_regular_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.range_mfderiv_regular_zero

/-! ## Evaluation -/

#check TopComb.Multijet.continuousAt_fderiv_eval_comp

/--
info: 'TopComb.Multijet.continuousAt_fderiv_eval_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.continuousAt_fderiv_eval_comp

/-! ## Generic -/

#check TopComb.Multijet.ResidualGδ.isGδ

/--
info: 'TopComb.Multijet.ResidualGδ.isGδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.ResidualGδ.isGδ

#check TopComb.Multijet.ResidualGδ.dense

/--
info: 'TopComb.Multijet.ResidualGδ.dense' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.ResidualGδ.dense

#check TopComb.Multijet.isOpen_regularOn

/--
info: 'TopComb.Multijet.isOpen_regularOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.isOpen_regularOn

#check TopComb.Multijet.dense_regularOn_of_shift

/--
info: 'TopComb.Multijet.dense_regularOn_of_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.dense_regularOn_of_shift

#check TopComb.Multijet.generic_regularOn

/--
info: 'TopComb.Multijet.generic_regularOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.generic_regularOn

/-! ## Graph -/

#check TopComb.Multijet.graphTransverseAt_iff_of_mdifferentiableAt

/--
info: 'TopComb.Multijet.graphTransverseAt_iff_of_mdifferentiableAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.graphTransverseAt_iff_of_mdifferentiableAt

#check TopComb.Multijet.graphTransverseAt_iff

/--
info: 'TopComb.Multijet.graphTransverseAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.graphTransverseAt_iff

#check TopComb.Multijet.forall_graphTransverseAt_iff

/--
info: 'TopComb.Multijet.forall_graphTransverseAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.forall_graphTransverseAt_iff

#check TopComb.Multijet.graphTransverseAt_iff_range_sup

/--
info: 'TopComb.Multijet.graphTransverseAt_iff_range_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.graphTransverseAt_iff_range_sup

/-! ## Interpolate -/

#check TopComb.Multijet.exists_local_translations

/--
info: 'TopComb.Multijet.exists_local_translations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.exists_local_translations

#check TopComb.Multijet.generic_testMap

/--
info: 'TopComb.Multijet.generic_testMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.generic_testMap

#check TopComb.Multijet.generic_graphTransverse

/--
info: 'TopComb.Multijet.generic_graphTransverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.generic_graphTransverse

/-! ## Open -/

#check TopComb.Multijet.contMDiff_sectionMap

/--
info: 'TopComb.Multijet.contMDiff_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.contMDiff_sectionMap

#check TopComb.Multijet.contMDiff_testMap

/--
info: 'TopComb.Multijet.contMDiff_testMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.contMDiff_testMap

#check TopComb.Multijet.continuousAt_fderiv_testMap

/--
info: 'TopComb.Multijet.continuousAt_fderiv_testMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.continuousAt_fderiv_testMap

#check TopComb.Multijet.isOpen_testMap

/--
info: 'TopComb.Multijet.isOpen_testMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.isOpen_testMap

/-! ## Refinement -/

#check TopComb.Multijet.baireSpace_of_refinement

/--
info: 'TopComb.Multijet.baireSpace_of_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.baireSpace_of_refinement

/-! ## Regular -/

#check TopComb.Multijet.isOpen_isRegularPoint

/--
info: 'TopComb.Multijet.isOpen_isRegularPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.isOpen_isRegularPoint

#check TopComb.Multijet.isOpen_nonzero_or_regular

/--
info: 'TopComb.Multijet.isOpen_nonzero_or_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.isOpen_nonzero_or_regular

/-! ## Strong -/

#check TopComb.Multijet.perturb_apply

/--
info: 'TopComb.Multijet.perturb_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.perturb_apply

#check TopComb.Multijet.perturb_zero

/--
info: 'TopComb.Multijet.perturb_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.perturb_zero

#check TopComb.Multijet.continuous_perturb_weak

/--
info: 'TopComb.Multijet.continuous_perturb_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.continuous_perturb_weak

#check TopComb.Multijet.continuous_strong_of_eqOn_compl_compact

/--
info: 'TopComb.Multijet.continuous_strong_of_eqOn_compl_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.continuous_strong_of_eqOn_compl_compact

#check TopComb.Multijet.continuous_perturb_strong

/--
info: 'TopComb.Multijet.continuous_perturb_strong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.continuous_perturb_strong

#check TopComb.Multijet.tendsto_perturb_strong

/--
info: 'TopComb.Multijet.tendsto_perturb_strong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multijet.tendsto_perturb_strong
