module

import TopComb.Manifold.StrongWhitney.ChartForm
import TopComb.Manifold.StrongWhitney.Charts
import TopComb.Manifold.StrongWhitney.Components
import TopComb.Manifold.StrongWhitney.Defs
import TopComb.Manifold.StrongWhitney.DimLE
import TopComb.Manifold.StrongWhitney.Generic
import TopComb.Manifold.StrongWhitney.Injection
import TopComb.Manifold.StrongWhitney.Kink
import TopComb.Manifold.StrongWhitney.KinkGlue
import TopComb.Manifold.StrongWhitney.KinkLocal
import TopComb.Manifold.StrongWhitney.Pairs
import TopComb.Manifold.StrongWhitney.Projection
import TopComb.Manifold.StrongWhitney.Veronese

/-!
# Axiom audit for Whitney's generic projection

`Manifold/StrongWhitney/`: smooth dimension counts and the solving of linear equations in a
parameter (`DimLE.lean`), the cubic lift in general position (`Veronese.lean`), generic linear
projections of a family of pieces (`Generic.lean`), derivatives in charts (`Charts.lean`),
self-transverse immersions (`Defs.lean`), the weak Whitney embedding theorem with the
self-transverse immersions into `ℝ^{2p}` (`Projection.lean`), continuous injections from
connected components and of closed curves into `ℝ²` (`Components.lean`), Whitney's kink
(`Kink.lean`, `KinkLocal.lean`, `KinkGlue.lean`) and Whitney-paired self-transverse immersions
(`IsWhitneyPaired` in `Defs.lean`, `Pairs.lean`), Whitney pairs in chart form (`ChartForm.lean`)
and continuous injections of closed manifolds into `ℝ^{2p}` (`Injection.lean`). Every guarded axiom list is
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.StrongWhitney.exists_embedding_two_mul_add_one

/--
info: 'TopComb.StrongWhitney.exists_embedding_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_embedding_two_mul_add_one

#check @TopComb.StrongWhitney.exists_isSelfTransverseImmersion

/--
info: 'TopComb.StrongWhitney.exists_isSelfTransverseImmersion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_isSelfTransverseImmersion

#check @TopComb.StrongWhitney.IsSelfTransverseImmersion

/--
info: 'TopComb.StrongWhitney.IsSelfTransverseImmersion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.IsSelfTransverseImmersion

#check @TopComb.StrongWhitney.exists_generalPosition

/--
info: 'TopComb.StrongWhitney.exists_generalPosition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_generalPosition

#check @TopComb.StrongWhitney.GeneralPosition.exists_odd

/--
info: 'TopComb.StrongWhitney.GeneralPosition.exists_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.GeneralPosition.exists_odd

#check @TopComb.StrongWhitney.GeneralPosition.exists_even

/--
info: 'TopComb.StrongWhitney.GeneralPosition.exists_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.GeneralPosition.exists_even

#check @TopComb.StrongWhitney.veronese_secant_tangent_indep

/--
info: 'TopComb.StrongWhitney.veronese_secant_tangent_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.veronese_secant_tangent_indep

#check @TopComb.StrongWhitney.veronese_secant_indep

/--
info: 'TopComb.StrongWhitney.veronese_secant_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.veronese_secant_indep

#check @TopComb.StrongWhitney.smoothDimLE_solve_linear

/--
info: 'TopComb.StrongWhitney.smoothDimLE_solve_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.smoothDimLE_solve_linear

#check @TopComb.StrongWhitney.smoothDimLE_bad_params

/--
info: 'TopComb.StrongWhitney.smoothDimLE_bad_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.smoothDimLE_bad_params

#check @TopComb.StrongWhitney.smoothDimLE_levelSet

/--
info: 'TopComb.StrongWhitney.smoothDimLE_levelSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.smoothDimLE_levelSet

#check @TopComb.StrongWhitney.SmoothDimLE.dense_compl

/--
info: 'TopComb.StrongWhitney.SmoothDimLE.dense_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.SmoothDimLE.dense_compl

#check @TopComb.StrongWhitney.smoothDimLE_sphere

/--
info: 'TopComb.StrongWhitney.smoothDimLE_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.smoothDimLE_sphere

#check @TopComb.StrongWhitney.fderiv_comp_extChartAt_symm

/--
info: 'TopComb.StrongWhitney.fderiv_comp_extChartAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.fderiv_comp_extChartAt_symm

#check @TopComb.StrongWhitney.injective_fderiv_comp_extChartAt_symm_iff

/--
info: 'TopComb.StrongWhitney.injective_fderiv_comp_extChartAt_symm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.injective_fderiv_comp_extChartAt_symm_iff

#check @TopComb.StrongWhitney.range_fderiv_comp_extChartAt_symm

/--
info: 'TopComb.StrongWhitney.range_fderiv_comp_extChartAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.range_fderiv_comp_extChartAt_symm

#check @TopComb.StrongWhitney.exists_mem_nhds_injOn_of_injective_fderiv

/--
info: 'TopComb.StrongWhitney.exists_mem_nhds_injOn_of_injective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_mem_nhds_injOn_of_injective_fderiv

#check @TopComb.StrongWhitney.exists_continuous_injective_of_components

/--
info: 'TopComb.StrongWhitney.exists_continuous_injective_of_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_continuous_injective_of_components

#check @TopComb.StrongWhitney.exists_arc_connectedComponent

/--
info: 'TopComb.StrongWhitney.exists_arc_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_arc_connectedComponent

#check @TopComb.StrongWhitney.exists_continuous_injective_two_of_one

/--
info: 'TopComb.StrongWhitney.exists_continuous_injective_two_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_continuous_injective_two_of_one

#check @TopComb.StrongWhitney.exists_isWhitneyPaired

/--
info: 'TopComb.StrongWhitney.exists_isWhitneyPaired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_isWhitneyPaired

#check @TopComb.StrongWhitney.IsWhitneyPaired

/--
info: 'TopComb.StrongWhitney.IsWhitneyPaired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.IsWhitneyPaired

#check @TopComb.StrongWhitney.exists_kink

/--
info: 'TopComb.StrongWhitney.exists_kink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_kink

#check @TopComb.StrongWhitney.exists_localKink

/--
info: 'TopComb.StrongWhitney.exists_localKink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_localKink

#check @TopComb.StrongWhitney.exists_splitting

/--
info: 'TopComb.StrongWhitney.exists_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_splitting

#check @TopComb.StrongWhitney.Kink.model_eq_model_iff

/--
info: 'TopComb.StrongWhitney.Kink.model_eq_model_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.Kink.model_eq_model_iff

#check @TopComb.StrongWhitney.Kink.injective_fderiv_model

/--
info: 'TopComb.StrongWhitney.Kink.injective_fderiv_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.Kink.injective_fderiv_model

#check @TopComb.StrongWhitney.Kink.bijective_coprod_fderiv_model

/--
info: 'TopComb.StrongWhitney.Kink.bijective_coprod_fderiv_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.Kink.bijective_coprod_fderiv_model

#check @TopComb.StrongWhitney.Kink.kinkAt_eq_kinkAt_iff

/--
info: 'TopComb.StrongWhitney.Kink.kinkAt_eq_kinkAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.Kink.kinkAt_eq_kinkAt_iff

#check @TopComb.StrongWhitney.IsSelfTransverseImmersion.comp_diffeomorph_symm

/--
info: 'TopComb.StrongWhitney.IsSelfTransverseImmersion.comp_diffeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.IsSelfTransverseImmersion.comp_diffeomorph_symm

#check @TopComb.StrongWhitney.exists_enum_doublePoints

/--
info: 'TopComb.StrongWhitney.exists_enum_doublePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_enum_doublePoints

#check @TopComb.StrongWhitney.disjoint_segment_moment

/--
info: 'TopComb.StrongWhitney.disjoint_segment_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.disjoint_segment_moment

#check @TopComb.StrongWhitney.moment_not_mem_segment

/--
info: 'TopComb.StrongWhitney.moment_not_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.moment_not_mem_segment

#check @TopComb.StrongWhitney.chartDet_ne_zero

/--
info: 'TopComb.StrongWhitney.chartDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.chartDet_ne_zero

#check @TopComb.StrongWhitney.exists_det_neg_of_chartDet

/--
info: 'TopComb.StrongWhitney.exists_det_neg_of_chartDet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_det_neg_of_chartDet

#check @TopComb.StrongWhitney.exists_box

/--
info: 'TopComb.StrongWhitney.exists_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_box

#check @TopComb.sign₂_eq_neg_of_coprod

/--
info: 'TopComb.sign₂_eq_neg_of_coprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sign₂_eq_neg_of_coprod

#check @TopComb.StrongWhitney.smoothDimLE_badApex

/--
info: 'TopComb.StrongWhitney.smoothDimLE_badApex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.smoothDimLE_badApex

#check @TopComb.StrongWhitney.exists_apices

/--
info: 'TopComb.StrongWhitney.exists_apices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_apices

#check @TopComb.StrongWhitney.exists_whitneyChartPairs

/--
info: 'TopComb.StrongWhitney.exists_whitneyChartPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_whitneyChartPairs

#check @TopComb.StrongWhitney.exists_continuous_injective_of_isWhitneyPaired

/--
info: 'TopComb.StrongWhitney.exists_continuous_injective_of_isWhitneyPaired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_continuous_injective_of_isWhitneyPaired

#check @TopComb.StrongWhitney.exists_continuous_injective_two_mul_of_three_le

/--
info: 'TopComb.StrongWhitney.exists_continuous_injective_two_mul_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_continuous_injective_two_mul_of_three_le

#check @TopComb.StrongWhitney.exists_continuous_injective_two_mul

/--
info: 'TopComb.StrongWhitney.exists_continuous_injective_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.exists_continuous_injective_two_mul
