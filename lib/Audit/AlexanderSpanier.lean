module

import TopComb.AlexanderSpanier.Cochains
import TopComb.AlexanderSpanier.Cohomology
import TopComb.AlexanderSpanier.Homotopy
import TopComb.AlexanderSpanier.Tautness
import TopComb.AlexanderSpanier.MayerVietoris
import TopComb.AlexanderSpanier.JoinStages
import TopComb.AlexanderSpanier.StageComparison
import TopComb.AlexanderSpanier.BorelTautness
import TopComb.AlexanderSpanier.RelativeTautness

/-!
# Axiom audit for Alexander–Spanier cohomology

`AlexanderSpanier` (tom Dieck, *Transformation Groups*, III.(3.5) and III.(3.15), Exercise 3).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `Cochains` -/

/--
info: 'TopComb.AlexanderSpanier.fixFirst' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.fixFirst

/--
info: 'TopComb.AlexanderSpanier.fixFirst_apply' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.fixFirst_apply

/--
info: 'TopComb.AlexanderSpanier.pull' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull

/--
info: 'TopComb.AlexanderSpanier.pull_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_apply

/--
info: 'TopComb.AlexanderSpanier.pull_pull' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_pull

/--
info: 'TopComb.AlexanderSpanier.pull_id' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_id

/--
info: 'TopComb.AlexanderSpanier.coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary

/--
info: 'TopComb.AlexanderSpanier.coboundary_zero_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_zero_apply

/--
info: 'TopComb.AlexanderSpanier.coboundary_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_cons

/--
info: 'TopComb.AlexanderSpanier.fixFirst_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.fixFirst_coboundary

/--
info: 'TopComb.AlexanderSpanier.coboundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_zero

/--
info: 'TopComb.AlexanderSpanier.coboundary_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_add

/--
info: 'TopComb.AlexanderSpanier.coboundary_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_neg

/--
info: 'TopComb.AlexanderSpanier.coboundary_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_sub

/--
info: 'TopComb.AlexanderSpanier.coboundary_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_smul

/--
info: 'TopComb.AlexanderSpanier.coboundary_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_sum

/--
info: 'TopComb.AlexanderSpanier.coboundary_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_coboundary

/--
info: 'TopComb.AlexanderSpanier.coboundary_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_congr

/--
info: 'TopComb.AlexanderSpanier.pull_sub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_sub

/--
info: 'TopComb.AlexanderSpanier.pull_add' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_add

/--
info: 'TopComb.AlexanderSpanier.coboundary_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_pull

/--
info: 'TopComb.AlexanderSpanier.prism' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.prism

/--
info: 'TopComb.AlexanderSpanier.prism_arity_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.prism_arity_zero

/--
info: 'TopComb.AlexanderSpanier.prism_cons' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.prism_cons

/--
info: 'TopComb.AlexanderSpanier.comp_cons' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.comp_cons

/--
info: 'TopComb.AlexanderSpanier.prism_sub' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.prism_sub

/--
info: 'TopComb.AlexanderSpanier.coboundary_prism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_prism

/--
info: 'TopComb.AlexanderSpanier.prism_eq_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.prism_eq_zero

/--
info: 'TopComb.AlexanderSpanier.triangle' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.triangle

/--
info: 'TopComb.AlexanderSpanier.triangle_cons' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.triangle_cons

/--
info: 'TopComb.AlexanderSpanier.triangle_sub' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.triangle_sub

/--
info: 'TopComb.AlexanderSpanier.triangle_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.triangle_coboundary

/--
info: 'TopComb.AlexanderSpanier.triangle_eq_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.triangle_eq_zero

/-! ### `Cohomology` -/

/--
info: 'TopComb.AlexanderSpanier.eventually_diagonal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventually_diagonal_iff

/--
info: 'TopComb.AlexanderSpanier.eventually_diagonal_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventually_diagonal_forall

/--
info: 'TopComb.AlexanderSpanier.tendsto_comp_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.tendsto_comp_diagonal

/--
info: 'TopComb.AlexanderSpanier.tendsto_face_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.tendsto_face_diagonal

/--
info: 'TopComb.AlexanderSpanier.eq_const_of_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eq_const_of_one

/--
info: 'TopComb.AlexanderSpanier.coboundary_eventuallyEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_eventuallyEq

/--
info: 'TopComb.AlexanderSpanier.IsCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCocycle

/--
info: 'TopComb.AlexanderSpanier.IsCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCoboundary

/--
info: 'TopComb.AlexanderSpanier.IsCoboundary.isCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCoboundary.isCocycle

/--
info: 'TopComb.AlexanderSpanier.isCoboundary_of_eventuallyEq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCoboundary_of_eventuallyEq_zero

/--
info: 'TopComb.AlexanderSpanier.isCoboundary_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCoboundary_zero_iff

/--
info: 'TopComb.AlexanderSpanier.isCoboundary_succ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCoboundary_succ_iff

/--
info: 'TopComb.AlexanderSpanier.IsCocycle.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCocycle.pull

/--
info: 'TopComb.AlexanderSpanier.IsCoboundary.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCoboundary.pull

/--
info: 'TopComb.AlexanderSpanier.cocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.cocycles

/--
info: 'TopComb.AlexanderSpanier.coboundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundaries

/--
info: 'TopComb.AlexanderSpanier.Cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Cohomology

/--
info: 'TopComb.AlexanderSpanier.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.cls

/--
info: 'TopComb.AlexanderSpanier.exists_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_cls

/--
info: 'TopComb.AlexanderSpanier.cls_eq_cls_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.cls_eq_cls_iff

/--
info: 'TopComb.AlexanderSpanier.cls_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.cls_eq_zero_iff

/--
info: 'TopComb.AlexanderSpanier.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map

/--
info: 'TopComb.AlexanderSpanier.map_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_cls

/--
info: 'TopComb.AlexanderSpanier.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_id

/--
info: 'TopComb.AlexanderSpanier.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_comp

/--
info: 'TopComb.AlexanderSpanier.map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_map

/--
info: 'TopComb.AlexanderSpanier.mapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.mapEquiv

/--
info: 'TopComb.AlexanderSpanier.mapEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.mapEquiv_apply

/--
info: 'TopComb.AlexanderSpanier.zeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.zeroEquiv

/-! ### `Homotopy` -/

/--
info: 'TopComb.AlexanderSpanier.level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.level

/--
info: 'TopComb.AlexanderSpanier.grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.grid

/--
info: 'TopComb.AlexanderSpanier.grid_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.grid_two_mul

/--
info: 'TopComb.AlexanderSpanier.grid_le_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.grid_le_grid

/--
info: 'TopComb.AlexanderSpanier.gridPrism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.gridPrism

/--
info: 'TopComb.AlexanderSpanier.gridTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.gridTriangle

/--
info: 'TopComb.AlexanderSpanier.VanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesOn

/--
info: 'TopComb.AlexanderSpanier.VanishesOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesOn.mono

/--
info: 'TopComb.AlexanderSpanier.VanishesOn.succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesOn.succ

/--
info: 'TopComb.AlexanderSpanier.VanishesOn.of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesOn.of_le

/--
info: 'TopComb.AlexanderSpanier.gridPrism_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.gridPrism_eq_zero

/--
info: 'TopComb.AlexanderSpanier.gridTriangle_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.gridTriangle_eq_zero

/--
info: 'TopComb.AlexanderSpanier.coboundary_gridPrism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_gridPrism

/--
info: 'TopComb.AlexanderSpanier.gridTriangle_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.gridTriangle_coboundary

/--
info: 'TopComb.AlexanderSpanier.corrected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.corrected

/--
info: 'TopComb.AlexanderSpanier.corrected_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.corrected_succ

/--
info: 'TopComb.AlexanderSpanier.corrected_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.corrected_eq

/--
info: 'TopComb.AlexanderSpanier.limitCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.limitCochain

/--
info: 'TopComb.AlexanderSpanier.limitCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.limitCochain_eq

/--
info: 'TopComb.AlexanderSpanier.coboundary_limitCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_limitCochain

/--
info: 'TopComb.AlexanderSpanier.exists_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_vanishesOn

/--
info: 'TopComb.AlexanderSpanier.isCoboundary_level_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCoboundary_level_sub

/--
info: 'TopComb.AlexanderSpanier.map_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_eq_of_homotopic

/--
info: 'TopComb.AlexanderSpanier.bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.bijective_map

/-! ### `Tautness` -/

/--
info: 'TopComb.AlexanderSpanier.HasSmallRetractions' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasSmallRetractions

/--
info: 'TopComb.AlexanderSpanier.HasBarycentricRefinements' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasBarycentricRefinements

/--
info: 'TopComb.AlexanderSpanier.HasBarycentricRefinements.hasSmallRetractions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasBarycentricRefinements.hasSmallRetractions

/--
info: 'TopComb.AlexanderSpanier.hasSmallRetractions_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasSmallRetractions_of_retraction

/--
info: 'TopComb.AlexanderSpanier.exists_barycentric_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_barycentric_refinement

/--
info: 'TopComb.AlexanderSpanier.hasBarycentricRefinements_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasBarycentricRefinements_of_isClosed

/--
info: 'TopComb.AlexanderSpanier.hasBarycentricRefinements_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasBarycentricRefinements_of_paracompact

/--
info: 'TopComb.AlexanderSpanier.hasBarycentricRefinements_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasBarycentricRefinements_of_isCompact

/--
info: 'TopComb.AlexanderSpanier.hasSmallRetractions_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasSmallRetractions_of_isCompact

/--
info: 'TopComb.AlexanderSpanier.hasSmallRetractions_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasSmallRetractions_of_isClosed

/--
info: 'TopComb.AlexanderSpanier.hasSmallRetractions_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.hasSmallRetractions_of_paracompact

/--
info: 'TopComb.AlexanderSpanier.HasSmallRetractions.preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasSmallRetractions.preimage

/--
info: 'TopComb.AlexanderSpanier.HasSmallRetractions.image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasSmallRetractions.image

/--
info: 'TopComb.AlexanderSpanier.HasSmallRetractions.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasSmallRetractions.exists_extension

/--
info: 'TopComb.AlexanderSpanier.HasSmallRetractions.exists_restriction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.HasSmallRetractions.exists_restriction_eq_zero

/-! ### `MayerVietoris` -/

/--
info: 'TopComb.AlexanderSpanier.extendZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.extendZero

/--
info: 'TopComb.AlexanderSpanier.pull_extendZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.pull_extendZero

/--
info: 'TopComb.AlexanderSpanier.extendZero_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.extendZero_zero

/--
info: 'TopComb.AlexanderSpanier.eventually_diagonal_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventually_diagonal_comp

/--
info: 'TopComb.AlexanderSpanier.eventuallyEq_of_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventuallyEq_of_pull

/--
info: 'TopComb.AlexanderSpanier.eventuallyEq_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventuallyEq_pull

/--
info: 'TopComb.AlexanderSpanier.IsCocycle.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsCocycle.congr

/--
info: 'TopComb.AlexanderSpanier.eventually_coboundary_of_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventually_coboundary_of_pull

/--
info: 'TopComb.AlexanderSpanier.Splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting

/--
info: 'TopComb.AlexanderSpanier.exists_glued_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_glued_cochain

/--
info: 'TopComb.AlexanderSpanier.Splitting.isOpenEmbedding_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.isOpenEmbedding_comp

/--
info: 'TopComb.AlexanderSpanier.Splitting.comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.comp_eq

/--
info: 'TopComb.AlexanderSpanier.Splitting.weight_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.weight_inl

/--
info: 'TopComb.AlexanderSpanier.Splitting.weight_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.weight_inr

/--
info: 'TopComb.AlexanderSpanier.Splitting.cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.cover

/--
info: 'TopComb.AlexanderSpanier.Splitting.isCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.isCocycle

/--
info: 'TopComb.AlexanderSpanier.Splitting.exists_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.exists_glue

/--
info: 'TopComb.AlexanderSpanier.Splitting.eq_zero_of_degree_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.eq_zero_of_degree_zero

/--
info: 'TopComb.AlexanderSpanier.Splitting.eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Splitting.eq_zero

/--
info: 'TopComb.AlexanderSpanier.Exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.comp_eq

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.comp_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.comp_step

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.injective_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.injective_step

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.range_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.range_mono

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.exists_glued_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.exists_glued_cochain

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.exists_cocycle_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.exists_cocycle_extension

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.exists_common_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.exists_common_extension

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.surjective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.surjective_map

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.eq_zero_of_degree_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.eq_zero_of_degree_zero

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.eq_zero

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.map_eq_zero

/--
info: 'TopComb.AlexanderSpanier.Exhaustion.bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.Exhaustion.bijective_map

/-! ### `JoinStages` -/

/--
info: 'TopComb.JoinStages.isEmbedding_onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.isEmbedding_onOrbits

/--
info: 'TopComb.JoinStages.range_onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.range_onOrbits

/--
info: 'TopComb.JoinStages.isOpenEmbedding_onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.isOpenEmbedding_onOrbits

/--
info: 'TopComb.JoinStages.Reweighting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting

/--
info: 'TopComb.JoinStages.Reweighting.interp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.interp

/--
info: 'TopComb.JoinStages.Reweighting.interp_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.interp_nonneg

/--
info: 'TopComb.JoinStages.Reweighting.pos_of_interp_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.pos_of_interp_pos

/--
info: 'TopComb.JoinStages.Reweighting.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.point

/--
info: 'TopComb.JoinStages.Reweighting.weight_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.weight_point

/--
info: 'TopComb.JoinStages.Reweighting.label_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.label_point

/--
info: 'TopComb.JoinStages.Reweighting.continuous_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.continuous_point

/--
info: 'TopComb.JoinStages.Reweighting.point_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.point_smul

/--
info: 'TopComb.JoinStages.Reweighting.point_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.point_zero

/--
info: 'TopComb.JoinStages.Reweighting.weight_point_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.weight_point_one

/--
info: 'TopComb.JoinStages.Reweighting.point_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Reweighting.point_eq_self

/--
info: 'TopComb.JoinStages.Orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.Orbits

/--
info: 'TopComb.JoinStages.inclOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.inclOrbits

/--
info: 'TopComb.JoinStages.inclOrbits_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.inclOrbits_mk

/--
info: 'TopComb.JoinStages.inclOrbits_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.inclOrbits_comp

/--
info: 'TopComb.JoinStages.mk_mem_range_inclOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.mk_mem_range_inclOrbits

/--
info: 'TopComb.JoinStages.isOpenEmbedding_inclOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.isOpenEmbedding_inclOrbits

/--
info: 'TopComb.JoinStages.deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.deform

/--
info: 'TopComb.JoinStages.inclOrbits_comp_deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.inclOrbits_comp_deform

/--
info: 'TopComb.JoinStages.deform_comp_inclOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.deform_comp_inclOrbits

/--
info: 'TopComb.JoinStages.partialSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum

/--
info: 'TopComb.JoinStages.continuous_partialSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.continuous_partialSum

/--
info: 'TopComb.JoinStages.partialSum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_smul

/--
info: 'TopComb.JoinStages.partialSum_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_mono

/--
info: 'TopComb.JoinStages.exists_partialSum_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.exists_partialSum_eq_one

/--
info: 'TopComb.JoinStages.stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stage

/--
info: 'TopComb.JoinStages.mem_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.mem_stage

/--
info: 'TopComb.JoinStages.stage_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stage_mono

/--
info: 'TopComb.JoinStages.partialSum_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_eq_one

/--
info: 'TopComb.JoinStages.normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.normal

/--
info: 'TopComb.JoinStages.normal_point_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.normal_point_one_mem

/--
info: 'TopComb.JoinStages.normal_weight_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.normal_weight_of_mem

/--
info: 'TopComb.JoinStages.normal_point_weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.normal_point_weight_le

/--
info: 'TopComb.JoinStages.le_partialSum_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.le_partialSum_normal

/--
info: 'TopComb.JoinStages.isCompact_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.isCompact_stage

/-! ### `StageComparison` -/

/--
info: 'TopComb.JoinStages.lowPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.lowPart

/--
info: 'TopComb.JoinStages.highPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highPart

/--
info: 'TopComb.JoinStages.midPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midPart

/--
info: 'TopComb.JoinStages.lowPart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.lowPart_le

/--
info: 'TopComb.JoinStages.highPart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highPart_le

/--
info: 'TopComb.JoinStages.midPart_le_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midPart_le_low

/--
info: 'TopComb.JoinStages.midPart_le_high' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midPart_le_high

/--
info: 'TopComb.JoinStages.stage_le_lowPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stage_le_lowPart

/--
info: 'TopComb.JoinStages.partialSum_add_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_add_last

/--
info: 'TopComb.JoinStages.partialSum_pos_of_mem_lowPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_pos_of_mem_lowPart

/--
info: 'TopComb.JoinStages.vertexWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.vertexWeight

/--
info: 'TopComb.JoinStages.hasSum_vertexWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.hasSum_vertexWeight

/--
info: 'TopComb.JoinStages.vertexWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.vertexWeight_nonneg

/--
info: 'TopComb.JoinStages.toVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.toVertex

/--
info: 'TopComb.JoinStages.vertexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.vertexPoint

/--
info: 'TopComb.JoinStages.continuous_vertexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.continuous_vertexPoint

/--
info: 'TopComb.JoinStages.weight_vertexPoint_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.weight_vertexPoint_self

/--
info: 'TopComb.JoinStages.vertexPoint_mem_highPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.vertexPoint_mem_highPart

/--
info: 'TopComb.JoinStages.vertexPoint_mem_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.vertexPoint_mem_stage

/--
info: 'TopComb.JoinStages.halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint

/--
info: 'TopComb.JoinStages.halfPoint_weight_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint_weight_last

/--
info: 'TopComb.JoinStages.halfPoint_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint_weight

/--
info: 'TopComb.JoinStages.halfPoint_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint_mem

/--
info: 'TopComb.JoinStages.partialSum_halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_halfPoint

/--
info: 'TopComb.JoinStages.halfPoint_label_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint_label_last

/--
info: 'TopComb.JoinStages.halfPoint_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.halfPoint_label

/--
info: 'TopComb.JoinStages.continuous_halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.continuous_halfPoint

/--
info: 'TopComb.JoinStages.toHalf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.toHalf

/--
info: 'TopComb.JoinStages.continuous_labelOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.continuous_labelOf

/--
info: 'TopComb.JoinStages.byLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.byLabel

/--
info: 'TopComb.JoinStages.byLabel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.byLabel_mk

/--
info: 'TopComb.JoinStages.highProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highProj

/--
info: 'TopComb.JoinStages.highSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highSection

/--
info: 'TopComb.JoinStages.highProj_comp_highSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highProj_comp_highSection

/--
info: 'TopComb.JoinStages.highSection_comp_highProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highSection_comp_highProj

/--
info: 'TopComb.JoinStages.bijective_highProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_highProj

/--
info: 'TopComb.JoinStages.midNormal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midNormal

/--
info: 'TopComb.JoinStages.midProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midProj

/--
info: 'TopComb.JoinStages.midProj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midProj_mk

/--
info: 'TopComb.JoinStages.midSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midSection

/--
info: 'TopComb.JoinStages.normal_halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.normal_halfPoint

/--
info: 'TopComb.JoinStages.midProj_comp_midSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midProj_comp_midSection

/--
info: 'TopComb.JoinStages.midSection_comp_midProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.midSection_comp_midProj

/--
info: 'TopComb.JoinStages.bijective_midProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_midProj

/--
info: 'TopComb.JoinStages.highProj_comp_inclOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.highProj_comp_inclOrbits

/--
info: 'TopComb.JoinStages.orbitWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.orbitWeight

/--
info: 'TopComb.JoinStages.coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.coordinate

/--
info: 'TopComb.JoinStages.stageSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stageSplitting

/--
info: 'TopComb.JoinStages.bijective_stage_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_stage_low

/--
info: 'TopComb.JoinStages.inclOrbits_low_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.inclOrbits_low_comp

/--
info: 'TopComb.JoinStages.injective_map_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.injective_map_snd

/--
info: 'TopComb.JoinStages.injective_stage_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.injective_stage_succ

/--
info: 'TopComb.JoinStages.surjective_stage_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.surjective_stage_succ

/--
info: 'TopComb.JoinStages.FreeProduct' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.FreeProduct

/--
info: 'TopComb.JoinStages.freeIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.freeIncl

/--
info: 'TopComb.JoinStages.freeProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.freeProj

/--
info: 'TopComb.JoinStages.freeIncl_comp_freeProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.freeIncl_comp_freeProj

/--
info: 'TopComb.JoinStages.injective_map_freeIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.injective_map_freeIncl

/--
info: 'TopComb.JoinStages.freeSnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.freeSnd

/--
info: 'TopComb.JoinStages.freeHalf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.freeHalf

/--
info: 'TopComb.JoinStages.surjective_map_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.surjective_map_snd

/--
info: 'TopComb.JoinStages.bijective_stage_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_stage_succ

/--
info: 'TopComb.JoinStages.openStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.openStage

/--
info: 'TopComb.JoinStages.partialSum_pos_of_mem_openStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.partialSum_pos_of_mem_openStage

/--
info: 'TopComb.JoinStages.stage_le_openStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stage_le_openStage

/--
info: 'TopComb.JoinStages.lt_partialSum_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.lt_partialSum_succ

/--
info: 'TopComb.JoinStages.openStage_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.openStage_mono

/--
info: 'TopComb.JoinStages.bijective_stage_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_stage_open

/--
info: 'TopComb.JoinStages.bijective_openStage_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_openStage_succ

/--
info: 'TopComb.JoinStages.borelExhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.borelExhaustion

/--
info: 'TopComb.JoinStages.stageIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.stageIncl

/--
info: 'TopComb.JoinStages.bijective_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinStages.bijective_stage

/-! ### `BorelTautness` -/

/--
info: 'TopComb.AlexanderSpanier.BorelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.BorelSpace

/--
info: 'TopComb.AlexanderSpanier.borelInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.borelInduced

/--
info: 'TopComb.AlexanderSpanier.BorelCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.BorelCohomology

/--
info: 'TopComb.AlexanderSpanier.borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.borelMap

/--
info: 'TopComb.AlexanderSpanier.borelMap_borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.borelMap_borelMap

/--
info: 'TopComb.AlexanderSpanier.subsetIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.subsetIncl

/--
info: 'TopComb.AlexanderSpanier.IsTaut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsTaut

/--
info: 'TopComb.AlexanderSpanier.stageInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.stageInduced

/--
info: 'TopComb.AlexanderSpanier.stageInduced_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.stageInduced_mk

/--
info: 'TopComb.AlexanderSpanier.stageInduced_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.stageInduced_comp

/--
info: 'TopComb.AlexanderSpanier.stageIncl_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.stageIncl_natural

/--
info: 'TopComb.AlexanderSpanier.map_stageIncl_borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.map_stageIncl_borelMap

/--
info: 'TopComb.AlexanderSpanier.coeIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coeIncl

/--
info: 'TopComb.AlexanderSpanier.mk_mem_range_stageInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.mk_mem_range_stageInduced

/--
info: 'TopComb.AlexanderSpanier.isEmbedding_stageInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isEmbedding_stageInduced

/--
info: 'TopComb.AlexanderSpanier.isOpenEmbedding_stageInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isOpenEmbedding_stageInduced

/--
info: 'TopComb.AlexanderSpanier.exists_tube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_tube

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_hasSmallRetractions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_hasSmallRetractions

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_isCompact

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_isClosed

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_forall_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_forall_paracompact

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_metrizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_metrizable

/--
info: 'TopComb.AlexanderSpanier.isTaut_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isTaut_of_retraction

/-! ### `RelativeTautness` -/

/--
info: 'TopComb.AlexanderSpanier.VanishesNear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesNear

/--
info: 'TopComb.AlexanderSpanier.VanishesNear.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesNear.add

/--
info: 'TopComb.AlexanderSpanier.VanishesNear.coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesNear.coboundary

/--
info: 'TopComb.AlexanderSpanier.relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relCocycles

/--
info: 'TopComb.AlexanderSpanier.IsRelCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsRelCoboundary

/--
info: 'TopComb.AlexanderSpanier.relCoboundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relCoboundaries

/--
info: 'TopComb.AlexanderSpanier.RelCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.RelCohomology

/--
info: 'TopComb.AlexanderSpanier.relCls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relCls

/--
info: 'TopComb.AlexanderSpanier.exists_relCls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.exists_relCls

/--
info: 'TopComb.AlexanderSpanier.relCls_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relCls_eq_iff

/--
info: 'TopComb.AlexanderSpanier.relCls_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relCls_eq_zero_iff

/--
info: 'TopComb.AlexanderSpanier.VanishesNear.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.VanishesNear.comp

/--
info: 'TopComb.AlexanderSpanier.relMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relMap

/--
info: 'TopComb.AlexanderSpanier.relMap_relCls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relMap_relCls

/--
info: 'TopComb.AlexanderSpanier.RelBorelCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.RelBorelCohomology

/--
info: 'TopComb.AlexanderSpanier.borelInduced_coeIncl_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.borelInduced_coeIncl_comp

/--
info: 'TopComb.AlexanderSpanier.borelInduced_subsetIncl_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.borelInduced_subsetIncl_comp

/--
info: 'TopComb.AlexanderSpanier.relBorelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.relBorelMap

/--
info: 'TopComb.AlexanderSpanier.isOpenEmbedding_borelInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isOpenEmbedding_borelInduced

/--
info: 'TopComb.AlexanderSpanier.IsTaut.exists_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsTaut.exists_relative

/--
info: 'TopComb.AlexanderSpanier.IsTaut.relative_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsTaut.relative_eq_zero

/--
info: 'TopComb.AlexanderSpanier.IsRelTaut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsRelTaut

/--
info: 'TopComb.AlexanderSpanier.IsTaut.isRelTaut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.IsTaut.isRelTaut
