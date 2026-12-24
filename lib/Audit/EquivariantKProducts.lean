module

import TopComb.KTheory.EquivariantProducts.BottUnit
import TopComb.KTheory.EquivariantProducts.CircleBundles
import TopComb.KTheory.EquivariantProducts.CoordinateSigns
import TopComb.KTheory.EquivariantProducts.DegreeProducts
import TopComb.KTheory.EquivariantProducts.DisjointTransfer
import TopComb.KTheory.EquivariantProducts.GradedLocalization
import TopComb.KTheory.EquivariantProducts.GradedRing
import TopComb.KTheory.EquivariantProducts.GradedSplitting
import TopComb.KTheory.EquivariantProducts.IntegralProducts
import TopComb.KTheory.EquivariantProducts.InternalProducts
import TopComb.KTheory.EquivariantProducts.PairProducts
import TopComb.KTheory.EquivariantProducts.PeriodicSum
import TopComb.KTheory.EquivariantProducts.PointRing
import TopComb.KTheory.EquivariantProducts.ProductBoundary
import TopComb.KTheory.EquivariantProducts.ProductPeriodicity
import TopComb.KTheory.EquivariantProducts.ReducedProduct
import TopComb.KTheory.EquivariantProducts.SmashQuotient
import TopComb.KTheory.EquivariantProducts.StableTransfer

/-! # Axiom audit of the products in equivariant K-theory

The files in `TopComb/KTheory/EquivariantProducts`: the products of the groups `K_G^m(X, A)` and
their compatibility with periodicity, Thom isomorphisms and connecting homomorphisms, the graded
ring `K_G^*(X)`, its value for the point, the splitting of its localizations, and the comparison of
the stable transfer with the transfer of bundles. Each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

/--
info: 'TopComb.PointedGSpace.smashHom_smk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashHom_smk

/--
info: 'TopComb.PointedGSpace.smash_morphism_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smash_morphism_ext

/--
info: 'TopComb.PointedGSpace.smashHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashHom_comp

/--
info: 'TopComb.PointedGSpace.smashHom_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashHom_id

/--
info: 'TopComb.PointedGSpace.smashHom_constHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashHom_constHom

/--
info: 'TopComb.PointedGSpace.smk_eq_pt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smk_eq_pt_iff

/--
info: 'TopComb.PointedGSpace.smk_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smk_eq_iff

/--
info: 'TopComb.PointedGSpace.smk_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smk_surjective

/--
info: 'TopComb.PointedGSpace.swapHom_smk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.swapHom_smk

/--
info: 'TopComb.PointedGSpace.swapHom_comp_swapHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.swapHom_comp_swapHom

/--
info: 'TopComb.PointedGSpace.IsCompactT2.smash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCompactT2.smash

/--
info: 'TopComb.PointedGSpace.smashHom_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashHom_injective

/--
info: 'TopComb.PointedGSpace.isClosedEmbedding_smash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isClosedEmbedding_smash

/--
info: 'TopComb.PointedGSpace.isCollapse_smash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isCollapse_smash

/--
info: 'TopComb.smashHom_id_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashHom_id_comp

/--
info: 'TopComb.RetractWedge.smashLeft'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractWedge.smashLeft

/--
info: 'TopComb.SmashQuotient.isCompactT2_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashQuotient.isCompactT2_lift

/--
info: 'TopComb.SmashQuotient.isCompactT2_prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashQuotient.isCompactT2_prod

/--
info: 'TopComb.SmashQuotient.isClosed_wedgeSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashQuotient.isClosed_wedgeSet

/--
info: 'TopComb.SmashQuotient.isCompactT2_wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashQuotient.isCompactT2_wedge

/--
info: 'TopComb.SmashQuotient.retractWedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashQuotient.retractWedge

/--
info: 'TopComb.continuous_smashQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_smashQuot

/--
info: 'TopComb.pull_smashQuot_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_smashQuot_injective

/--
info: 'TopComb.exists_pull_smashQuot_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pull_smashQuot_eq

/--
info: 'TopComb.continuous_smashQuot₃'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_smashQuot₃

/--
info: 'TopComb.pull_smashQuot₃_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_smashQuot₃_injective

/--
info: 'TopComb.continuous_fstHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fstHom

/--
info: 'TopComb.continuous_sndHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sndHom

/--
info: 'TopComb.prodK_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodK_apply

/--
info: 'TopComb.pull_prodK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_prodK

/--
info: 'TopComb.exists_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smashK

/--
info: 'TopComb.pull_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_smashK

/--
info: 'TopComb.smashK_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashK_eq_iff

/--
info: 'TopComb.pull_smashK_diag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_smashK_diag

/--
info: 'TopComb.reducedKMap_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_smashK

/--
info: 'TopComb.reducedKMap_swapHom_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_swapHom_smashK

/--
info: 'TopComb.assocHom_smk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.assocHom_smk

/--
info: 'TopComb.reducedKMap_assocHom_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_assocHom_smashK

/--
info: 'TopComb.isCompactT2_repSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_repSphere

/--
info: 'TopComb.isCompactT2_complexSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_complexSphere

/--
info: 'TopComb.isCompactT2_trivialSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_trivialSphere

/--
info: 'TopComb.continuous_planeToSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeToSphere

/--
info: 'TopComb.coe_planeBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_planeBottK

/--
info: 'TopComb.bottEquiv_eq_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottEquiv_eq_smashK

/--
info: 'TopComb.complexThom_eq_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexThom_eq_smashK

/--
info: 'TopComb.reducedKMap_injective_of_isIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_injective_of_isIso

/--
info: 'TopComb.reducedKMap_twist_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_twist_line

/--
info: 'TopComb.permSphere_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permSphere_one

/--
info: 'TopComb.permSphere_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permSphere_mul

/--
info: 'TopComb.permAction_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permAction_apply

/--
info: 'TopComb.permAction_mul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permAction_mul_apply

/--
info: 'TopComb.joinCoord_swap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCoord_swap

/--
info: 'TopComb.permAction_swap_zero_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permAction_swap_zero_one

/--
info: 'TopComb.reducedKMap_permSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_permSphere

/--
info: 'TopComb.exists_eq_sphereAdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_sphereAdd

/--
info: 'TopComb.suspension_sum_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspension_sum_ext

/--
info: 'TopComb.shuffleHom_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleHom_mk

/--
info: 'TopComb.suspension_smash_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspension_smash_ext

/--
info: 'TopComb.shuffleHom_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleHom_naturality

/--
info: 'TopComb.degreeMul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_apply

/--
info: 'TopComb.reducedKMap_degreeMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_degreeMul

/--
info: 'TopComb.reducedKMap_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_congr

/--
info: 'TopComb.degreeMul_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_assoc

/--
info: 'TopComb.val_finRotate_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_finRotate_pow

/--
info: 'TopComb.permLin_joinCoord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permLin_joinCoord

/--
info: 'TopComb.sign_finRotate_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sign_finRotate_pow

/--
info: 'TopComb.degreeMul_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_comm

/--
info: 'TopComb.degreeMul_eq_swap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_eq_swap

/--
info: 'TopComb.linearEquiv_map_zsmul'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearEquiv_map_zsmul

/--
info: 'TopComb.smashHom_shuffleHom_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashHom_shuffleHom_mk

/--
info: 'TopComb.planeSuspensionK_pointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK_pointedBott

/--
info: 'TopComb.pointedBott_degreeMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBott_degreeMul_left

/--
info: 'TopComb.pointedBott_degreeMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBott_degreeMul_right

/--
info: 'TopComb.repTwist_complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repTwist_complexDegreeThom

/--
info: 'TopComb.repTwist_comp_shuffleHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repTwist_comp_shuffleHom

/--
info: 'TopComb.complexDegreeThom_degreeMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexDegreeThom_degreeMul_left

/--
info: 'TopComb.thomExchange_comp_swapHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thomExchange_comp_swapHom

/--
info: 'TopComb.complexDegreeThom_degreeMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexDegreeThom_degreeMul_right

/--
info: 'TopComb.smashConeSlice_smk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashConeSlice_smk

/--
info: 'TopComb.continuous_smashConeSlice'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_smashConeSlice

/--
info: 'TopComb.smashConeHom_comp_coneToCofibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashConeHom_comp_coneToCofibre

/--
info: 'TopComb.smashConeHom_comp_coneToLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashConeHom_comp_coneToLine

/--
info: 'TopComb.swapHom_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.swapHom_naturality

/--
info: 'TopComb.coe_smashHom_id_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smashHom_id_right

/--
info: 'TopComb.isClosedEmbedding_smash_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_smash_right

/--
info: 'TopComb.isCollapse_smash_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_smash_right

/--
info: 'TopComb.cofibreBoundary_smashK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cofibreBoundary_smashK

/--
info: 'TopComb.pointedBoundary_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBoundary_apply

/--
info: 'TopComb.pointedBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBoundary_natural

/--
info: 'TopComb.trivialSum'_joinCoord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSum'_joinCoord

/--
info: 'TopComb.lineSuspension_comp_shuffleHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension_comp_shuffleHom

/--
info: 'TopComb.lineSuspensionK_degreeMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspensionK_degreeMul

/--
info: 'TopComb.shuffleHom_naturality_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleHom_naturality_right

/--
info: 'TopComb.pointedBoundary_degreeMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBoundary_degreeMul_right

/--
info: 'TopComb.pointedBoundary_degreeMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBoundary_degreeMul_left

/--
info: 'TopComb.planeSuspensionK_pointedBott_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK_pointedBott_eq

/--
info: 'TopComb.pointedBoundary_pointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedBoundary_pointedBott

/--
info: 'TopComb.periodicIncl_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_zero

/--
info: 'TopComb.periodicIncl_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_one

/--
info: 'TopComb.periodicIncl_add_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_add_two

/--
info: 'TopComb.periodicIncl_pointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_pointedBott

/--
info: 'TopComb.periodicIncl_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_injective

/--
info: 'TopComb.range_periodicIncl_add_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_periodicIncl_add_two

/--
info: 'TopComb.range_periodicIncl_mod_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_periodicIncl_mod_two

/--
info: 'TopComb.range_periodicIncl_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_periodicIncl_eq

/--
info: 'TopComb.periodicIncl_bottShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_bottShift

/--
info: 'TopComb.bottShift_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottShift_eq_iff

/--
info: 'TopComb.bottShift_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottShift_self

/--
info: 'TopComb.bottShift_add_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottShift_add_two

/--
info: 'TopComb.eq_periodicIncl_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_periodicIncl_add

/--
info: 'TopComb.periodicK_hom_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicK_hom_ext

/--
info: 'TopComb.periodicKMap_periodicIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_periodicIncl

/--
info: 'TopComb.periodicKMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_comp

/--
info: 'TopComb.periodicBoundary_periodicIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicBoundary_periodicIncl

/--
info: 'TopComb.periodicBoundary_periodicIncl_bott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicBoundary_periodicIncl_bott

/--
info: 'TopComb.periodicMul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_apply

/--
info: 'TopComb.degreeMul_zero_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_zero_left

/--
info: 'TopComb.degreeMul_zero_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeMul_zero_right

/--
info: 'TopComb.periodicMul_zero_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_zero_zero

/--
info: 'TopComb.periodicMul_zero_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_zero_one

/--
info: 'TopComb.periodicMul_one_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_one_zero

/--
info: 'TopComb.periodicMul_one_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_one_one

/--
info: 'TopComb.IsMulIncl.add_two_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMulIncl.add_two_right

/--
info: 'TopComb.IsMulIncl.add_two_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMulIncl.add_two_left

/--
info: 'TopComb.isMulIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMulIncl

/--
info: 'TopComb.periodicMul_periodicIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_periodicIncl

/--
info: 'TopComb.periodicKMap_periodicMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_periodicMul

/--
info: 'TopComb.periodicMul_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_assoc

/--
info: 'TopComb.periodicMul_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicMul_comm

/--
info: 'TopComb.periodicBoundary_periodicMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicBoundary_periodicMul_right

/--
info: 'TopComb.periodicBoundary_periodicMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicBoundary_periodicMul_left

/--
info: 'TopComb.natAbs_add_mod_two'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_add_mod_two

/--
info: 'TopComb.natAbs_add_two_mod_two'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_add_two_mod_two

/--
info: 'TopComb.neg_one_pow_natAbs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_natAbs

/--
info: 'TopComb.neg_one_pow_natAbs_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_natAbs_mul

/--
info: 'TopComb.periodicIncl_integralPointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_integralPointedBott

/--
info: 'TopComb.integralKBott_eq_integralPointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_eq_integralPointedBott

/--
info: 'TopComb.periodicThom_periodicIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicThom_periodicIncl

/--
info: 'TopComb.periodicIncl_integralPointedBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_integralPointedBoundary

/--
info: 'TopComb.integralKBoundary_eq_integralPointedBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_eq_integralPointedBoundary

/--
info: 'TopComb.periodicIncl_integralMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_integralMul

/--
info: 'TopComb.integralMul_natCast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralMul_natCast

/--
info: 'TopComb.reducedKMap_integralMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_integralMul

/--
info: 'TopComb.integralMul_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralMul_assoc

/--
info: 'TopComb.integralMul_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralMul_comm

/--
info: 'TopComb.integralPointedBott_integralMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBott_integralMul_left

/--
info: 'TopComb.integralPointedBott_integralMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBott_integralMul_right

/--
info: 'TopComb.complexDegreeThom_integralMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexDegreeThom_integralMul_left

/--
info: 'TopComb.complexDegreeThom_integralMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexDegreeThom_integralMul_right

/--
info: 'TopComb.integralPointedBoundary_integralMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBoundary_integralMul_right

/--
info: 'TopComb.integralPointedBoundary_integralMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBoundary_integralMul_left

/--
info: 'TopComb.GTopPair.isClosed_pairProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isClosed_pairProd

/--
info: 'TopComb.GTopPair.pairProdMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.pairProdMap_apply

/--
info: 'TopComb.GTopPair.quotSpace_hom_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpace_hom_ext

/--
info: 'TopComb.GTopPair.prodQuot_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodQuot_mk

/--
info: 'TopComb.GTopPair.prodQuot_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodQuot_bijective

/--
info: 'TopComb.GTopPair.isIso_prodQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isIso_prodQuot

/--
info: 'TopComb.GTopPair.prodQuot_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodQuot_naturality

/--
info: 'TopComb.GTopPair.prodQuot_swap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodQuot_swap

/--
info: 'TopComb.GTopPair.prodQuot_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodQuot_assoc

/--
info: 'TopComb.integralKMul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMul_apply

/--
info: 'TopComb.suspensionKMap_comp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionKMap_comp_apply

/--
info: 'TopComb.suspensionKMap_id_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionKMap_id_apply

/--
info: 'TopComb.integralKMap_eq_suspensionKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_eq_suspensionKMap

/--
info: 'TopComb.integralKMap_integralKMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_integralKMul

/--
info: 'TopComb.integralKMul_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMul_assoc

/--
info: 'TopComb.integralKMul_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMul_comm

/--
info: 'TopComb.integralPointedBott_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBott_natural

/--
info: 'TopComb.integralKBott_integralKMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_integralKMul_left

/--
info: 'TopComb.integralKBott_integralKMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_integralKMul_right

/--
info: 'TopComb.periodicBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicBoundary_natural

/--
info: 'TopComb.integralPointedBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPointedBoundary_natural

/--
info: 'TopComb.integralKBoundary_integralKMul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_integralKMul_right

/--
info: 'TopComb.integralKBoundary_integralKMul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_integralKMul_left

/--
info: 'TopComb.GTopPair.diagQuot_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.diagQuot_naturality

/--
info: 'TopComb.GTopPair.diagQuot_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.diagQuot_assoc

/--
info: 'TopComb.GTopPair.diagQuot_swap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.diagQuot_swap

/--
info: 'TopComb.sphereAdd_zero_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereAdd_zero_left

/--
info: 'TopComb.suspension_comp_shuffleHom_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspension_comp_shuffleHom_zero

/--
info: 'TopComb.periodicAct_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicAct_apply

/--
info: 'TopComb.periodicKMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_id

/--
info: 'TopComb.periodicIncl_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_act

/--
info: 'TopComb.periodicAct_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicAct_assoc

/--
info: 'TopComb.periodicKMap_periodicAct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_periodicAct

/--
info: 'TopComb.suspensionKMap_degreeMul_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionKMap_degreeMul_one

/--
info: 'TopComb.pull_suspensionKMap_degreeMul_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_suspensionKMap_degreeMul_zero

/--
info: 'TopComb.pull_const_pointOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_const_pointOne

/--
info: 'TopComb.pointInsert_degreeMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointInsert_degreeMul

/--
info: 'TopComb.degreeZeroEquiv_integralKOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroEquiv_integralKOne

/--
info: 'TopComb.integralKMap_integralKOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_integralKOne

/--
info: 'TopComb.integralKOne_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKOne_eq

/--
info: 'TopComb.periodicCup_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicCup_assoc

/--
info: 'TopComb.periodicKMap_periodicCup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicKMap_periodicCup

/--
info: 'TopComb.periodicCup_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicCup_one

/--
info: 'TopComb.integralKCup_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup_apply

/--
info: 'TopComb.periodicIncl_integralKCup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_integralKCup

/--
info: 'TopComb.integralKCup_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup_assoc

/--
info: 'TopComb.integralKOne_cup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKOne_cup

/--
info: 'TopComb.integralKMap_integralKCup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_integralKCup

/--
info: 'TopComb.integralKBott_cup_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_cup_left

/--
info: 'TopComb.integralKBott_cup_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_cup_right

/--
info: 'TopComb.integralKBoundary_cup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_cup

/--
info: 'TopComb.integralKCup_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup_comm

/--
info: 'TopComb.integralKCup_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup_one

/--
info: 'TopComb.degreeZeroEquiv_cup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroEquiv_cup

/--
info: 'TopComb.gradedK_mk_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_mk_eq

/--
info: 'TopComb.periodicIncl_gradedKMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicIncl_gradedKMul

/--
info: 'TopComb.gradedKOne_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKOne_mul

/--
info: 'TopComb.gradedKMul_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMul_one

/--
info: 'TopComb.gradedKMul_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMul_assoc

/--
info: 'TopComb.gradedK_of_mul_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_of_mul_of

/--
info: 'TopComb.gradedK_one_def'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_one_def

/--
info: 'TopComb.gradedK_of_mul_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_of_mul_of_eq

/--
info: 'TopComb.burnside_smul_gradedK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnside_smul_gradedK

/--
info: 'TopComb.gradedK_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_comm

/--
info: 'TopComb.gradedKMapOf_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMapOf_one

/--
info: 'TopComb.gradedKMapOf_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMapOf_mul

/--
info: 'TopComb.gradedKMap_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMap_of

/--
info: 'TopComb.gradedKMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMap_id

/--
info: 'TopComb.gradedKMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMap_comp

/--
info: 'TopComb.gradedKZeroHom_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKZeroHom_apply

/--
info: 'TopComb.gradedKZeroHom_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKZeroHom_injective

/--
info: 'TopComb.range_gradedKZeroHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_gradedKZeroHom

/--
info: 'TopComb.gradedKModule_of_smul_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKModule_of_smul_of

/--
info: 'TopComb.localizedComponent_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedComponent_mk

/--
info: 'TopComb.localizedProjection_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedProjection_mk

/--
info: 'TopComb.localizedProjection_component'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedProjection_component

/--
info: 'TopComb.localizedProjection_component_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedProjection_component_of_ne

/--
info: 'TopComb.localizedComponent_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedComponent_injective

/--
info: 'TopComb.mk_of_mem_localizedGrading'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_of_mem_localizedGrading

/--
info: 'TopComb.localizedProjection_coe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedProjection_coe

/--
info: 'TopComb.isInternal_localizedGrading'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInternal_localizedGrading

/--
info: 'TopComb.pToMark_mul_of_ring'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pToMark_mul_of_ring

/--
info: 'TopComb.cartanRingEquivOfRing_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cartanRingEquivOfRing_apply

/--
info: 'TopComb.gradedKPairCartanEquiv_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKPairCartanEquiv_mk

/--
info: 'TopComb.gradedKPairCartanEquiv_component'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKPairCartanEquiv_component

/--
info: 'TopComb.gradedKPairCartanEquiv_mem_grading_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKPairCartanEquiv_mem_grading_iff

/--
info: 'TopComb.gradedKCartanEquiv_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv_mk

/--
info: 'TopComb.gradedKCartanEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv_apply

/--
info: 'TopComb.gradedKCartanEquiv_component'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv_component

/--
info: 'TopComb.gradedKCartanEquiv_mem_grading_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv_mem_grading_iff

/--
info: 'TopComb.localizedGradedKMap_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedGradedKMap_mk

/--
info: 'TopComb.gradedKCartanEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv_natural

/--
info: 'TopComb.finite_det_one_add_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_det_one_add_smul_eq_zero

/--
info: 'TopComb.exists_path_det_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_path_det_ne_zero

/--
info: 'TopComb.BurnsideRing.exists_automorphism_path'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_automorphism_path

/--
info: 'TopComb.BurnsideRing.nonempty_iso_trivial_of_interval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_trivial_of_interval

/--
info: 'TopComb.BurnsideRing.eq_zero_of_interval_collapse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_zero_of_interval_collapse

/--
info: 'TopComb.integralKCup_bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup_bottClass

/--
info: 'TopComb.gradedK_of_mul_bott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_of_mul_bott

/--
info: 'TopComb.gradedK_even_commute'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedK_even_commute

/--
info: 'TopComb.gradedKBott_commute'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKBott_commute

/--
info: 'TopComb.val_gradedKBottUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_gradedKBottUnit

/--
info: 'TopComb.inv_gradedKBottUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_gradedKBottUnit

/--
info: 'TopComb.gradedKMap_bott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMap_bott

/--
info: 'TopComb.exists_mul_bott_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mul_bott_zpow

/--
info: 'TopComb.bijective_productBundleK_punit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_productBundleK_punit

/--
info: 'TopComb.pointZeroEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointZeroEquiv_apply

/--
info: 'TopComb.isCollapse_intervalToCircle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_intervalToCircle

/--
info: 'TopComb.subsingleton_degreeK_one_point'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_degreeK_one_point

/--
info: 'TopComb.subsingleton_integralK_point'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_integralK_point

/--
info: 'TopComb.exists_equiv_smul_bott_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_smul_bott_zpow

/--
info: 'TopComb.exists_unique_smul_bott_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unique_smul_bott_zpow

/--
info: 'TopComb.pointLaurentHom_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointLaurentHom_single

/--
info: 'TopComb.pointLaurentHom_T'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointLaurentHom_T

/--
info: 'TopComb.bijective_pointLaurentHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pointLaurentHom

/--
info: 'TopComb.pointLaurentEquiv_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointLaurentEquiv_single

/--
info: 'TopComb.BurnsideRing.pushK_graphClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_graphClass

/--
info: 'TopComb.BurnsideRing.continuous_graphIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_graphIncl

/--
info: 'TopComb.BurnsideRing.continuous_graphComplIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_graphComplIncl

/--
info: 'TopComb.BurnsideRing.isClopenDecomposition_graph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isClopenDecomposition_graph

/--
info: 'TopComb.BurnsideRing.pushK_of_graph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_of_graph

/--
info: 'TopComb.BurnsideRing.pull_pushK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_pushK

/--
info: 'TopComb.BurnsideRing.pull_reduced_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_reduced_eq_zero

/--
info: 'TopComb.BurnsideRing.continuous_wedgeProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_wedgeProj

/--
info: 'TopComb.BurnsideRing.pushK_wedgeProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_wedgeProj

/--
info: 'TopComb.BurnsideRing.exists_wedge_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_wedge_lift

/--
info: 'TopComb.BurnsideRing.pushK_of_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_of_disjoint

/--
info: 'TopComb.EquivariantStable.mul_complexBottK_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.mul_complexBottK_injective

/--
info: 'TopComb.EquivariantStable.pull_complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_complexDegreeThom

/--
info: 'TopComb.EquivariantStable.continuous_setPoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.continuous_setPoint

/--
info: 'TopComb.EquivariantStable.continuous_setFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.continuous_setFamily

/--
info: 'TopComb.EquivariantStable.pull_eq_pushK_of_transferMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_eq_pushK_of_transferMap

/--
info: 'TopComb.EquivariantStable.pull_setPoint_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_setPoint_injective

/--
info: 'TopComb.EquivariantStable.complexDegreeThom_stableTransferK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_stableTransferK

/--
info: 'TopComb.EquivariantStable.pull_transfer_stableK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_transfer_stableK

/--
info: 'TopComb.gradedKCartanEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKCartanEquiv

/--
info: 'TopComb.pointLaurentEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointLaurentEquiv

/--
info: 'TopComb.gradedKModule'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKModule

/--
info: 'TopComb.gradedKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedKMap

/--
info: 'TopComb.localizedGradedRing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedGradedRing

/--
info: 'TopComb.integralKMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMul

/--
info: 'TopComb.integralKCup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCup

/--
info: 'TopComb.EquivariantStable.stableTransferK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableTransferK
