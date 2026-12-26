module

import TopComb.MonomialIdeals.Overview

/-! # Axiom audit of the library: monomial ideals and their resolutions

Prints the principal statements of `TopComb/MonomialIdeals` (Betti numbers, the theorems of
Hochster, Eagon and Reiner, Terai, Fröberg, Kalai and Meshulam, cellular resolutions, the
lcm-lattice and the Scarf complex, the equality of Auslander and Buchsbaum) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/MonomialIdeals.lean`. -/

#check TopComb.MonomialIdeals.koszulResolution
/--
info: 'TopComb.MonomialIdeals.koszulResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.koszulResolution

#check TopComb.MonomialIdeals.torEquivKoszulHomology
/--
info: 'TopComb.MonomialIdeals.torEquivKoszulHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.torEquivKoszulHomology

#check TopComb.MonomialIdeals.torEquivKoszulHomologyX
/--
info: 'TopComb.MonomialIdeals.torEquivKoszulHomologyX' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.torEquivKoszulHomologyX

#check TopComb.MonomialIdeals.isInternal_torPiece
/--
info: 'TopComb.MonomialIdeals.isInternal_torPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isInternal_torPiece

#check TopComb.MonomialIdeals.finrank_koszulHomology_eq_sum
/--
info: 'TopComb.MonomialIdeals.finrank_koszulHomology_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.finrank_koszulHomology_eq_sum

#check TopComb.MonomialIdeals.finrank_torResidue
/--
info: 'TopComb.MonomialIdeals.finrank_torResidue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.finrank_torResidue

#check TopComb.MonomialIdeals.bettiNumber
/--
info: 'TopComb.MonomialIdeals.bettiNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber

#check TopComb.MonomialIdeals.gradedBettiNumber
/--
info: 'TopComb.MonomialIdeals.gradedBettiNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.gradedBettiNumber

#check TopComb.MonomialIdeals.bettiNumber_quotPiece_succ
/--
info: 'TopComb.MonomialIdeals.bettiNumber_quotPiece_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_quotPiece_succ

#check TopComb.MonomialIdeals.bettiNumber_idealPiece
/--
info: 'TopComb.MonomialIdeals.bettiNumber_idealPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_idealPiece

#check TopComb.MonomialIdeals.bettiNumber_idealPiece_zero_ne_zero_iff
/--
info: 'TopComb.MonomialIdeals.bettiNumber_idealPiece_zero_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_idealPiece_zero_ne_zero_iff

#check TopComb.MonomialIdeals.bettiNumber_ringQuotPiece_succ
/--
info: 'TopComb.MonomialIdeals.bettiNumber_ringQuotPiece_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_ringQuotPiece_succ

#check TopComb.MonomialIdeals.bettiNumber_faceIdeal
/--
info: 'TopComb.MonomialIdeals.bettiNumber_faceIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_faceIdeal

#check TopComb.MonomialIdeals.bettiNumber_faceRing
/--
info: 'TopComb.MonomialIdeals.bettiNumber_faceRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_faceRing

#check TopComb.MonomialIdeals.bettiNumber_faceRing_eq_zero
/--
info: 'TopComb.MonomialIdeals.bettiNumber_faceRing_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_faceRing_eq_zero

#check TopComb.MonomialIdeals.finrank_tor_faceRing
/--
info: 'TopComb.MonomialIdeals.finrank_tor_faceRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.finrank_tor_faceRing

#check TopComb.MonomialIdeals.regularity_faceRing
/--
info: 'TopComb.MonomialIdeals.regularity_faceRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.regularity_faceRing

#check TopComb.MonomialIdeals.regularity_idealPiece
/--
info: 'TopComb.MonomialIdeals.regularity_idealPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.regularity_idealPiece

#check TopComb.MonomialIdeals.projDim_ringQuotPiece
/--
info: 'TopComb.MonomialIdeals.projDim_ringQuotPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.projDim_ringQuotPiece

#check TopComb.MonomialIdeals.regularity_sup_le
/--
info: 'TopComb.MonomialIdeals.regularity_sup_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.regularity_sup_le

#check TopComb.MonomialIdeals.regularity_inf_le
/--
info: 'TopComb.MonomialIdeals.regularity_inf_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.regularity_inf_le

#check TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff
/--
info: 'TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff

#check TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay
/--
info: 'TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay

#check TopComb.MonomialIdeals.projDim_faceIdeal
/--
info: 'TopComb.MonomialIdeals.projDim_faceIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.projDim_faceIdeal

#check TopComb.MonomialIdeals.projDim_faceRing
/--
info: 'TopComb.MonomialIdeals.projDim_faceRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.projDim_faceRing

#check TopComb.MonomialIdeals.isLeray_one_cliqueFaces_iff
/--
info: 'TopComb.MonomialIdeals.isLeray_one_cliqueFaces_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isLeray_one_cliqueFaces_iff

#check TopComb.MonomialIdeals.hasLinearResolution_edgeIdeal_iff
/--
info: 'TopComb.MonomialIdeals.hasLinearResolution_edgeIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.hasLinearResolution_edgeIdeal_iff

#check TopComb.MonomialIdeals.isRelAcyclic_of_fibers
/--
info: 'TopComb.MonomialIdeals.isRelAcyclic_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isRelAcyclic_of_fibers

#check TopComb.MonomialIdeals.finrank_homologyOfCard_eq_of_fibers
/--
info: 'TopComb.MonomialIdeals.finrank_homologyOfCard_eq_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.finrank_homologyOfCard_eq_of_fibers

#check TopComb.MonomialIdeals.bettiNumber_eq_strictSublevel
/--
info: 'TopComb.MonomialIdeals.bettiNumber_eq_strictSublevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_eq_strictSublevel

#check TopComb.MonomialIdeals.bettiNumber_eq_zero_of_not_lcm
/--
info: 'TopComb.MonomialIdeals.bettiNumber_eq_zero_of_not_lcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_eq_zero_of_not_lcm

#check TopComb.MonomialIdeals.bettiNumber_eq_intervalChains
/--
info: 'TopComb.MonomialIdeals.bettiNumber_eq_intervalChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_eq_intervalChains

#check TopComb.MonomialIdeals.isCellularResolution_iff
/--
info: 'TopComb.MonomialIdeals.isCellularResolution_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isCellularResolution_iff

#check TopComb.MonomialIdeals.cellularResolution
/--
info: 'TopComb.MonomialIdeals.cellularResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.cellularResolution

#check TopComb.MonomialIdeals.taylorResolution
/--
info: 'TopComb.MonomialIdeals.taylorResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.taylorResolution

#check TopComb.MonomialIdeals.bettiNumber_scarfComplex
/--
info: 'TopComb.MonomialIdeals.bettiNumber_scarfComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_scarfComplex

#check TopComb.MonomialIdeals.supportsResolution_scarfComplex
/--
info: 'TopComb.MonomialIdeals.supportsResolution_scarfComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.supportsResolution_scarfComplex

#check TopComb.MonomialIdeals.bettiNumber_eq_zero_of_forall_scarfComplex
/--
info: 'TopComb.MonomialIdeals.bettiNumber_eq_zero_of_forall_scarfComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_eq_zero_of_forall_scarfComplex

#check TopComb.MonomialIdeals.scarfResolution
/--
info: 'TopComb.MonomialIdeals.scarfResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.scarfResolution

#check TopComb.MonomialIdeals.le_projDim_faceRing
/--
info: 'TopComb.MonomialIdeals.le_projDim_faceRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.le_projDim_faceRing

#check TopComb.MonomialIdeals.projDim_faceRing_eq_iff
/--
info: 'TopComb.MonomialIdeals.projDim_faceRing_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.projDim_faceRing_eq_iff

#check TopComb.MonomialIdeals.subsingleton_ext_iff_koszulHomology
/--
info: 'TopComb.MonomialIdeals.subsingleton_ext_iff_koszulHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.subsingleton_ext_iff_koszulHomology

#check TopComb.MonomialIdeals.depth_add_projDim
/--
info: 'TopComb.MonomialIdeals.depth_add_projDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.depth_add_projDim

#check TopComb.MonomialIdeals.depth_quotient_add_projDim
/--
info: 'TopComb.MonomialIdeals.depth_quotient_add_projDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.depth_quotient_add_projDim

#check TopComb.MonomialIdeals.depth_faceRing_eq_iff
/--
info: 'TopComb.MonomialIdeals.depth_faceRing_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.depth_faceRing_eq_iff

#check TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff
/--
info: 'TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff

#check TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff
/--
info: 'TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff

#check TopComb.MonomialIdeals.bettiNumber_projectivePlaneSix_ne_zero_iff
/--
info: 'TopComb.MonomialIdeals.bettiNumber_projectivePlaneSix_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.bettiNumber_projectivePlaneSix_ne_zero_iff
