module

import TopComb.WreathSquare.Tower

/-! # Axiom audit of the library: the spaces `(X × X × S^k)/±` and their top classes

Prints the statements on the transfer sequence of a double cover, on the degrees of the mod-2
cohomology of products, on the class `a × a`, and on the space `WreathSquare X k`, the orbit space
of `X × X × S^k` under `(x, y, s) ↦ (y, x, -s)`: the double cover, the maps and fibres, the
vanishing, finiteness and top degree of the cohomology, the theorem `f^k ⌣ u ≠ 0` and the iterated
spaces `WreathTower k m`. Checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquare.lean`. -/

#check TopComb.Height.DoubleCover.pull_transfer
/-- info: 'TopComb.Height.DoubleCover.pull_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pull_transfer

#check TopComb.Height.DoubleCover.exists_pull_eq
/-- info: 'TopComb.Height.DoubleCover.exists_pull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.exists_pull_eq

#check TopComb.Height.DoubleCover.transfer_eq_zero_iff
/-- info: 'TopComb.Height.DoubleCover.transfer_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_eq_zero_iff

#check TopComb.Height.DoubleCover.w₁_cup_eq_zero_iff
/-- info: 'TopComb.Height.DoubleCover.w₁_cup_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.w₁_cup_eq_zero_iff

#check TopComb.Height.DoubleCover.subsingleton_base
/-- info: 'TopComb.Height.DoubleCover.subsingleton_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.subsingleton_base

#check TopComb.Height.DoubleCover.finite_base
/-- info: 'TopComb.Height.DoubleCover.finite_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.finite_base

#check TopComb.Height.DoubleCover.nontrivial_base
/-- info: 'TopComb.Height.DoubleCover.nontrivial_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.nontrivial_base

#check TopComb.Height.DoubleCover.transfer_surjective
/-- info: 'TopComb.Height.DoubleCover.transfer_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_surjective

#check TopComb.Height.subsingleton_prod
/-- info: 'TopComb.Height.subsingleton_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.subsingleton_prod

#check TopComb.Height.finite_prod
/-- info: 'TopComb.Height.finite_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.finite_prod

#check TopComb.Height.finrank_prod
/-- info: 'TopComb.Height.finrank_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.finrank_prod

#check TopComb.Height.finrank_prod_top
/-- info: 'TopComb.Height.finrank_prod_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.finrank_prod_top

#check TopComb.Height.finrank_sphere
/-- info: 'TopComb.Height.finrank_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.finrank_sphere

#check TopComb.Height.cross_ne_zero
/-- info: 'TopComb.Height.cross_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cross_ne_zero

#check TopComb.Height.pull_swap_cross
/-- info: 'TopComb.Height.pull_swap_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pull_swap_cross

#check TopComb.Height.cross_self_ne_add_swap
/-- info: 'TopComb.Height.cross_self_ne_add_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cross_self_ne_add_swap

#check TopComb.WreathSquare.isQuotientCoveringMap_mk
/-- info: 'TopComb.WreathSquare.isQuotientCoveringMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isQuotientCoveringMap_mk

#check TopComb.WreathSquare.isOpenQuotientMap_mk
/-- info: 'TopComb.WreathSquare.isOpenQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isOpenQuotientMap_mk

#check TopComb.WreathSquare.mk_eq_mk_iff
/-- info: 'TopComb.WreathSquare.mk_eq_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mk_eq_mk_iff

#check TopComb.WreathSquare.instCompactSpace
/-- info: 'TopComb.WreathSquare.instCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.instCompactSpace

#check TopComb.WreathSquare.instT2Space
/-- info: 'TopComb.WreathSquare.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.instT2Space

#check TopComb.WreathSquare.hom_ext
/-- info: 'TopComb.WreathSquare.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.hom_ext

#check TopComb.WreathSquare.map_comp
/-- info: 'TopComb.WreathSquare.map_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.map_comp

#check TopComb.WreathSquare.fibre_homotopic
/-- info: 'TopComb.WreathSquare.fibre_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.fibre_homotopic

#check TopComb.WreathSquare.range_fibre
/-- info: 'TopComb.WreathSquare.range_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.range_fibre

#check TopComb.WreathSquare.homeomorphZero
/-- info: 'TopComb.WreathSquare.homeomorphZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homeomorphZero

#check TopComb.WreathSquare.homeomorphProjective
/-- info: 'TopComb.WreathSquare.homeomorphProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homeomorphProjective

#check TopComb.WreathSquare.pull_toProjective
/-- info: 'TopComb.WreathSquare.pull_toProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_toProjective

#check TopComb.WreathSquare.pull_mapOdd_firstClass
/-- info: 'TopComb.WreathSquare.pull_mapOdd_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_mapOdd_firstClass

#check TopComb.WreathSquare.pull_fibre_firstClass
/-- info: 'TopComb.WreathSquare.pull_fibre_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_fibre_firstClass

#check TopComb.WreathSquare.mono_firstClass_eq_zero
/-- info: 'TopComb.WreathSquare.mono_firstClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mono_firstClass_eq_zero

#check TopComb.WreathSquare.subsingleton_cohomology
/-- info: 'TopComb.WreathSquare.subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.subsingleton_cohomology

#check TopComb.WreathSquare.finite_cohomology
/-- info: 'TopComb.WreathSquare.finite_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.finite_cohomology

#check TopComb.WreathSquare.nontrivial_cohomology
/-- info: 'TopComb.WreathSquare.nontrivial_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.nontrivial_cohomology

#check TopComb.WreathSquare.finrank_cohomology_top
/-- info: 'TopComb.WreathSquare.finrank_cohomology_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.finrank_cohomology_top

#check TopComb.WreathSquare.pull_fibre_transfer_toProd
/-- info: 'TopComb.WreathSquare.pull_fibre_transfer_toProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_fibre_transfer_toProd

#check TopComb.WreathSquare.mono_cup_ne_zero
/-- info: 'TopComb.WreathSquare.mono_cup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mono_cup_ne_zero

#check TopComb.WreathSquare.eq_mono_cup_of_ne_zero
/-- info: 'TopComb.WreathSquare.eq_mono_cup_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.eq_mono_cup_of_ne_zero

#check TopComb.WreathTower.instCompactSpace
/-- info: 'TopComb.WreathTower.instCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.instCompactSpace

#check TopComb.WreathTower.instT2Space
/-- info: 'TopComb.WreathTower.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.instT2Space

#check TopComb.WreathTower.instPathConnectedSpace
/-- info: 'TopComb.WreathTower.instPathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.instPathConnectedSpace

#check TopComb.WreathTower.homeomorphOne
/-- info: 'TopComb.WreathTower.homeomorphOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.homeomorphOne

#check TopComb.WreathTower.subsingleton_cohomology
/-- info: 'TopComb.WreathTower.subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.subsingleton_cohomology

#check TopComb.WreathTower.finite_cohomology
/-- info: 'TopComb.WreathTower.finite_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.finite_cohomology

#check TopComb.WreathTower.finrank_cohomology_top
/-- info: 'TopComb.WreathTower.finrank_cohomology_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.finrank_cohomology_top

#check TopComb.WreathTower.topClass_ne_zero
/-- info: 'TopComb.WreathTower.topClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.topClass_ne_zero

#check TopComb.WreathTower.eq_topClass_iff_ne_zero
/-- info: 'TopComb.WreathTower.eq_topClass_iff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_topClass_iff_ne_zero

#check TopComb.WreathTower.mono_cup_eq_topClass
/-- info: 'TopComb.WreathTower.mono_cup_eq_topClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.mono_cup_eq_topClass
