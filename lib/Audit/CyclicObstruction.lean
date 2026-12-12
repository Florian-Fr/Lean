module

import TopComb.Necklace.ColoredCyclic

/-!
# Axiom audit of the library: cyclic obstruction

Run with `lake env lean -DwarningAsError=true Audit/CyclicObstruction.lean` from `lib/`.
From the formalization of Lemma 4.3 of arXiv:1806.02484: subgroup
obstruction cochains, cyclic BMZ evaluations, and the rainbow deleted-join obstruction.
-/

#check TopComb.Obstruction.SubgroupData.exists_generic

/--
info: 'TopComb.Obstruction.SubgroupData.exists_generic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Obstruction.SubgroupData.exists_generic

#check TopComb.Obstruction.SubgroupData.exists_genericApprox

/--
info: 'TopComb.Obstruction.SubgroupData.exists_genericApprox' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Obstruction.SubgroupData.exists_genericApprox

#check TopComb.Obstruction.exists_isGoodHSubgroup

/--
info: 'TopComb.Obstruction.exists_isGoodHSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Obstruction.exists_isGoodHSubgroup

#check TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_isGoodH

/--
info: 'TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_isGoodH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_isGoodH

#check TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_map

/--
info: 'TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Obstruction.isEqCoboundarySubgroup_phi_of_map

#check TopComb.subgroup_card_dvd_sum_of_invariant

/--
info: 'TopComb.subgroup_card_dvd_sum_of_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroup_card_dvd_sum_of_invariant

#check TopComb.subgroup_card_dvd_bmzStarSum

/--
info: 'TopComb.subgroup_card_dvd_bmzStarSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroup_card_dvd_bmzStarSum

#check TopComb.subgroup_order_dvd_bmzEval_cobdry

/--
info: 'TopComb.subgroup_order_dvd_bmzEval_cobdry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroup_order_dvd_bmzEval_cobdry

#check TopComb.square_dvd_bmzEval_cobdry

/--
info: 'TopComb.square_dvd_bmzEval_cobdry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.square_dvd_bmzEval_cobdry

#check TopComb.not_square_dvd_bmz_count

/--
info: 'TopComb.not_square_dvd_bmz_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_square_dvd_bmz_count

#check TopComb.not_isEqCoboundary_bmz_cyclic

/--
info: 'TopComb.not_isEqCoboundary_bmz_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEqCoboundary_bmz_cyclic

#check TopComb.not_exists_subgroupMap_bmz_cyclic

/--
info: 'TopComb.not_exists_subgroupMap_bmz_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_subgroupMap_bmz_cyclic

#check TopComb.not_exists_cyclicMap_bmz

/--
info: 'TopComb.not_exists_cyclicMap_bmz' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_cyclicMap_bmz

#check TopComb.Necklace.exists_cyclicMap_SW_bmz_of_no_zero_rainbowJoin

/--
info: 'TopComb.Necklace.exists_cyclicMap_SW_bmz_of_no_zero_rainbowJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_cyclicMap_SW_bmz_of_no_zero_rainbowJoin

#check TopComb.Necklace.exists_zero_of_cyclicMap_rainbowJoin

/--
info: 'TopComb.Necklace.exists_zero_of_cyclicMap_rainbowJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_zero_of_cyclicMap_rainbowJoin

#check TopComb.Necklace.exists_zero_of_cyclicMap_bmzJoin

/--
info: 'TopComb.Necklace.exists_zero_of_cyclicMap_bmzJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_zero_of_cyclicMap_bmzJoin
