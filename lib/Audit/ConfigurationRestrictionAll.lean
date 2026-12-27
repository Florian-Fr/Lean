module

import TopComb.ConfigurationRestriction.AllDimensions

/-! # Axiom audit of the library: the injectivity theorem for epicycles in all dimensions

For `d = k + 1 ≥ 2` the map given by the Ptolemaic epicycles is injective in mod-2 cohomology
(`pull_orbitSphereEpicycles_injective`). The proof uses the cocycles that vanish on the words that
split (`sum_splitRank_le`) and the critical cells of `ConfigurationCells/EuclideanBetti.lean`.
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationRestrictionAll.lean`. -/

#check @TopComb.ConfigurationCells.CellPairing.eq_zero_of_cocycle
/--
info: 'TopComb.ConfigurationCells.CellPairing.eq_zero_of_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.eq_zero_of_cocycle

#check @TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary
/--
info: 'TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary

#check @TopComb.ConfigurationCells.CellPairing.mem_range_coboundary
/--
info: 'TopComb.ConfigurationCells.CellPairing.mem_range_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.mem_range_coboundary

namespace TopComb.ConfigurationRestriction

#check @TopComb.ConfigurationRestriction.apply_eq_zero_of_shape_eq_append
/--
info: 'TopComb.ConfigurationRestriction.apply_eq_zero_of_shape_eq_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.apply_eq_zero_of_shape_eq_append

#check @TopComb.ConfigurationRestriction.exists_gen_of_critical
/--
info: 'TopComb.ConfigurationRestriction.exists_gen_of_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.exists_gen_of_critical

#check @TopComb.ConfigurationRestriction.indexSym_injective
/--
info: 'TopComb.ConfigurationRestriction.indexSym_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.indexSym_injective

#check @TopComb.ConfigurationRestriction.card_critical_le
/--
info: 'TopComb.ConfigurationRestriction.card_critical_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.card_critical_le

#check @TopComb.ConfigurationRestriction.splitRank_le_card
/--
info: 'TopComb.ConfigurationRestriction.splitRank_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.splitRank_le_card

#check @TopComb.ConfigurationRestriction.sum_splitRank_le
/--
info: 'TopComb.ConfigurationRestriction.sum_splitRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.sum_splitRank_le

#check @TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_injective
/--
info: 'TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_injective

#check @TopComb.ConfigurationRestriction.finrank_ker_halfMap_eq
/--
info: 'TopComb.ConfigurationRestriction.finrank_ker_halfMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.finrank_ker_halfMap_eq

/-! For `d = 3` the kernel of the restriction to pairs of configurations of two points has dimension
three, and for `d = 4` dimension six. -/

open Module TopComb.Height in
example : finrank F (LinearMap.ker (pullLinear (halfMap 2 1 (leftPole 2)))) = 3 :=
  finrank_ker_halfMap_eq (by decide) 1

open Module TopComb.Height in
example : finrank F (LinearMap.ker (pullLinear (halfMap 3 1 (leftPole 3)))) = 6 :=
  finrank_ker_halfMap_eq (by decide) 1

end TopComb.ConfigurationRestriction
