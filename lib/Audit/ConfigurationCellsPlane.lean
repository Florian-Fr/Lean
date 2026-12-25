module

import TopComb.ConfigurationCells.PlaneBetti

/-! # Axiom audit of the library: upper bounds for the Betti numbers of configurations in the plane

The incidence numbers of the cells of the space of unordered configurations (`exists_ray`,
`exists_dualClass`), the removal of pairs of cells (`CellPairing.finrank_unordered_le`), and the
bound for the plane by the numbers of multisets of powers of `2` (`finrank_plane_le`). The examples
at the end evaluate incidence numbers for two, three and four points.
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationCellsPlane.lean`. -/

#check TopComb.ConfigurationCells.lt_of_gaps_eq_smul
/-- info: 'TopComb.ConfigurationCells.lt_of_gaps_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.lt_of_gaps_eq_smul
#check TopComb.ConfigurationCells.mem_cell_comp_iff
/-- info: 'TopComb.ConfigurationCells.mem_cell_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.mem_cell_comp_iff
#check TopComb.ConfigurationCells.exists_ray
/-- info: 'TopComb.ConfigurationCells.exists_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_ray
#check TopComb.ConfigurationCells.pull_connecting
/-- info: 'TopComb.ConfigurationCells.pull_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_connecting
#check TopComb.ConfigurationCells.isConstant_of_connecting_eq_zero
/-- info: 'TopComb.ConfigurationCells.isConstant_of_connecting_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.isConstant_of_connecting_eq_zero
#check TopComb.ConfigurationCells.exists_not_isConstant_sphere
/-- info: 'TopComb.ConfigurationCells.exists_not_isConstant_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_not_isConstant_sphere
#check TopComb.ConfigurationCells.exists_transfer
/-- info: 'TopComb.ConfigurationCells.exists_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_transfer
#check TopComb.ConfigurationCells.isQuotientCoveringMap_restrictPreimage
/-- info: 'TopComb.ConfigurationCells.isQuotientCoveringMap_restrictPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.isQuotientCoveringMap_restrictPreimage
#check TopComb.ConfigurationCells.isOpen_notMem_cell
/-- info: 'TopComb.ConfigurationCells.isOpen_notMem_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.isOpen_notMem_cell
#check TopComb.ConfigurationCells.exists_dualClass
/-- info: 'TopComb.ConfigurationCells.exists_dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_dualClass
#check TopComb.ConfigurationCells.exists_res_eq
/-- info: 'TopComb.ConfigurationCells.exists_res_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_res_eq
#check TopComb.ConfigurationCells.finrank_union_of_res_ne_zero
/-- info: 'TopComb.ConfigurationCells.finrank_union_of_res_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_union_of_res_ne_zero
#check TopComb.ConfigurationCells.CellBound.of_isLink_of_res_ne_zero
/-- info: 'TopComb.ConfigurationCells.CellBound.of_isLink_of_res_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellBound.of_isLink_of_res_ne_zero
#check TopComb.ConfigurationCells.exists_extension
/-- info: 'TopComb.ConfigurationCells.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_extension
#check TopComb.ConfigurationCells.CellPairing.cellBound
/-- info: 'TopComb.ConfigurationCells.CellPairing.cellBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.cellBound
#check TopComb.ConfigurationCells.CellPairing.finrank_unordered_le
/-- info: 'TopComb.ConfigurationCells.CellPairing.finrank_unordered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.finrank_unordered_le
#check TopComb.ConfigurationCells.isGood_or_wordPair
/-- info: 'TopComb.ConfigurationCells.isGood_or_wordPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.isGood_or_wordPair
#check TopComb.ConfigurationCells.WordPair.left_unique
/-- info: 'TopComb.ConfigurationCells.WordPair.left_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.WordPair.left_unique
#check TopComb.ConfigurationCells.WordPair.right_unique
/-- info: 'TopComb.ConfigurationCells.WordPair.right_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.WordPair.right_unique
#check TopComb.ConfigurationCells.WordPair.not_wordPair
/-- info: 'TopComb.ConfigurationCells.WordPair.not_wordPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.WordPair.not_wordPair
#check TopComb.ConfigurationCells.WordPair.le_of_oddMerge
/-- info: 'TopComb.ConfigurationCells.WordPair.le_of_oddMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.WordPair.le_of_oddMerge
#check TopComb.ConfigurationCells.odd_choose_two_pow
/-- info: 'TopComb.ConfigurationCells.odd_choose_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.odd_choose_two_pow
#check TopComb.ConfigurationCells.columnWord_injective
/-- info: 'TopComb.ConfigurationCells.columnWord_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.columnWord_injective
#check TopComb.ConfigurationCells.exists_columnWord_eq
/-- info: 'TopComb.ConfigurationCells.exists_columnWord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_columnWord_eq
#check TopComb.ConfigurationCells.exists_columnWord_update
/-- info: 'TopComb.ConfigurationCells.exists_columnWord_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_columnWord_update
#check TopComb.ConfigurationCells.mem_rayPerms_update
/-- info: 'TopComb.ConfigurationCells.mem_rayPerms_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.mem_rayPerms_update
#check TopComb.ConfigurationCells.card_rayPerms_update
/-- info: 'TopComb.ConfigurationCells.card_rayPerms_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.card_rayPerms_update
#check TopComb.ConfigurationCells.odd_card_rayPerms_iff
/-- info: 'TopComb.ConfigurationCells.odd_card_rayPerms_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.odd_card_rayPerms_iff
#check TopComb.ConfigurationCells.isGood_of_mem_unmatched
/-- info: 'TopComb.ConfigurationCells.isGood_of_mem_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.isGood_of_mem_unmatched
#check TopComb.ConfigurationCells.card_binaryPartitions
/-- info: 'TopComb.ConfigurationCells.card_binaryPartitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.card_binaryPartitions
#check TopComb.ConfigurationCells.finite_plane
/-- info: 'TopComb.ConfigurationCells.finite_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finite_plane
#check TopComb.ConfigurationCells.finrank_plane_le
/-- info: 'TopComb.ConfigurationCells.finrank_plane_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_plane_le

open TopComb.ConfigurationCells

/-- Two points: the two cells have the incidence number `2`. -/
example : (rayPerms (![0] : Fin 1 → Fin 2) ![1]).card = 2 := by
  rw [show (![1] : Fin 1 → Fin 2) = Function.update ![0] 0 1 by decide, card_rayPerms_update rfl]
  decide

/-- The columns of sizes `1, 2` and the column of size `3` have the incidence number `3`. -/
example : (rayPerms (![0, 1] : Fin 2 → Fin 2) ![1, 1]).card = 3 := by
  rw [show (![1, 1] : Fin 2 → Fin 2) = Function.update ![0, 1] 0 1 by decide,
    card_rayPerms_update rfl]
  decide

/-- The columns of sizes `1, 3` and the column of size `4` have the incidence number `4`. -/
example : (rayPerms (![0, 1, 1] : Fin 3 → Fin 2) ![1, 1, 1]).card = 4 := by
  rw [show (![1, 1, 1] : Fin 3 → Fin 2) = Function.update ![0, 1, 1] 0 1 by decide,
    card_rayPerms_update rfl]
  decide
