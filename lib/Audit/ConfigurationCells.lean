module

import TopComb.ConfigurationCells.FourPoints

/-! # Axiom audit of the library: cells of the space of unordered configurations

Bounds for the mod-2 cohomology of `F(ℝ^d, n)/𝔖_n` by the cells of the lexicographic order
(`cellBound_unordered`) and for four points of the plane (`cellBound_four`, `finrank_four_le`).
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationCells.lean`. -/

#check TopComb.ConfigurationCells.cellBound_unordered
#check TopComb.ConfigurationCells.finrank_unordered_le
#check TopComb.ConfigurationCells.subsingleton_unordered
/-- info: 'TopComb.ConfigurationCells.cellBound_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.cellBound_unordered
#check TopComb.ConfigurationCells.finrank_four_le
/-- info: 'TopComb.ConfigurationCells.cellBound_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.cellBound_four
