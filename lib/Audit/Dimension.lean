import TopComb.Dimension.Dold
import TopComb.Dimension.PaperLib

/-! # Axiom audit of the library: covering dimension and free actions

Prints the Čech–Lebesgue covering dimension `TopComb.CoveringDimLE`, the shrinking lemmas for it,
the bound `g_G(Y) ≤ dim Y + 1` for the genus of a free action of a finite group on a paracompact
Hausdorff space and its consequences `ind_G Y ≤ dim Y`, `ind Y ≤ dim Y` and Dold's theorem for
paracompact spaces (J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 6.2.6 and the footnotes on
pp. 96 and 151), with the equivalence of `TopComb.CoveringDimLE` and the vendored PaperLib
`HasCoveringDimLE` (`Dimension/PaperLib.lean`), and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Dimension.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

#check TopComb.CoveringDimLE

-- The covering dimension bound for any finite index type (Dimension/Covering.lean).
#check TopComb.CoveringDimLE.exists_refinement

/-- info: 'TopComb.CoveringDimLE.exists_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringDimLE.exists_refinement

-- Monotonicity in `n` (Dimension/Covering.lean).
#check TopComb.CoveringDimLE.mono

/-- info: 'TopComb.CoveringDimLE.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringDimLE.mono

-- Discrete spaces have covering dimension `0` (Dimension/Covering.lean).
#check TopComb.coveringDimLE_zero_of_discreteTopology

/-- info: 'TopComb.coveringDimLE_zero_of_discreteTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDimLE_zero_of_discreteTopology

-- The relative shrinking step for covering dimension (Dimension/Covering.lean).
#check TopComb.CoveringDimLE.exists_shrinking_on

/-- info: 'TopComb.CoveringDimLE.exists_shrinking_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringDimLE.exists_shrinking_on

-- Shrinking along a locally finite cover, transfinite recursion (Dimension/Iteration.lean).
#check TopComb.exists_shrinking_of_locallyFinite_steps

/-- info: 'TopComb.exists_shrinking_of_locallyFinite_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_shrinking_of_locallyFinite_steps

-- The invariant shrinking step on a closed slice (Dimension/FreeAction.lean).
#check TopComb.GroupGenus.exists_invariant_step

/-- info: 'TopComb.GroupGenus.exists_invariant_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.exists_invariant_step

-- Colouring an invariant cover of order `n + 1` (Dimension/FreeActionGenus.lean).
#check TopComb.GroupGenus.genusLE_of_invariant_cover

/-- info: 'TopComb.GroupGenus.genusLE_of_invariant_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_of_invariant_cover

-- `n + 1` open slices for a free paracompact space with `dim ≤ n` (Dimension/FreeActionGenus.lean).
#check TopComb.GroupGenus.genusLE_succ_of_coveringDimLE

/-- info: 'TopComb.GroupGenus.genusLE_succ_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_succ_of_coveringDimLE

-- `ind_G Y ≤ dim Y` (Dimension/Dold.lean).
#check TopComb.GIndex.gIndex_le_of_coveringDimLE

/-- info: 'TopComb.GIndex.gIndex_le_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_le_of_coveringDimLE

-- `ind Y ≤ dim Y` for free `ℤ₂`-spaces (Dimension/Dold.lean).
#check TopComb.Z2.ind_le_of_coveringDimLE

/-- info: 'TopComb.Z2.ind_le_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_le_of_coveringDimLE

-- Dold's theorem for paracompact spaces (Dimension/Dold.lean).
#check TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE

/-- info: 'TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE

-- The library form and the vendored PaperLib form of covering dimension agree
-- (Dimension/PaperLib.lean).
#check TopComb.coveringDimLE_iff_hasCoveringDimLE

/-- info: 'TopComb.coveringDimLE_iff_hasCoveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDimLE_iff_hasCoveringDimLE
