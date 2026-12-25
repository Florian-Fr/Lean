module

import TopComb.ConfigurationCells.EuclideanHomology

/-! # Axiom audit of the library: the mod-2 Betti numbers of unordered configurations in `ℝ^d`

The cells of the space of unordered configurations correspond to trees, and the incidence numbers
are multiplicities in the boundary of a tree (`card_rayPerms`). The pairs of trees (`treePairing`)
and the critical trees give the dimension of `Hⁱ(F(ℝ^{d+1}, n)/𝔖_n; 𝔽₂)` as a number of multisets
of sequences of indices (`finrank_unorderedEuclidean`, `finrank_homology_unorderedEuclidean`). The
examples at the end evaluate this number.
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationCellsDimensions.lean`. -/

#check @TopComb.ConfigurationCells.exists_bind_splits_wordBoundary
/-- info: 'TopComb.ConfigurationCells.exists_bind_splits_wordBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_bind_splits_wordBoundary
#check @TopComb.ConfigurationCells.even_count_splits_self
/-- info: 'TopComb.ConfigurationCells.even_count_splits_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.even_count_splits_self
#check @TopComb.ConfigurationCells.CellTree.nodup_boundary
/-- info: 'TopComb.ConfigurationCells.CellTree.nodup_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellTree.nodup_boundary
#check @TopComb.ConfigurationCells.exists_treeOf_eq
/-- info: 'TopComb.ConfigurationCells.exists_treeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_treeOf_eq
#check @TopComb.ConfigurationCells.eq_of_treeOf_eq
/-- info: 'TopComb.ConfigurationCells.eq_of_treeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.eq_of_treeOf_eq
#check @TopComb.ConfigurationCells.dim_treeOf_add_codim
/-- info: 'TopComb.ConfigurationCells.dim_treeOf_add_codim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.dim_treeOf_add_codim
#check @TopComb.ConfigurationCells.rel_treeOf_iff
/-- info: 'TopComb.ConfigurationCells.rel_treeOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.rel_treeOf_iff
#check @TopComb.ConfigurationCells.mem_rayPerms_iff_mem_boundary
/-- info: 'TopComb.ConfigurationCells.mem_rayPerms_iff_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.mem_rayPerms_iff_mem_boundary
#check @TopComb.ConfigurationCells.card_rayPerms
/-- info: 'TopComb.ConfigurationCells.card_rayPerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.card_rayPerms
#check @TopComb.ConfigurationCells.LetterSystem.decreasing_or_mergePair
/-- info: 'TopComb.ConfigurationCells.LetterSystem.decreasing_or_mergePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.LetterSystem.decreasing_or_mergePair
#check @TopComb.ConfigurationCells.LetterSystem.MergePair.left_unique
/-- info: 'TopComb.ConfigurationCells.LetterSystem.MergePair.left_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.LetterSystem.MergePair.left_unique
#check @TopComb.ConfigurationCells.LetterSystem.MergePair.right_unique
/-- info: 'TopComb.ConfigurationCells.LetterSystem.MergePair.right_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.LetterSystem.MergePair.right_unique
#check @TopComb.ConfigurationCells.LetterSystem.MergePair.lt_of_refines
/-- info: 'TopComb.ConfigurationCells.LetterSystem.MergePair.lt_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.LetterSystem.MergePair.lt_of_refines
#check @TopComb.ConfigurationCells.count_splits
/-- info: 'TopComb.ConfigurationCells.count_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.count_splits
#check @TopComb.ConfigurationCells.odd_count_splits_iff
/-- info: 'TopComb.ConfigurationCells.odd_count_splits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.odd_count_splits_iff
#check @TopComb.ConfigurationCells.multisetLetters
/-- info: 'TopComb.ConfigurationCells.multisetLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.multisetLetters
#check @TopComb.ConfigurationCells.multisetLetters_div_iff
/-- info: 'TopComb.ConfigurationCells.multisetLetters_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.multisetLetters_div_iff
#check @TopComb.ConfigurationCells.incident_cons
/-- info: 'TopComb.ConfigurationCells.incident_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.incident_cons
#check @TopComb.ConfigurationCells.TreePairing.LetterPair.key_lt
/-- info: 'TopComb.ConfigurationCells.TreePairing.LetterPair.key_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.TreePairing.LetterPair.key_lt
#check @TopComb.ConfigurationCells.TreePairing.divides_criticalWord
/-- info: 'TopComb.ConfigurationCells.TreePairing.divides_criticalWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.TreePairing.divides_criticalWord
#check @TopComb.ConfigurationCells.TreePairing.word
/-- info: 'TopComb.ConfigurationCells.TreePairing.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.TreePairing.word
#check @TopComb.ConfigurationCells.CellPairing.eq_zero_of_coboundary
/-- info: 'TopComb.ConfigurationCells.CellPairing.eq_zero_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.eq_zero_of_coboundary
#check @TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary_le
/-- info: 'TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary_le
#check @TopComb.ConfigurationCells.CellPairing.finrank_unordered_eq
/-- info: 'TopComb.ConfigurationCells.CellPairing.finrank_unordered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.CellPairing.finrank_unordered_eq
#check @TopComb.ConfigurationCells.Gen.exponent_mono
/-- info: 'TopComb.ConfigurationCells.Gen.exponent_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.Gen.exponent_mono
#check @TopComb.ConfigurationCells.Gen.equiv
/-- info: 'TopComb.ConfigurationCells.Gen.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.Gen.equiv
#check @TopComb.ConfigurationCells.treePairing
/-- info: 'TopComb.ConfigurationCells.treePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.treePairing
#check @TopComb.ConfigurationCells.length_labels_critical
/-- info: 'TopComb.ConfigurationCells.length_labels_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.length_labels_critical
#check @TopComb.ConfigurationCells.dim_critical
/-- info: 'TopComb.ConfigurationCells.dim_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.dim_critical
#check @TopComb.ConfigurationCells.exists_shape_eq
/-- info: 'TopComb.ConfigurationCells.exists_shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_shape_eq
#check @TopComb.ConfigurationCells.shapePairing
/-- info: 'TopComb.ConfigurationCells.shapePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.shapePairing
#check @TopComb.ConfigurationCells.mem_unmatched_shapePairing
/-- info: 'TopComb.ConfigurationCells.mem_unmatched_shapePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.mem_unmatched_shapePairing
#check @TopComb.ConfigurationCells.finrank_eq_card_unmatched
/-- info: 'TopComb.ConfigurationCells.finrank_eq_card_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_eq_card_unmatched
#check @TopComb.ConfigurationCells.exists_shape_eq_critical_iff
/-- info: 'TopComb.ConfigurationCells.exists_shape_eq_critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_shape_eq_critical_iff
#check @TopComb.ConfigurationCells.nonempty_equiv_unmatched
/-- info: 'TopComb.ConfigurationCells.nonempty_equiv_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.nonempty_equiv_unmatched
#check @TopComb.ConfigurationCells.card_unmatched
/-- info: 'TopComb.ConfigurationCells.card_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.card_unmatched
#check @TopComb.ConfigurationCells.finrank_unorderedEuclidean
/-- info: 'TopComb.ConfigurationCells.finrank_unorderedEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_unorderedEuclidean
#check @TopComb.ConfigurationCells.cohomologyModTwoDualEquiv
/-- info: 'TopComb.ConfigurationCells.cohomologyModTwoDualEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.cohomologyModTwoDualEquiv
#check @TopComb.ConfigurationCells.finite_homology_unorderedEuclidean
/-- info: 'TopComb.ConfigurationCells.finite_homology_unorderedEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finite_homology_unorderedEuclidean
#check @TopComb.ConfigurationCells.finrank_homology_unorderedEuclidean
/-- info: 'TopComb.ConfigurationCells.finrank_homology_unorderedEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_homology_unorderedEuclidean

open Module TopComb.ConfigurationCells
open TopComb.Height (F H)
open TopComb.Geometry (UnorderedEuclidean)

/-- For four points in `ℝ³` the group of degree `6` is not zero: the sequence `2, 2` has the weight
`4` and the degree `2 + 2 · 2`. -/
example : Nontrivial (H (UnorderedEuclidean 3 4) 6) := by
  have : Nonempty (IndexMonomial 2 4 6) := ⟨⟨{⟨[2, 2], by simp⟩}, by simp, by simp [lowerDegree]⟩⟩
  rw [← finrank_pos_iff (R := F), finrank_unorderedEuclidean]
  exact Nat.card_pos

/-- For three points in `ℝ³` the group of degree `2` is not zero: the sequence `2` and the empty
sequence have the weights `2` and `1`, and the degrees `2` and `0`. -/
example : Nontrivial (H (UnorderedEuclidean 3 3) 2) := by
  have : Nonempty (IndexMonomial 2 3 2) :=
    ⟨⟨{⟨[2], by simp⟩, ⟨[], by simp⟩}, by simp, by simp [lowerDegree]⟩⟩
  rw [← finrank_pos_iff (R := F), finrank_unorderedEuclidean]
  exact Nat.card_pos
