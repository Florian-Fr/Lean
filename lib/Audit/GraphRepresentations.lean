import TopComb.Combinatorics.GraphRepresentations
import TopComb.Index.CrossIndexBounds

/-! # Axiom audit of the library: lower bounds on the dimension of graph representations

Source: M. Alishahi, F. Meunier, *Topological bounds for graph representations over any field*,
arXiv:1909.06823. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/GraphRepresentations.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1, the complete bipartite subgraph.
#check TopComb.GraphRepresentations.IsIndependentRep.exists_complete_bipartite

/-- info: 'TopComb.GraphRepresentations.IsIndependentRep.exists_complete_bipartite' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.IsIndependentRep.exists_complete_bipartite

-- Theorem 1, the bound on the rank.
#check TopComb.GraphRepresentations.IsIndependentRep.half_crossIndex_add_two_le_rank

/-- info: 'TopComb.GraphRepresentations.IsIndependentRep.half_crossIndex_add_two_le_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.IsIndependentRep.half_crossIndex_add_two_le_rank

-- Theorem 1, the bound on the rank with integer parts.
#check TopComb.GraphRepresentations.IsIndependentRep.crossLevels_le_eRank

/-- info: 'TopComb.GraphRepresentations.IsIndependentRep.crossLevels_le_eRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.IsIndependentRep.crossLevels_le_eRank

-- Corollary 2.
#check TopComb.GraphRepresentations.crossIndex_add_two_le_orthogonalityDim

/-- info: 'TopComb.GraphRepresentations.crossIndex_add_two_le_orthogonalityDim' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.crossIndex_add_two_le_orthogonalityDim

-- Corollary 3.
#check TopComb.GraphRepresentations.half_crossIndex_add_two_le_minrank_compl

/-- info: 'TopComb.GraphRepresentations.half_crossIndex_add_two_le_minrank_compl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.half_crossIndex_add_two_le_minrank_compl

-- Lemma 4.
#check TopComb.CrossIndex.exists_alternating_chain

/-- info: 'TopComb.CrossIndex.exists_alternating_chain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndex.exists_alternating_chain

-- Lemma 5.
#check TopComb.GraphRepresentations.minrank_compl_eq

/-- info: 'TopComb.GraphRepresentations.minrank_compl_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.minrank_compl_eq

-- The cross-index is attained.
#check TopComb.CrossIndex.hasLevelMap_crossLevels

/-- info: 'TopComb.CrossIndex.hasLevelMap_crossLevels' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndex.hasLevelMap_crossLevels

-- The bound for the chromatic number.
#check TopComb.GraphRepresentations.crossIndex_add_two_le_of_colorable

/-- info: 'TopComb.GraphRepresentations.crossIndex_add_two_le_of_colorable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphRepresentations.crossIndex_add_two_le_of_colorable

-- Section 2, the comparison with the colorability defect.
#check TopComb.CrossIndex.colorabilityDefect_le_crossIndex

/-- info: 'TopComb.CrossIndex.colorabilityDefect_le_crossIndex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndex.colorabilityDefect_le_crossIndex

-- Section 2, the comparison with Bárány's bound.
#check TopComb.CrossIndex.le_crossIndex_of_hemispheres

/-- info: 'TopComb.CrossIndex.le_crossIndex_of_hemispheres' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndex.le_crossIndex_of_hemispheres

-- Section 2, the comparison with the topological index.
#check TopComb.CrossIndex.indexLE_crossLevels

/-- info: 'TopComb.CrossIndex.indexLE_crossLevels' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndex.indexLE_crossLevels
