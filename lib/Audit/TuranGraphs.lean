import TopComb.TuranGraphs.StarsAndHomology

/-! # Axiom audit of the library: The theorem of Mantel and Turán with permutations or domination

These are the results of G. Kalai and E. Nevo, *Turán, involution and shifting*
(arXiv:1802.03648). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/TuranGraphs.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 1.2, for permutations
#check TopComb.TuranGraphs.card_edges_ge_of_perm

/-- info: 'TopComb.TuranGraphs.card_edges_ge_of_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.card_edges_ge_of_perm

-- The version for two graphs
#check TopComb.TuranGraphs.card_edges_ge_of_pairs

/-- info: 'TopComb.TuranGraphs.card_edges_ge_of_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.card_edges_ge_of_pairs

-- Theorem 1.1, the theorem of Mantel and Turán
#check TopComb.TuranGraphs.card_edges_ge_of_triples

/-- info: 'TopComb.TuranGraphs.card_edges_ge_of_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.card_edges_ge_of_triples

-- Theorem 1.3
#check TopComb.TuranGraphs.dominates_thresholdPairs

/-- info: 'TopComb.TuranGraphs.dominates_thresholdPairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.dominates_thresholdPairs

-- Theorem 3.1
#check TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting

/-- info: 'TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting

-- The number of the pairs in `B(n)`
#check TopComb.TuranGraphs.card_thresholdPairs

/-- info: 'TopComb.TuranGraphs.card_thresholdPairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.card_thresholdPairs

-- A dominated family is not larger
#check TopComb.TuranGraphs.Dominates.card_le

/-- info: 'TopComb.TuranGraphs.Dominates.card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.Dominates.card_le

-- A family dominates its subfamilies
#check TopComb.TuranGraphs.dominates_of_subset

/-- info: 'TopComb.TuranGraphs.dominates_of_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.dominates_of_subset

-- The exterior shifting has as many elements as the family
#check TopComb.TuranGraphs.ncard_exteriorShifting

/-- info: 'TopComb.TuranGraphs.ncard_exteriorShifting' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.ncard_exteriorShifting

-- Domination and exterior shifting
#check TopComb.TuranGraphs.Dominates.subset_exteriorShifting

/-- info: 'TopComb.TuranGraphs.Dominates.subset_exteriorShifting' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.Dominates.subset_exteriorShifting

-- Proposition 2.5(i)
#check TopComb.TuranGraphs.dominates_star_iff

/-- info: 'TopComb.TuranGraphs.dominates_star_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.dominates_star_iff

-- Proposition 2.5(ii)
#check TopComb.TuranGraphs.star_dominates_iff

/-- info: 'TopComb.TuranGraphs.star_dominates_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.star_dominates_iff

-- The rank for a star and the boundary operator
#check TopComb.TuranGraphs.rank_compoundMatrix_star

/-- info: 'TopComb.TuranGraphs.rank_compoundMatrix_star' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.rank_compoundMatrix_star

-- Claim 4.2
#check TopComb.TuranGraphs.card_edges_le_commonNeighborGraph

/-- info: 'TopComb.TuranGraphs.card_edges_le_commonNeighborGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuranGraphs.card_edges_le_commonNeighborGraph
