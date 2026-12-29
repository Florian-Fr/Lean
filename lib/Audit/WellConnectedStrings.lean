import TopComb.Combinatorics.WellConnectedStrings

/-! # Axiom audit of the library: well-connected sets of strings

Source: P. Frankl, J. Pach, *On well-connected sets of strings*, arXiv:2102.10704. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/WellConnectedStrings.lean`.
The file imports only the module of the results it checks, not the root `TopComb`. -/

-- Theorem 1: large sets of strings have nonempty well-connected subsets.
#check TopComb.WellConnected.exists_subset_isWellConnected

/-- info: 'TopComb.WellConnected.exists_subset_isWellConnected' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.exists_subset_isWellConnected

-- Theorem 1: the bound is optimal.
#check TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected

/-- info: 'TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected

-- Theorem 6: large sets of strings have nonempty subsets with odd numbers of neighbours.
#check TopComb.WellConnected.exists_subset_hasOddNeighbors

/-- info: 'TopComb.WellConnected.exists_subset_hasOddNeighbors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.exists_subset_hasOddNeighbors

-- Theorem 6: the bound is optimal.
#check TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors

/-- info: 'TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors

-- Sets with odd numbers of neighbours are well-connected.
#check TopComb.WellConnected.HasOddNeighbors.isWellConnected

/-- info: 'TopComb.WellConnected.HasOddNeighbors.isWellConnected' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.HasOddNeighbors.isWellConnected

-- Corollary 5: the dimension of the space of functions with line sums zero.
#check TopComb.WellConnected.finrank_ker_lineSum

/-- info: 'TopComb.WellConnected.finrank_ker_lineSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.finrank_ker_lineSum

-- Corollary 5: the rank of the map of line sums.
#check TopComb.WellConnected.finrank_range_lineSum

/-- info: 'TopComb.WellConnected.finrank_range_lineSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellConnected.finrank_range_lineSum
