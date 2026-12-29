import TopComb.Combinatorics.OddCompleteMinors

/-! # Axiom audit of the library: colourings of graphs without an odd complete minor

Source: R. Steiner, *Asymptotic Equivalence of Hadwiger's Conjecture and its Odd Minor-Variant*,
arXiv:2109.02302. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/OddCompleteMinors.lean`. The file imports only the module of the results
it checks, not the root `TopComb`. -/

-- Theorem 2.
#check TopComb.OddMinors.colorable_two_mul_of_not_hasOddCompleteMinor

/-- info: 'TopComb.OddMinors.colorable_two_mul_of_not_hasOddCompleteMinor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.colorable_two_mul_of_not_hasOddCompleteMinor

-- Lemma 4.
#check TopComb.OddMinors.exists_bipartite_partition

/-- info: 'TopComb.OddMinors.exists_bipartite_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.exists_bipartite_partition

-- The proof of Theorem 2: the graph of the pieces.
#check TopComb.OddMinors.exists_quotient_graph

/-- info: 'TopComb.OddMinors.exists_quotient_graph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.exists_quotient_graph

-- The definition of a complete minor with trees.
#check TopComb.OddMinors.isMinorOf_top_iff_exists_trees

/-- info: 'TopComb.OddMinors.isMinorOf_top_iff_exists_trees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.isMinorOf_top_iff_exists_trees

-- An odd complete minor is a complete minor.
#check TopComb.OddMinors.HasOddCompleteMinor.isMinorOf

/-- info: 'TopComb.OddMinors.HasOddCompleteMinor.isMinorOf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.HasOddCompleteMinor.isMinorOf

-- The complete graph has an odd complete minor.
#check TopComb.OddMinors.hasOddCompleteMinor_top

/-- info: 'TopComb.OddMinors.hasOddCompleteMinor_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.hasOddCompleteMinor_top

-- A bipartite graph has no odd `K_3` minor.
#check TopComb.OddMinors.not_hasOddCompleteMinor_three_of_colorable_two

/-- info: 'TopComb.OddMinors.not_hasOddCompleteMinor_three_of_colorable_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMinors.not_hasOddCompleteMinor_three_of_colorable_two
