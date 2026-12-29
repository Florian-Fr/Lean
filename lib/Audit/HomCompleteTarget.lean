import TopComb.Hom.CompleteTarget

/-! # Axiom audit of the library: Connectivity of the complexes of colorings of a graph

Source: A. Engström, *A short proof of a conjecture on the higher connectivity of graph coloring
complexes*, arXiv:math/0505460. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/HomCompleteTarget.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The chromatic number is at most the Grundy number.
#check TopComb.chromaticNumber_le_grundyNumber

/-- info:
  'TopComb.chromaticNumber_le_grundyNumber'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_le_grundyNumber

-- Coverings and first-fit colorings.
#check TopComb.IsGreedyCovering.exists_isFirstFitOn

/-- info:
  'TopComb.IsGreedyCovering.exists_isFirstFitOn'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGreedyCovering.exists_isFirstFitOn

-- Lemma 1.2.
#check TopComb.grundyNumber_le_maxDegree_add_one

/-- info:
  'TopComb.grundyNumber_le_maxDegree_add_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grundyNumber_le_maxDegree_add_one

-- Lemma 1.3.
#check TopComb.grundyNumber_induce_le

/-- info:
  'TopComb.grundyNumber_induce_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grundyNumber_induce_le

-- Lemma 1.4.
#check TopComb.grundyNumber_induce_compl_lt

/-- info:
  'TopComb.grundyNumber_induce_compl_lt'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grundyNumber_induce_compl_lt

-- Lemma 2.1 for `I' = ∅`.
#check TopComb.nonempty_homotopyEquiv_lastColorIn

/-- info:
  'TopComb.nonempty_homotopyEquiv_lastColorIn'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_lastColorIn

-- Theorem 2.2.
#check TopComb.connGE_hom_completeGraph_of_grundyNumber

/-- info:
  'TopComb.connGE_hom_completeGraph_of_grundyNumber'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_hom_completeGraph_of_grundyNumber

-- Corollary 2.3.
#check TopComb.connGE_hom_completeGraph

/-- info:
  'TopComb.connGE_hom_completeGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_hom_completeGraph
