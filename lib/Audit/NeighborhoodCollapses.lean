import TopComb.Hom.NeighborhoodCollapses
import TopComb.Morse.CollapseSequence

/-! # Axiom audit of the library: simple homotopy types of neighbourhood and crosscut complexes

Source: D. N. Kozlov, *Simple homotopy types of Hom-complexes, neighborhood complexes, Lovász
complexes, and atom crosscut complexes*, arXiv:math/0503613. Each result is checked to depend on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/NeighborhoodCollapses.lean`. The file imports only
the modules of the results it checks, not the root `TopComb`. -/

-- The simplices of the Lovász complex.
#check TopComb.mem_loComplex

/-- info: 'TopComb.mem_loComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_loComplex

-- Theorem 4.4.
#check TopComb.collapsesTo_loComplex

/-- info: 'TopComb.collapsesTo_loComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_loComplex

-- Theorem 4.4, the last clause.
#check TopComb.sameSimpleHomotopyType_loComplex

/-- info: 'TopComb.sameSimpleHomotopyType_loComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_loComplex

-- Theorem 5.2 (a).
#check TopComb.collapsesTo_orderComplex_of_isAtomistic

/-- info: 'TopComb.collapsesTo_orderComplex_of_isAtomistic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_orderComplex_of_isAtomistic

-- Theorem 5.2 (b).
#check TopComb.collapsesTo_joinsOfAtoms

/-- info: 'TopComb.collapsesTo_joinsOfAtoms' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_joinsOfAtoms

-- Theorem 5.2, the last clause.
#check TopComb.sameSimpleHomotopyType_crosscutComplex

/-- info: 'TopComb.sameSimpleHomotopyType_crosscutComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_crosscutComplex

-- Corollary 5.5.
#check TopComb.collapsesTo_partitions_of_disconnectedGraphs

/-- info: 'TopComb.collapsesTo_partitions_of_disconnectedGraphs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_partitions_of_disconnectedGraphs

-- Proposition 6.2 for simplicial complexes.
#check TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic

/-- info: 'TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic

-- Proposition 6.2 for finite CW complexes.
#check TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic

/-- info: 'TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic

-- Theorem 6.4.
#check TopComb.collapsesTo_orderComplex_of_bounded_below

/-- info: 'TopComb.collapsesTo_orderComplex_of_bounded_below' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_orderComplex_of_bounded_below

-- The simplices of `J(L)`.
#check TopComb.mem_boundedComplex_iff_exists

/-- info: 'TopComb.mem_boundedComplex_iff_exists' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_boundedComplex_iff_exists

-- Theorem 6.4 for subcomplexes.
#check TopComb.collapsesTo_inf_orderComplex

/-- info: 'TopComb.collapsesTo_inf_orderComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_inf_orderComplex

-- Theorem 7.2.
#check TopComb.sameSimpleHomotopyType_hom_edge

/-- info: 'TopComb.sameSimpleHomotopyType_hom_edge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_hom_edge

-- Theorem 7.2 for complexes of complete bipartite subgraphs.
#check TopComb.sameSimpleHomotopyType_bipCells

/-- info: 'TopComb.sameSimpleHomotopyType_bipCells' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_bipCells

-- Section 3: barycentric subdivisions.
#check TopComb.sameSimpleHomotopyType_barycentricSubdivision

/-- info: 'TopComb.sameSimpleHomotopyType_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_barycentricSubdivision
