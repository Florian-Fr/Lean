import TopComb.Hom.FoldDeformation

/-! # Axiom audit of the library: folds of graphs in both arguments of Hom complexes

Source: D. N. Kozlov, *A simple proof for folds on both sides in complexes of graph homomorphisms*,
arXiv:math/0408262. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/FoldDeformation.lean`. The file imports only the modules of the results
it checks, not the root `TopComb`. -/

-- Theorem 2.1, descending closure operators.
#check TopComb.Nerve.collapsesTo_range_of_descending

/-- info: 'TopComb.Nerve.collapsesTo_range_of_descending' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_of_descending

-- Theorem 2.1, ascending closure operators.
#check TopComb.Nerve.collapsesTo_range_of_ascending

/-- info: 'TopComb.Nerve.collapsesTo_range_of_ascending' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_of_ascending

-- Theorem 3.3, the collapse in the first argument.
#check TopComb.collapsesTo_orderComplex_homCell_of_fold

/-- info: 'TopComb.collapsesTo_orderComplex_homCell_of_fold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_orderComplex_homCell_of_fold

-- Theorem 3.3, the collapse in the second argument.
#check TopComb.reflTransGen_elementaryCellCollapse_homCell_of_fold

/-- info: 'TopComb.reflTransGen_elementaryCellCollapse_homCell_of_fold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflTransGen_elementaryCellCollapse_homCell_of_fold

-- Theorem 3.3, the deformation retraction in the first argument.
#check TopComb.homotopicRel_comap_of_fold

/-- info: 'TopComb.homotopicRel_comap_of_fold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicRel_comap_of_fold

-- Theorem 3.3, the deformation retraction in the second argument.
#check TopComb.homotopicRel_map_of_fold

/-- info: 'TopComb.homotopicRel_map_of_fold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicRel_map_of_fold

-- Homotopies along segments.
#check TopComb.HomComplex.HomSp.homotopicRel_of_joined

/-- info: 'TopComb.HomComplex.HomSp.homotopicRel_of_joined' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homotopicRel_of_joined
