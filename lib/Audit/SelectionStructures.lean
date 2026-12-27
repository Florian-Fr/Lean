import TopComb.SelectionStructures.Graph
import TopComb.SelectionStructures.MatchingUniform
import TopComb.SelectionStructures.ChessboardCaratheodory
import TopComb.SelectionStructures.ExpansionDecomposable
import TopComb.SelectionStructures.KomiyaMatroid
import TopComb.SelectionStructures.TransversalDolnikov
import TopComb.SelectionStructures.HellyMatroid

/-! # Axiom audit of the library: Selection structures

Source: P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/SelectionStructures.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- A criterion on links.
#check TopComb.SelectionStructures.isSelectionStructure_of_isLinkConnected

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_of_isLinkConnected' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_of_isLinkConnected

-- Lemma 3.
#check TopComb.SelectionStructures.isVertexDecomposable_parallelExpansion

/-- info: 'TopComb.SelectionStructures.isVertexDecomposable_parallelExpansion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isVertexDecomposable_parallelExpansion

-- Example 1, matroids.
#check TopComb.SelectionStructures.isSelectionStructure_matroidComplex

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_matroidComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_matroidComplex

-- Example 2, colors.
#check TopComb.SelectionStructures.isSelectionStructure_rainbowComplex

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_rainbowComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_rainbowComplex

-- Example 3, connected graphs.
#check TopComb.SelectionStructures.isSelectionStructure_graphComplex

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_graphComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_graphComplex

-- Theorem 2, a theorem of Komiya type.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull

-- Theorem 10, a theorem of Sperner–Shapley type.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull_of_labelling

/-- info:
  'TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull_of_labelling'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull_of_labelling

-- Theorem 11 (McGinnis).
#check TopComb.SelectionStructures.exists_isBase_mem_convexHull

/-- info: 'TopComb.SelectionStructures.exists_isBase_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_isBase_mem_convexHull

-- Theorem 5, a theorem of Carathéodory type.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull

-- Theorem 6, a theorem of Helly type.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_convex

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_convex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_convex

-- The version of Theorem 6 for good covers.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_contractibleSpace

/-- info:
  'TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_contractibleSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_contractibleSpace

-- Theorem 12.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isCollapsible

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isCollapsible'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isCollapsible

-- Theorem 13 (Kalai–Meshulam).
#check TopComb.SelectionStructures.exists_mem_eRk_compl_le_of_convex

/-- info: 'TopComb.SelectionStructures.exists_mem_eRk_compl_le_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_mem_eRk_compl_le_of_convex

-- Theorem 14.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isLeray

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isLeray'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isLeray

-- Theorem 15.
#check TopComb.SelectionStructures.exists_notMem_of_isAcyclicBelow

/-- info: 'TopComb.SelectionStructures.exists_notMem_of_isAcyclicBelow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_notMem_of_isAcyclicBelow

-- Lemma 1.
#check TopComb.SelectionStructures.parallelExpansion_matchingComplex

/-- info: 'TopComb.SelectionStructures.parallelExpansion_matchingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.parallelExpansion_matchingComplex

-- Lemma 5.
#check TopComb.SelectionStructures.connGE_matchingComplex

/-- info: 'TopComb.SelectionStructures.connGE_matchingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.connGE_matchingComplex

-- Theorem 9.
#check TopComb.SelectionStructures.isSelectionStructure_matchingComplex

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_matchingComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_matchingComplex

-- Theorem 8.
#check TopComb.SelectionStructures.isSelectionStructure_chessboard

/-- info: 'TopComb.SelectionStructures.isSelectionStructure_chessboard' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.isSelectionStructure_chessboard

-- The remark on Definition 3 for the board with two rows and three columns.
#check TopComb.SelectionStructures.not_isSelectionStructure_of_mem

/-- info: 'TopComb.SelectionStructures.not_isSelectionStructure_of_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.not_isSelectionStructure_of_mem

-- Corollary 1.
#check TopComb.SelectionStructures.exists_rooks_zero_mem_convexHull

/-- info: 'TopComb.SelectionStructures.exists_rooks_zero_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_rooks_zero_mem_convexHull

-- Theorem 17 over the real numbers.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_transversal

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_transversal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_transversal

-- Theorems 7 and 18 over the real numbers.
#check TopComb.SelectionStructures.IsSelectionStructure.exists_transversal_of_partition

/-- info: 'TopComb.SelectionStructures.IsSelectionStructure.exists_transversal_of_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.IsSelectionStructure.exists_transversal_of_partition

-- The theorem of McGinnis and Sadovek for compact sets, sufficiency.
#check TopComb.SelectionStructures.exists_transversal_of_modelsDependencies

/-- info: 'TopComb.SelectionStructures.exists_transversal_of_modelsDependencies' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_transversal_of_modelsDependencies

-- Dolnikov's transversal theorem.
#check TopComb.SelectionStructures.exists_transversal_of_forall_inter_nonempty

/-- info: 'TopComb.SelectionStructures.exists_transversal_of_forall_inter_nonempty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SelectionStructures.exists_transversal_of_forall_inter_nonempty
