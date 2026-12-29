import TopComb.StarClusters.Basic
import TopComb.StarClusters.Connectivity
import TopComb.StarClusters.StrongCategory
import TopComb.StarClusters.GraphSuspension
import TopComb.StarClusters.Examples

/-! # Axiom audit of the library: Star clusters in independence complexes of graphs

Source: J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/StarClusters.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

-- Lemma 3.2.
#check TopComb.contractibleSpace_starCluster

/-- info:
  'TopComb.contractibleSpace_starCluster'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_starCluster

-- Theorem 3.4.
#check TopComb.exists_homotopyEquiv_suspension

/-- info:
  'TopComb.exists_homotopyEquiv_suspension'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_suspension

-- Theorem 3.4, triangle-free graphs.
#check TopComb.exists_homotopyEquiv_suspension_of_cliqueFree

/-- info:
  'TopComb.exists_homotopyEquiv_suspension_of_cliqueFree'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_suspension_of_cliqueFree

-- Theorem 3.5.
#check TopComb.nonempty_homotopyEquiv_suspension_neighborFinset

/-- info:
  'TopComb.nonempty_homotopyEquiv_suspension_neighborFinset'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_suspension_neighborFinset

-- Corollary 3.6.
#check TopComb.free_singularHomology_one_indepComplex

/-- info:
  'TopComb.free_singularHomology_one_indepComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_singularHomology_one_indepComplex

-- Theorem 3.7 (Jonsson).
#check TopComb.exists_bipartite_homotopyEquiv_suspension

/-- info:
  'TopComb.exists_bipartite_homotopyEquiv_suspension'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bipartite_homotopyEquiv_suspension

-- Corollary 3.8.
#check TopComb.tfae_homotopyEquiv_indepComplex

/-- info:
  'TopComb.tfae_homotopyEquiv_indepComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tfae_homotopyEquiv_indepComplex

-- Remark 4.2.
#check TopComb.contractibleSpace_indepComplex_of_forall_exists_adj

/-- info:
  'TopComb.contractibleSpace_indepComplex_of_forall_exists_adj'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_indepComplex_of_forall_exists_adj

-- Theorem 4.8 (Csorba).
#check TopComb.nonempty_homotopyEquiv_edgeSubdivision

/-- info:
  'TopComb.nonempty_homotopyEquiv_edgeSubdivision'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_edgeSubdivision

-- Proposition 4.9 (Csorba).
#check TopComb.nonempty_homotopyEquiv_subdivideFour

/-- info:
  'TopComb.nonempty_homotopyEquiv_subdivideFour'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_subdivideFour

-- Theorem 4.11.
#check TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two

/-- info:
  'TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two

-- Proposition 4.16.
#check TopComb.contractibleSpace_orderComplex_of_chain

/-- info:
  'TopComb.contractibleSpace_orderComplex_of_chain'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_orderComplex_of_chain

-- Theorem 5.5.
#check TopComb.connGE_indepComplex_of_clawFree

/-- info:
  'TopComb.connGE_indepComplex_of_clawFree'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_indepComplex_of_clawFree

-- Corollary 5.6.
#check TopComb.exists_support_homology_of_clawFree

/-- info:
  'TopComb.exists_support_homology_of_clawFree'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_support_homology_of_clawFree

-- Remark 5.8.
#check TopComb.not_isIndContained_lineGraph

/-- info:
  'TopComb.not_isIndContained_lineGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isIndContained_lineGraph

-- Corollary 5.10.
#check TopComb.connGE_graphMatchingComplex

/-- info:
  'TopComb.connGE_graphMatchingComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_graphMatchingComplex

-- Corollary 5.10, homology.
#check TopComb.exists_support_homology_graphMatchingComplex

/-- info:
  'TopComb.exists_support_homology_graphMatchingComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_support_homology_graphMatchingComplex

-- Corollary 5.11.
#check TopComb.connGE_stirlingGraph

/-- info:
  'TopComb.connGE_stirlingGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_stirlingGraph

-- Proposition 5.13.
#check TopComb.isConnBelow_indepComplex_of_forall_insert_mem

/-- info:
  'TopComb.isConnBelow_indepComplex_of_forall_insert_mem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_indepComplex_of_forall_insert_mem

-- Corollary 5.14.
#check TopComb.connGE_indepComplex_of_edist

/-- info:
  'TopComb.connGE_indepComplex_of_edist'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_indepComplex_of_edist

-- Corollary 5.15.
#check TopComb.connGE_indepComplex_of_diam

/-- info:
  'TopComb.connGE_indepComplex_of_diam'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_indepComplex_of_diam

-- The strong category is `0` for the contractible spaces.
#check TopComb.strongCategory_eq_zero_iff

/-- info:
  'TopComb.strongCategory_eq_zero_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strongCategory_eq_zero_iff

-- Theorem 6.2.
#check TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet

/-- info:
  'TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet

-- Corollary 6.3.
#check TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber

/-- info:
  'TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber

-- Proposition 7.2.
#check TopComb.nonempty_homotopyEquiv_graphSuspension

/-- info:
  'TopComb.nonempty_homotopyEquiv_graphSuspension'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_graphSuspension

-- Theorem 7.5.
#check TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three

/-- info:
  'TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three

-- Proposition 7.6.
#check TopComb.connGE_indepComplex_of_degree_le

/-- info:
  'TopComb.connGE_indepComplex_of_degree_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_indepComplex_of_degree_le
