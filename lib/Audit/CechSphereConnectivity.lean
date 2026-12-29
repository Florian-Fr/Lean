import TopComb.Rips.CechSphereSubsets

/-! # Axiom audit of the library: Connectivity of the Čech complexes of spheres

Source: H. Adams, E. Jauhari, S. Mallick, *Homotopy connectivity of Čech complexes of spheres*,
Discrete Comput. Geom. 76 (2026), arXiv:2502.00122. Each result is checked to depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CechSphereConnectivity.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Complexes that contain all small sets of vertices.
#check TopComb.isConnBelow_of_forall_card_le

/-- info:
  'TopComb.isConnBelow_of_forall_card_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_of_forall_card_le

-- Lovász's bound for infinite graphs (Lemma 5.1).
#check TopComb.add_two_le_chromaticNumber_of_isConnBelow

/-- info:
  'TopComb.add_two_le_chromaticNumber_of_isConnBelow'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_two_le_chromaticNumber_of_isConnBelow

-- Complete bipartite subgraphs and the neighbourhood complex.
#check TopComb.exists_homotopyEquiv_bipFst_of_relation

/-- info:
  'TopComb.exists_homotopyEquiv_bipFst_of_relation'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_bipFst_of_relation

-- The neighbourhood complex of the Borsuk graph.
#check TopComb.Rips.neighborhoodPre_geoBorsukGraph

/-- info:
  'TopComb.Rips.neighborhoodPre_geoBorsukGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.neighborhoodPre_geoBorsukGraph

-- Proposition 4.1.
#check TopComb.Rips.le_conn_cechSphere

/-- info:
  'TopComb.Rips.le_conn_cechSphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.le_conn_cechSphere

-- Proposition 5.2.
#check TopComb.Rips.conn_cechSphere_le

/-- info:
  'TopComb.Rips.conn_cechSphere_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.conn_cechSphere_le

-- Theorem 1.1.
#check TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq

/-- info:
  'TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq

-- Theorem 1.1, the bounds given by the proof.
#check TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper

/-- info:
  'TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper

-- Corollary 1.2.
#check TopComb.Rips.conn_cechSphere_bounds

/-- info:
  'TopComb.Rips.conn_cechSphere_bounds'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.conn_cechSphere_bounds

-- Corollary 1.2, the bounds given by the proof.
#check TopComb.Rips.conn_cechSphere_sharper_bounds

/-- info:
  'TopComb.Rips.conn_cechSphere_sharper_bounds'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.conn_cechSphere_sharper_bounds

-- Corollary 1.3.
#check TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere

/-- info:
  'TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere

-- Homology of free involutions.
#check TopComb.SetChain.IsTower.exists_nontrivial_redHom

/-- info:
  'TopComb.SetChain.IsTower.exists_nontrivial_redHom'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.IsTower.exists_nontrivial_redHom

-- The coefficient sequence.
#check TopComb.SetChain.nontrivial_redHom_int_or

/-- info:
  'TopComb.SetChain.nontrivial_redHom_int_or'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.nontrivial_redHom_int_or

-- Cliques and the homology of the neighbourhood complex.
#check TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre

/-- info:
  'TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre

-- The same with integral coefficients.
#check TopComb.exists_nontrivial_simplicialRedHom_int_neighborhoodPre

/-- info:
  'TopComb.exists_nontrivial_simplicialRedHom_int_neighborhoodPre'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nontrivial_simplicialRedHom_int_neighborhoodPre

-- Proposition 7.1 for the neighbourhood complex of the Borsuk graph.
#check TopComb.Rips.exists_nontrivial_homology_borsuk

/-- info:
  'TopComb.Rips.exists_nontrivial_homology_borsuk'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_nontrivial_homology_borsuk

-- Proposition 7.1 for Čech complexes of symmetric subsets.
#check TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem

/-- info:
  'TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem

-- Corollary 7.2 for Čech complexes of symmetric subsets.
#check TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem

/-- info:
  'TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem

-- Balls of the whole sphere with two centers.
#check TopComb.Rips.exists_contractibleSpace_ambient_cechComplex

/-- info:
  'TopComb.Rips.exists_contractibleSpace_ambient_cechComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_contractibleSpace_ambient_cechComplex
