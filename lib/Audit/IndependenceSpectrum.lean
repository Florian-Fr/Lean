import TopComb.LinearAlgebra.AdditiveCompoundGraph
import TopComb.Laplacian.QuadraticPacking
import TopComb.Laplacian.NeighborhoodPacking

/-! # Axiom audit of the library: Laplacian eigenvalues of independence complexes

Source: A. Lew, *Laplacian eigenvalues of independence complexes via additive compound matrices*,
arXiv:2307.14496. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/IndependenceSpectrum.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 2.5: the matrix of the additive compound.
#check TopComb.AdditiveCompound.toMatrix_lieMap

/-- info: 'TopComb.AdditiveCompound.toMatrix_lieMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveCompound.toMatrix_lieMap

-- Theorem 2.4: the eigenvalues of the additive compound.
#check TopComb.AdditiveCompound.charpoly_additiveCompound

/-- info: 'TopComb.AdditiveCompound.charpoly_additiveCompound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveCompound.charpoly_additiveCompound

-- Theorem 5.1 (Merris).
#check TopComb.AdditiveCompound.sum_eigenvalues₀_le

/-- info: 'TopComb.AdditiveCompound.sum_eigenvalues₀_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveCompound.sum_eigenvalues₀_le

-- Theorem 3.2.
#check TopComb.Laplacian.nthSmallest_vertexLaplacian_cliqueFaces

/-- info: 'TopComb.Laplacian.nthSmallest_vertexLaplacian_cliqueFaces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nthSmallest_vertexLaplacian_cliqueFaces

-- Theorem 1.3.
#check TopComb.Laplacian.nthSmallest_vertexLaplacian_indep

/-- info: 'TopComb.Laplacian.nthSmallest_vertexLaplacian_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nthSmallest_vertexLaplacian_indep

-- Theorem 1.3 for the operator on cochains.
#check TopComb.Laplacian.increasingEigenvalues_laplacian_indep

/-- info: 'TopComb.Laplacian.increasingEigenvalues_laplacian_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.increasingEigenvalues_laplacian_indep

-- Theorem 1.4.
#check TopComb.Laplacian.finrank_redHom_indep_le

/-- info: 'TopComb.Laplacian.finrank_redHom_indep_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_redHom_indep_le

-- Corollary 1.5.
#check TopComb.Laplacian.iInf_le_homologicalConnectivity_indep

/-- info: 'TopComb.Laplacian.iInf_le_homologicalConnectivity_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.iInf_le_homologicalConnectivity_indep

-- Theorem 1.1.
#check TopComb.Laplacian.card_sub_le_nthSmallest_indep

/-- info: 'TopComb.Laplacian.card_sub_le_nthSmallest_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_sub_le_nthSmallest_indep

-- Theorem 1.2.
#check TopComb.Laplacian.card_div_le_homologicalConnectivity_indep

/-- info: 'TopComb.Laplacian.card_div_le_homologicalConnectivity_indep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_div_le_homologicalConnectivity_indep

-- Theorem 1.6.
#check TopComb.Laplacian.fractionalQuadraticPackingNumber_le_homologicalConnectivity

/-- info: 'TopComb.Laplacian.fractionalQuadraticPackingNumber_le_homologicalConnectivity'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.fractionalQuadraticPackingNumber_le_homologicalConnectivity

-- Theorem 1.7.
#check TopComb.Laplacian.finrank_redHom_indep_le_of_isVectorRepresentation

/-- info: 'TopComb.Laplacian.finrank_redHom_indep_le_of_isVectorRepresentation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_redHom_indep_le_of_isVectorRepresentation

-- Proposition 4.1.
#check TopComb.Laplacian.finrank_redHom_indep_le_of_isNeighborhoodPacking

/-- info: 'TopComb.Laplacian.finrank_redHom_indep_le_of_isNeighborhoodPacking' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_redHom_indep_le_of_isNeighborhoodPacking

-- Proposition 5.2, the Laplacian matrix.
#check TopComb.AdditiveCompound.sum_largest_eigenvalues_lapMatrix_le

/-- info: 'TopComb.AdditiveCompound.sum_largest_eigenvalues_lapMatrix_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveCompound.sum_largest_eigenvalues_lapMatrix_le

-- Proposition 5.2, the adjacency matrix.
#check TopComb.AdditiveCompound.sum_largest_eigenvalues_adjMatrix_le

/-- info: 'TopComb.AdditiveCompound.sum_largest_eigenvalues_adjMatrix_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveCompound.sum_largest_eigenvalues_adjMatrix_le
