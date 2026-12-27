import TopComb.Laplacian.GarlandInterlacingPure

/-! # Axiom audit of the library: Garland's method for all eigenvalues

Source: A. Lew, *An eigenvalue interlacing approach to Garland's method*, arXiv:2508.17279. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/GarlandInterlacing.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 2.1: eigenvalues of compressions.
#check TopComb.Laplacian.eigenvalues₀_conjTranspose_mul_mul_le

/-- info: 'TopComb.Laplacian.eigenvalues₀_conjTranspose_mul_mul_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalues₀_conjTranspose_mul_mul_le

-- Lemma 1.5, largest eigenvalues.
#check TopComb.Laplacian.eigenvalues₀_localToGlobal_le

/-- info: 'TopComb.Laplacian.eigenvalues₀_localToGlobal_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalues₀_localToGlobal_le

-- Lemma 1.5, smallest eigenvalues.
#check TopComb.Laplacian.eigenvalues₀_rev_le_localToGlobal

/-- info: 'TopComb.Laplacian.eigenvalues₀_rev_le_localToGlobal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalues₀_rev_le_localToGlobal

-- The characteristic polynomial of a direct sum.
#check TopComb.Laplacian.charpoly_directSum

/-- info: 'TopComb.Laplacian.charpoly_directSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.charpoly_directSum

-- Theorem 4.1.
#check TopComb.Laplacian.sub_le_mul_increasingEigenvalues_laplacian

/-- info: 'TopComb.Laplacian.sub_le_mul_increasingEigenvalues_laplacian' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.sub_le_mul_increasingEigenvalues_laplacian

-- Corollary 4.2.
#check TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount

/-- info: 'TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount

-- Proposition 4.7.
#check TopComb.Laplacian.mul_eigenvalues_up_le

/-- info: 'TopComb.Laplacian.mul_eigenvalues_up_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.mul_eigenvalues_up_le

-- Theorem 1.3.
#check TopComb.Laplacian.sub_le_mul_increasingEigenvalues_facetWeight

/-- info: 'TopComb.Laplacian.sub_le_mul_increasingEigenvalues_facetWeight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.sub_le_mul_increasingEigenvalues_facetWeight

-- Corollary 1.4.
#check TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount_facetWeight

/-- info: 'TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount_facetWeight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount_facetWeight

-- Theorem 1.1.
#check TopComb.Laplacian.hasSpectralBound_facetWeight_of_links

/-- info: 'TopComb.Laplacian.hasSpectralBound_facetWeight_of_links' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasSpectralBound_facetWeight_of_links

-- Corollary 1.2.
#check TopComb.Laplacian.hZero_of_links_facetWeight

/-- info: 'TopComb.Laplacian.hZero_of_links_facetWeight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_links_facetWeight

-- The case of the weight one.
#check TopComb.Laplacian.sub_le_mul_increasingEigenvalues_counting

/-- info: 'TopComb.Laplacian.sub_le_mul_increasingEigenvalues_counting' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.sub_le_mul_increasingEigenvalues_counting
