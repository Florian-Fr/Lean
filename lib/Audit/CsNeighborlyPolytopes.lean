import TopComb.Polytopes.HadamardPolytopes
import TopComb.Polytopes.SignVectorMatrices

/-! # Axiom audit of the library: neighborly centrally symmetric polytopes

Source: J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
arXiv:math/0606748. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/CsNeighborlyPolytopes.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1: neighborly centrally symmetric polytopes from Hadamard matrices.
#check TopComb.Polytopes.isCsNeighborly_hadamardPolytope

/-- info: 'TopComb.Polytopes.isCsNeighborly_hadamardPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCsNeighborly_hadamardPolytope

-- The polytopes for all factors between `2 k / d` and `1 / (2 k)`.
#check TopComb.Polytopes.isCsNeighborly_hadamardPolytope_of_le

/-- info: 'TopComb.Polytopes.isCsNeighborly_hadamardPolytope_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCsNeighborly_hadamardPolytope_of_le

-- The infinite series of the abstract: the orders `2 ^ e`.
#check TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sylvesterMatrix

/-- info: 'TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sylvesterMatrix' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sylvesterMatrix

-- The range `k < (1 + √d) / 2` for the factor `1 / √d`.
#check TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt

/-- info: 'TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt

-- Hadamard matrices of the orders `2 ^ e`.
#check TopComb.isHadamard_sylvesterMatrix

/-- info: 'TopComb.isHadamard_sylvesterMatrix' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHadamard_sylvesterMatrix

-- The criterion by linear dependences.
#check TopComb.Polytopes.isCsNeighborly_csHull_iff

/-- info: 'TopComb.Polytopes.isCsNeighborly_csHull_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCsNeighborly_csHull_iff

-- Lemma 2 (Linial and Novik): transforms without dominant subsets.
#check TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant

/-- info: 'TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant

-- Proposition 3: the characterization by projections.
#check TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior

/-- info: 'TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior

-- Theorem 5: the matrix equation for a given matrix `A`.
#check TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff

/-- info: 'TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff

-- Theorem 5: the existence of polytopes in terms of matrices.
#check TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix

/-- info: 'TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix

-- The normal form of transforms.
#check TopComb.Polytopes.exists_transformRows_eq

/-- info: 'TopComb.Polytopes.exists_transformRows_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_transformRows_eq

-- The number of the vertices of `E(m, k)`.
#check TopComb.Polytopes.card_signRow

/-- info: 'TopComb.Polytopes.card_signRow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.card_signRow

-- Proposition 6: orthogonality of the columns.
#check TopComb.Polytopes.transpose_mul_signRowBlock

/-- info: 'TopComb.Polytopes.transpose_mul_signRowBlock' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.transpose_mul_signRowBlock
