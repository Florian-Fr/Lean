import TopComb.CriticalGroups.Order
import TopComb.CriticalGroups.Spheres

/-! # Axiom audit of the library: critical groups of simplicial complexes

Source: A. M. Duval, C. J. Klivans, J. L. Martin, *Critical groups of simplicial complexes*,
arXiv:1101.3981. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/CriticalGroups.lean`. The file imports only the modules of the results
it checks, not the root `TopComb`. -/

open TopComb

-- Theorem 3.4.
#check Laplacian.nonempty_criticalGroup_equiv

/-- info:
  'TopComb.Laplacian.nonempty_criticalGroup_equiv'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nonempty_criticalGroup_equiv

-- Theorem 3.4 in dimension zero.
#check Laplacian.nonempty_criticalGroup_one_equiv

/-- info:
  'TopComb.Laplacian.nonempty_criticalGroup_one_equiv'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nonempty_criticalGroup_one_equiv

-- Theorem 3.4 for general sets of faces.
#check Laplacian.nonempty_criticalGroup_equiv_of_relTorsion_eq_one

/-- info:
  'TopComb.Laplacian.nonempty_criticalGroup_equiv_of_relTorsion_eq_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nonempty_criticalGroup_equiv_of_relTorsion_eq_one

-- Theorem 4.1, the reduced Laplacian.
#check Laplacian.simplicial_matrix_tree

/-- info:
  'TopComb.Laplacian.simplicial_matrix_tree'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.simplicial_matrix_tree

-- Theorem 4.1, the eigenvalues.
#check Laplacian.eigenvalueProduct_mul

/-- info:
  'TopComb.Laplacian.eigenvalueProduct_mul'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalueProduct_mul

-- Theorem 4.1, the eigenvalues in dimension one.
#check Laplacian.eigenvalueProduct_one

/-- info:
  'TopComb.Laplacian.eigenvalueProduct_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalueProduct_one

-- Theorem 4.1, the eigenvalues in dimension zero.
#check Laplacian.eigenvalueProduct_zero

/-- info:
  'TopComb.Laplacian.eigenvalueProduct_zero'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalueProduct_zero

-- Existence of spanning trees.
#check Laplacian.exists_isSpanningTree

/-- info:
  'TopComb.Laplacian.exists_isSpanningTree'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.exists_isSpanningTree

-- Corollary 4.2.
#check Laplacian.card_criticalGroup

/-- info:
  'TopComb.Laplacian.card_criticalGroup'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_criticalGroup

-- Corollary 4.2 in dimension zero.
#check Laplacian.card_criticalGroup_one

/-- info:
  'TopComb.Laplacian.card_criticalGroup_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_criticalGroup_one

-- Critical groups are finite.
#check Laplacian.finite_criticalGroup

/-- info:
  'TopComb.Laplacian.finite_criticalGroup'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finite_criticalGroup

-- Corollary 4.4.
#check Laplacian.card_criticalGroup_eq_prod

/-- info:
  'TopComb.Laplacian.card_criticalGroup_eq_prod'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_criticalGroup_eq_prod

-- Corollary 4.4 in dimension zero.
#check Laplacian.card_criticalGroup_one_eq_div

/-- info:
  'TopComb.Laplacian.card_criticalGroup_one_eq_div'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_criticalGroup_one_eq_div

-- Theorem 4.6.
#check Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere

/-- info:
  'TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere

-- Theorem 4.6 for pseudomanifolds.
#check Laplacian.nonempty_criticalGroup_equiv_zmod

/-- info:
  'TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod
