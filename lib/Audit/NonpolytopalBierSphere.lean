import TopComb.BierSpheres.InfiniteFamilies

/-! # Axiom audit of the library: an explicit nonpolytopal Bier sphere

Source: A. Ferents, I. Limonchenko, *An explicit example of a nonpolytopal Bier sphere*,
arXiv:2612.02875. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/NonpolytopalBierSphere.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

open TopComb

-- Lemma 2.2.
#check Bier.link_universalComplex

/-- info:
  'TopComb.Bier.link_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.link_universalComplex

-- The number of sign patterns.
#check Bier.two_pow_choose_le

/-- info:
  'TopComb.Bier.two_pow_choose_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.two_pow_choose_le

-- The count for all parameters.
#check Bier.two_pow_choose_le_of_universal

/-- info:
  'TopComb.Bier.two_pow_choose_le_of_universal'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.two_pow_choose_le_of_universal

-- Theorem 2.3.
#check Bier.not_isPolytopal_universalComplex

/-- info:
  'TopComb.Bier.not_isPolytopal_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.not_isPolytopal_universalComplex

-- Theorem 2.3, the dimension.
#check Bier.dimension_universalComplex

/-- info:
  'TopComb.Bier.dimension_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.dimension_universalComplex

-- Theorem 2.3, the sphere.
#check Bier.isCombinatorialSphere_universalComplex

/-- info:
  'TopComb.Bier.isCombinatorialSphere_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isCombinatorialSphere_universalComplex

-- Theorem 2.3, the number of the vertices.
#check Bier.ncard_vertices_universalComplex

/-- info:
  'TopComb.Bier.ncard_vertices_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.ncard_vertices_universalComplex

-- Theorem 2.3, the starshaped realization.
#check Bier.isStarshaped_universalComplex

/-- info:
  'TopComb.Bier.isStarshaped_universalComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isStarshaped_universalComplex

-- Bier spheres are starshaped.
#check Bier.isStarshaped_bierPre

/-- info:
  'TopComb.Bier.isStarshaped_bierPre'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isStarshaped_bierPre

-- Starshaped realizations and rays.
#check IsStarshaped.existsUnique_smul_mem

/-- info:
  'TopComb.IsStarshaped.existsUnique_smul_mem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStarshaped.existsUnique_smul_mem

-- Corollary 2.4.
#check Bier.not_isPolytopal_coneComplex

/-- info:
  'TopComb.Bier.not_isPolytopal_coneComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.not_isPolytopal_coneComplex

-- Corollary 2.4, the dimension.
#check Bier.dimension_coneComplex

/-- info:
  'TopComb.Bier.dimension_coneComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.dimension_coneComplex

-- Lemma 2.5.
#check Bier.link_bierPre_compl

/-- info:
  'TopComb.Bier.link_bierPre_compl'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.link_bierPre_compl

-- Lemma 2.5, the face.
#check Bier.complFace_mem

/-- info:
  'TopComb.Bier.complFace_mem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.complFace_mem

-- Corollary 2.6.
#check Bier.not_isPolytopal_ghostComplex

/-- info:
  'TopComb.Bier.not_isPolytopal_ghostComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.not_isPolytopal_ghostComplex

-- Corollary 2.6, the dimension.
#check Bier.dimension_ghostComplex

/-- info:
  'TopComb.Bier.dimension_ghostComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.dimension_ghostComplex

-- Corollary 2.6, the links.
#check Bier.link_ghostComplex

/-- info:
  'TopComb.Bier.link_ghostComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.link_ghostComplex

-- Corollary 2.6, indecomposability.
#check Bier.isIndecomposable_ghostComplex

/-- info:
  'TopComb.Bier.isIndecomposable_ghostComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isIndecomposable_ghostComplex
