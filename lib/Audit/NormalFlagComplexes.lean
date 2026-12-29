import TopComb.FacetPaths.Manifolds

/-! # Axiom audit of the library: non-revisiting paths in normal flag complexes

Source: K. A. Adiprasito, B. Benedetti, *The Hirsch conjecture holds for normal flag complexes*,
arXiv:1303.3598. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/NormalFlagComplexes.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

open TopComb.FacetPaths

-- Theorem 1.4, non-revisiting paths.
#check IsNormalComplex.hasNonRevisitingPaths

/-- info:
  'TopComb.FacetPaths.IsNormalComplex.hasNonRevisitingPaths'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.IsNormalComplex.hasNonRevisitingPaths

-- Theorem 1.4, the diameter.
#check IsNormalComplex.ediam_dualGraph_le

/-- info:
  'TopComb.FacetPaths.IsNormalComplex.ediam_dualGraph_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.IsNormalComplex.ediam_dualGraph_le

-- Corollary 1.5.
#check hasNonRevisitingPaths_of_chartedSpace

/-- info:
  'TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace

-- Corollary 1.5, manifolds with boundary.
#check hasNonRevisitingPaths_of_chartedSpace_halfSpace

/-- info:
  'TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace_halfSpace'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace_halfSpace

-- Corollary 1.6.
#check hasNonRevisitingPaths_boundaryComplex

/-- info:
  'TopComb.FacetPaths.hasNonRevisitingPaths_boundaryComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.hasNonRevisitingPaths_boundaryComplex

-- Corollary 1.9.
#check hasNonRevisitingPaths_barycentricSubdivision

/-- info:
  'TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision

-- Corollary 1.9, manifolds with boundary.
#check hasNonRevisitingPaths_barycentricSubdivision_halfSpace

/-- info:
  'TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision_halfSpace'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision_halfSpace

-- Lemma 1.15.
#check HasNonRevisitingPaths.ediam_dualGraph_le

/-- info:
  'TopComb.FacetPaths.HasNonRevisitingPaths.ediam_dualGraph_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.HasNonRevisitingPaths.ediam_dualGraph_le

-- Section 1, normal complexes and links.
#check isNormalComplex_iff

/-- info:
  'TopComb.FacetPaths.isNormalComplex_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.isNormalComplex_iff

-- Section 1, normal pseudomanifolds.
#check isNormalComplex_of_isNormalPseudomanifold

/-- info:
  'TopComb.FacetPaths.isNormalComplex_of_isNormalPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.isNormalComplex_of_isNormalPseudomanifold

-- Section 1, Buchsbaum and Cohen–Macaulay complexes.
#check isNormalComplex_of_isBuchsbaum

/-- info:
  'TopComb.FacetPaths.isNormalComplex_of_isBuchsbaum'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.isNormalComplex_of_isBuchsbaum

-- Section 4, combinatorial segments.
#check IsFlagFamily.exists_walk_to_set

/-- info:
  'TopComb.FacetPaths.IsFlagFamily.exists_walk_to_set'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetPaths.IsFlagFamily.exists_walk_to_set
