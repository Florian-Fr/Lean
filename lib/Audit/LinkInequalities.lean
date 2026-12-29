import TopComb.LinkInequalities.GammaVectors

/-! # Axiom audit of the library: The h-vectors of flag polytopes and their vertex links

These are results of M. Chudnovsky and E. Nevo, *Induced equators in flag spheres*
(arXiv:1908.08727). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/LinkInequalities.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.6, the inequality
#check TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag

/-- info: 'TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag

-- Theorem 1.6, the equality case
#check TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag

/-- info: 'TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag

-- Theorem 1.7
#check TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph

/-- info: 'TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph

-- Theorem 1.7, the second form
#check TopComb.LinkInequalities.exists_matching_and_odd_cycles

/-- info: 'TopComb.LinkInequalities.exists_matching_and_odd_cycles' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_matching_and_odd_cycles

-- Corollary 1.8
#check TopComb.LinkInequalities.hNumber_le_of_isFlag

/-- info: 'TopComb.LinkInequalities.hNumber_le_of_isFlag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.hNumber_le_of_isFlag

-- Proposition 1.4
#check TopComb.LinkInequalities.exists_isGammaVector_link_le

/-- info: 'TopComb.LinkInequalities.exists_isGammaVector_link_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_isGammaVector_link_le

-- The version for the links of all faces
#check TopComb.LinkInequalities.exists_isGammaVector_link_antitone

/-- info: 'TopComb.LinkInequalities.exists_isGammaVector_link_antitone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_isGammaVector_link_antitone

-- The γ-vector is unique
#check TopComb.LinkInequalities.IsGammaVector.eq

/-- info: 'TopComb.LinkInequalities.IsGammaVector.eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.IsGammaVector.eq

-- The octahedral sphere
#check TopComb.LinkInequalities.isCrossPolytopeBoundary_octahedralSphere

/-- info: 'TopComb.LinkInequalities.isCrossPolytopeBoundary_octahedralSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.isCrossPolytopeBoundary_octahedralSphere

-- Lemma 4.1, the inequality
#check TopComb.LinkInequalities.coeff_link_add_link_le

/-- info: 'TopComb.LinkInequalities.coeff_link_add_link_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.coeff_link_add_link_le

-- Lemma 4.1, the equality case
#check TopComb.LinkInequalities.link_add_link_eq_iff

/-- info: 'TopComb.LinkInequalities.link_add_link_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.link_add_link_eq_iff

-- Lemma 4.2
#check TopComb.LinkInequalities.exists_disjoint_facet

/-- info: 'TopComb.LinkInequalities.exists_disjoint_facet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_disjoint_facet

-- Lemma 4.3, quoted in the paper
#check TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le

/-- info: 'TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le

-- Half-integral perfect matchings and odd cycles
#check TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles

/-- info: 'TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles

-- The sums over the edges at a vertex
#check TopComb.LinkInequalities.IsHalfIntegralPerfectMatching.sum_edges

/-- info: 'TopComb.LinkInequalities.IsHalfIntegralPerfectMatching.sum_edges' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.IsHalfIntegralPerfectMatching.sum_edges

-- Observation 5.1
#check TopComb.LinkInequalities.HasAdjacentFacets.exists_ne_of_coloring

/-- info: 'TopComb.LinkInequalities.HasAdjacentFacets.exists_ne_of_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.HasAdjacentFacets.exists_ne_of_coloring

-- Section 5, the inequality for balanced polytopes
#check TopComb.LinkInequalities.coeff_sum_link_le_of_coloring

/-- info: 'TopComb.LinkInequalities.coeff_sum_link_le_of_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.coeff_sum_link_le_of_coloring

-- The equality case for balanced polytopes
#check TopComb.LinkInequalities.sum_link_eq_iff_of_coloring

/-- info: 'TopComb.LinkInequalities.sum_link_eq_iff_of_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.sum_link_eq_iff_of_coloring

-- Section 5, the h-numbers of balanced polytopes
#check TopComb.LinkInequalities.hNumber_le_of_coloring

/-- info: 'TopComb.LinkInequalities.hNumber_le_of_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinkInequalities.hNumber_le_of_coloring
