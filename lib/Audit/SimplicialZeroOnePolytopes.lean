import TopComb.Polytopes.KaibelPokuttaTypes

/-! # Axiom audit of the library: simplicial 0/1-polytopes with many vertices

Source: V. Kaibel, S. Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for
Simplicial 0/1-Polytopes*, arXiv:2606.31640. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/SimplicialZeroOnePolytopes.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Theorem 3.1: the counterexample.
#check TopComb.Polytopes.KaibelPokutta.counterexample_spec

/-- info: 'TopComb.Polytopes.KaibelPokutta.counterexample_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.counterexample_spec

-- Question 1.1 and Theorem 3.1: the negative answer.
#check TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope

/-- info: 'TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope

-- Theorem 3.1: the four vertices without an opposite vertex.
#check TopComb.Polytopes.KaibelPokutta.antipode_mem_iff

/-- info: 'TopComb.Polytopes.KaibelPokutta.antipode_mem_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.antipode_mem_iff

-- Theorem 3.1: the number of facets.
#check TopComb.Polytopes.KaibelPokutta.ncard_facets_counterexample

/-- info: 'TopComb.Polytopes.KaibelPokutta.ncard_facets_counterexample' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.ncard_facets_counterexample

-- Question 1.1: the two forms of the question are equivalent.
#check TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode

-- Proposition 2.1: the bound for the number of vertices.
#check TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le

-- Proposition 2.1: the case of equality.
#check TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces

-- Section 2: the barycenter of the vertices.
#check TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq

-- Section 2: the center of the cube is an interior point.
#check TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior

-- Section 2: opposite vertices are not adjacent.
#check TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode

/-- info: 'TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode

-- Lemma 4.2: centrally symmetric polytopes with `2 d` vertices.
#check TopComb.Polytopes.affinelyIsomorphic_crosspolytope

/-- info: 'TopComb.Polytopes.affinelyIsomorphic_crosspolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affinelyIsomorphic_crosspolytope

-- Remark 3.2: the exchange of one coordinate.
#check TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap

/-- info: 'TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap

-- Remark 3.3: the f-vector.
#check TopComb.Polytopes.KaibelPokutta.fVector_counterexample

/-- info: 'TopComb.Polytopes.KaibelPokutta.fVector_counterexample' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.fVector_counterexample

-- Remark 3.3: the h-vector.
#check TopComb.Polytopes.KaibelPokutta.hVector_counterexample

/-- info: 'TopComb.Polytopes.KaibelPokutta.hVector_counterexample' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.hVector_counterexample

-- Remark 3.3: the five pairs of opposite vertices.
#check TopComb.Polytopes.KaibelPokutta.vertices_eq_antipode_iff

/-- info: 'TopComb.Polytopes.KaibelPokutta.vertices_eq_antipode_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.vertices_eq_antipode_iff

-- Remark 3.3: the graph.
#check TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj

/-- info: 'TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj

-- Theorem 4.3 and Table 3: the five polytopes.
#check TopComb.Polytopes.KaibelPokutta.tablePolytope_spec

/-- info: 'TopComb.Polytopes.KaibelPokutta.tablePolytope_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.tablePolytope_spec

-- Theorem 4.3 and Table 3: inequivalence under the symmetries of the cube.
#check TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff

/-- info: 'TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff

-- Table 3: the counterexample is equivalent to the fourth polytope.
#check TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample

/-- info: 'TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample

-- Section 4: the two combinatorial types.
#check TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff

/-- info: 'TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff

-- Table 2: the numbers of facets.
#check TopComb.Polytopes.KaibelPokutta.ncard_facets_tablePolytope

/-- info: 'TopComb.Polytopes.KaibelPokutta.ncard_facets_tablePolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.ncard_facets_tablePolytope

-- Table 2: the f-vectors.
#check TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope

/-- info: 'TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope

-- Table 2: the h-vectors.
#check TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope

/-- info: 'TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope

-- The certificate for the facets.
#check TopComb.Polytopes.isSimplicialFacetSystem_of_check

/-- info: 'TopComb.Polytopes.isSimplicialFacetSystem_of_check' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isSimplicialFacetSystem_of_check

-- The facets of a simplicial polytope from a list.
#check TopComb.Polytopes.IsSimplicialFacetSystem.isFacet_iff

/-- info: 'TopComb.Polytopes.IsSimplicialFacetSystem.isFacet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimplicialFacetSystem.isFacet_iff
