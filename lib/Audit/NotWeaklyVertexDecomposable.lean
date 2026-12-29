import TopComb.Polytopes.NotWeaklyVertexDecomposable

/-! # Axiom audit of the library: simplicial polytopes that are not weakly vertex-decomposable

The theorems of J. A. De Loera and S. Klee, *Not all simplicial polytopes are weakly
vertex-decomposable* (arXiv:1203.1676). Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/NotWeaklyVertexDecomposable.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Theorem 3.1
#check TopComb.Polytopes.polar_transportationPolytope_even

/-- info: 'TopComb.Polytopes.polar_transportationPolytope_even' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.polar_transportationPolytope_even

-- Theorem 3.2
#check TopComb.Polytopes.polar_transportationPolytope_odd

/-- info: 'TopComb.Polytopes.polar_transportationPolytope_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.polar_transportationPolytope_odd

-- Both theorems, for all p, q ≥ 2
#check TopComb.Polytopes.polar_transportationPolytope_two

/-- info: 'TopComb.Polytopes.polar_transportationPolytope_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.polar_transportationPolytope_two

-- The polar polytopes exist in ℝ^(p + q)
#check TopComb.Polytopes.exists_polar_transportationPolytope_two

/-- info: 'TopComb.Polytopes.exists_polar_transportationPolytope_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_polar_transportationPolytope_two

-- Examples in every dimension d ≥ 4
#check TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable

/-- info: 'TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable

-- Proof of Theorem 3.1, the boundary complex
#check TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex

/-- info: 'TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex

-- Proof of Theorem 3.1, the complex is not weakly vertex-decomposable
#check TopComb.not_isWeaklyVertexDecomposable_twoRowComplex

/-- info: 'TopComb.not_isWeaklyVertexDecomposable_twoRowComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isWeaklyVertexDecomposable_twoRowComplex

-- The dimension of the transportation polytopes
#check TopComb.Polytopes.affineDim_transportationPolytope_two

/-- info: 'TopComb.Polytopes.affineDim_transportationPolytope_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affineDim_transportationPolytope_two

-- The facets of the transportation polytopes
#check TopComb.Polytopes.facets_transportationPolytope_two

/-- info: 'TopComb.Polytopes.facets_transportationPolytope_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.facets_transportationPolytope_two

-- Weak decomposability does not depend on the labels
#check TopComb.isWeaklyDecomposable_map_iff

/-- info: 'TopComb.isWeaklyDecomposable_map_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeaklyDecomposable_map_iff

-- The boundary of a simplex is weakly vertex-decomposable
#check TopComb.isWeaklyDecomposable_simplexBoundary

/-- info: 'TopComb.isWeaklyDecomposable_simplexBoundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeaklyDecomposable_simplexBoundary
