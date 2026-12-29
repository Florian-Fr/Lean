import TopComb.Polytopes.StackedBettiNumbers

/-! # Axiom audit of the library: Betti numbers of stacked polytopes

Source: S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked
polytope*, arXiv:0902.2444. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/StackedPolytopes.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Section 1: the numbers `b_k` are the Betti numbers `β_{k-1,k}` for `k ≥ 1`.
#check TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti

/-- info: 'TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti

-- Section 2: a complex and its graph have the same numbers `b_k`.
#check TopComb.ComplexSums.specialBetti_eq_oneSkeleton

/-- info: 'TopComb.ComplexSums.specialBetti_eq_oneSkeleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexSums.specialBetti_eq_oneSkeleton

-- Proposition 2.3: the graph of a `t`-connected sum of complexes for `t ≥ 3`.
#check TopComb.ComplexSums.IsIteratedConnectedSum.oneSkeleton

/-- info: 'TopComb.ComplexSums.IsIteratedConnectedSum.oneSkeleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexSums.IsIteratedConnectedSum.oneSkeleton

-- Lemma 3.1: the numbers `c_k` of a connected sum.
#check TopComb.GraphSums.IsConnectedSum.componentSum_eq

/-- info: 'TopComb.GraphSums.IsConnectedSum.componentSum_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.IsConnectedSum.componentSum_eq

-- Theorem 3.2: the numbers `b_k` of a connected sum.
#check TopComb.GraphSums.IsConnectedSum.specialBetti_eq

/-- info: 'TopComb.GraphSums.IsConnectedSum.specialBetti_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.IsConnectedSum.specialBetti_eq

-- Corollary 3.3: independence of the choices.
#check TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq

/-- info: 'TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq

-- Corollary 3.4: the numbers `b_k` of a connected sum of complexes for `t ≥ 3`.
#check TopComb.ComplexSums.IsConnectedSum.specialBetti_eq

/-- info: 'TopComb.ComplexSums.IsConnectedSum.specialBetti_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexSums.IsConnectedSum.specialBetti_eq

-- Theorem 3.5: connected sums of complete graphs.
#check TopComb.GraphSums.specialBetti_of_complete

/-- info: 'TopComb.GraphSums.specialBetti_of_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.specialBetti_of_complete

-- Corollary 3.6: trees.
#check TopComb.GraphSums.specialBetti_of_isTree

/-- info: 'TopComb.GraphSums.specialBetti_of_isTree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.specialBetti_of_isTree

-- Corollary 3.7: `n`-gons.
#check TopComb.GraphSums.specialBetti_of_iso_cycleGraph

/-- info: 'TopComb.GraphSums.specialBetti_of_iso_cycleGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphSums.specialBetti_of_iso_cycleGraph

-- Section 3: attaching a simplex is a connected sum.
#check TopComb.Polytopes.IsFacetGluing.isConnectedSum

/-- info: 'TopComb.Polytopes.IsFacetGluing.isConnectedSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFacetGluing.isConnectedSum

-- Section 3: the boundary complex of a stacked polytope is an iterated connected sum.
#check TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum

/-- info: 'TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum

-- Theorem 3.9, `d ≥ 3`: the numbers `b_k` of a stacked polytope.
#check TopComb.Polytopes.IsStackedPolytope.specialBetti_eq

/-- info: 'TopComb.Polytopes.IsStackedPolytope.specialBetti_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.specialBetti_eq

-- Theorem 3.9, `d = 2`.
#check TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two

/-- info: 'TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two

-- Formula (3), `d ≥ 3`: the Betti numbers `β_{k-1,k}` of a stacked polytope over every field.
#check TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq

/-- info: 'TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq

-- The Betti numbers `β_{k-1,k}` for `d = 2`.
#check TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two

/-- info: 'TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two

-- The definition of attached simplices and points beyond a facet.
#check TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing

/-- info: 'TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing

-- Points beyond a facet give stacked polytopes.
#check TopComb.Polytopes.IsStackedPolytope.convexHull_insert

/-- info: 'TopComb.Polytopes.IsStackedPolytope.convexHull_insert' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsStackedPolytope.convexHull_insert
