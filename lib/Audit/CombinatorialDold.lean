import TopComb.Index.CombinatorialDold
import TopComb.LefschetzFixedPoint.JoinChainMaps

/-! # Axiom audit of the library: the combinatorial Dold theorem

Source: P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*,
arXiv:2612.13068. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/CombinatorialDold.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.3: the combinatorial Dold theorem for `ℤ/p`.
#check TopComb.not_exists_equivariant_simplicialMap_zmod

/-- info: 'TopComb.not_exists_equivariant_simplicialMap_zmod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_equivariant_simplicialMap_zmod

-- Theorem 1.3 for all finite groups with more than one element.
#check TopComb.not_exists_equivariant_simplicialMap

/-- info: 'TopComb.not_exists_equivariant_simplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_equivariant_simplicialMap

-- Lemma 3.1: Lefschetz numbers of chain maps of cones.
#check TopComb.chainLefschetzNumber_eq_one_of_cone

/-- info: 'TopComb.chainLefschetzNumber_eq_one_of_cone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainLefschetzNumber_eq_one_of_cone

-- Proposition 3.2: the obstruction for joins of copies of a group.
#check TopComb.not_exists_equivariant_chainMap_join

/-- info: 'TopComb.not_exists_equivariant_chainMap_join' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_equivariant_chainMap_join

-- Lemma 3.3: cycles supported on the larger simplices of the pairs.
#check TopComb.PosetMatching.IsGradient.eq_zero_of_map_eq_zero

/-- info: 'TopComb.PosetMatching.IsGradient.eq_zero_of_map_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsGradient.eq_zero_of_map_eq_zero

-- Lemma 3.4: the boundary of a critical chain.
#check TopComb.PosetMatching.IsGradient.map_criticalChain_apply

/-- info: 'TopComb.PosetMatching.IsGradient.map_criticalChain_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsGradient.map_criticalChain_apply

-- Lemma 3.5: the acyclicity lemma with critical chains.
#check TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain

/-- info: 'TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain

-- Lemma 3.5: every cycle is a boundary.
#check TopComb.PosetMatching.IsGradient.acyc

/-- info: 'TopComb.PosetMatching.IsGradient.acyc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsGradient.acyc

-- Gradient vector fields and acyclic matchings.
#check TopComb.PosetMatching.isGradient_iff_isAcyclic

/-- info: 'TopComb.PosetMatching.isGradient_iff_isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isGradient_iff_isAcyclic

-- Discrete vector fields as sets of pairs.
#check TopComb.PosetMatching.existsUnique_pairs_eq_iff

/-- info: 'TopComb.PosetMatching.existsUnique_pairs_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.existsUnique_pairs_eq_iff

-- The homology of combinatorially `n`-connected complexes.
#check TopComb.IsCombinatoriallyConnected.isAcyclicBelow

/-- info: 'TopComb.IsCombinatoriallyConnected.isAcyclicBelow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCombinatoriallyConnected.isAcyclicBelow

-- Equivariant chain maps into complexes with vanishing homology.
#check TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap

/-- info: 'TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap
