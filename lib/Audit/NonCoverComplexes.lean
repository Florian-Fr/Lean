import TopComb.Leray.RainbowCovers

/-! # Axiom audit of the library: collapsibility of non-cover complexes of graphs

Source: I. Choi, J. Kim, B. Park, *Collapsibility of non-cover complexes of graphs*,
arXiv:1904.10320. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/NonCoverComplexes.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.3: the non-cover complex of a graph without isolated vertices.
#check TopComb.Leray.isCollapsible_nonCoverComplex

/-- info: 'TopComb.Leray.isCollapsible_nonCoverComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_nonCoverComplex

-- Corollary 3.1: every graph, with the weak independent domination number.
#check TopComb.Leray.isCollapsible_nonCoverComplex_weak

/-- info: 'TopComb.Leray.isCollapsible_nonCoverComplex_weak' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_nonCoverComplex_weak

-- Section 3: the two domination numbers agree without isolated vertices.
#check TopComb.Domination.weakIndepDominationNumber_eq

/-- info: 'TopComb.Domination.weakIndepDominationNumber_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Domination.weakIndepDominationNumber_eq

-- The convention `iγ(G) = ∞` for graphs with an isolated vertex.
#check TopComb.Domination.indepDominationNumber_eq_top_iff

/-- info: 'TopComb.Domination.indepDominationNumber_eq_top_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Domination.indepDominationNumber_eq_top_iff

-- Introduction: the non-cover complex is the Alexander dual of the independence complex.
#check TopComb.Leray.alexanderDual_indepSets

/-- info: 'TopComb.Leray.alexanderDual_indepSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.alexanderDual_indepSets

-- Section 3: the non-cover complex is Leray.
#check TopComb.Leray.isLeray_nonCoverComplex

/-- info: 'TopComb.Leray.isLeray_nonCoverComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_nonCoverComplex

-- Statement (1.1): vanishing homology of the non-cover complex.
#check TopComb.Leray.acyc_nonCoverComplex

/-- info: 'TopComb.Leray.acyc_nonCoverComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.acyc_nonCoverComplex

-- Theorem 1.1: homological connectivity of the independence complex.
#check TopComb.Leray.acyc_indepSets

/-- info: 'TopComb.Leray.acyc_indepSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.acyc_indepSets

-- A colorful Helly theorem for collapsible complexes, used for Corollary 3.2.
#check TopComb.Leray.IsCollapsible.exists_union_image_mem

/-- info: 'TopComb.Leray.IsCollapsible.exists_union_image_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_union_image_mem

-- Corollary 3.2: rainbow covers.
#check TopComb.Leray.exists_isRainbow_isVertexCover_of_forall

/-- info: 'TopComb.Leray.exists_isRainbow_isVertexCover_of_forall' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isRainbow_isVertexCover_of_forall

-- Corollary 3.2 with the weak independent domination number.
#check TopComb.Leray.exists_isRainbow_isVertexCover_of_forall_weak

/-- info: 'TopComb.Leray.exists_isRainbow_isVertexCover_of_forall_weak' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isRainbow_isVertexCover_of_forall_weak

-- Corollary 3.3: rainbow covers for families of covers.
#check TopComb.Leray.exists_isRainbow_isVertexCover

/-- info: 'TopComb.Leray.exists_isRainbow_isVertexCover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isRainbow_isVertexCover

-- Corollary 3.3 with the weak independent domination number.
#check TopComb.Leray.exists_isRainbow_isVertexCover_weak

/-- info: 'TopComb.Leray.exists_isRainbow_isVertexCover_weak' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isRainbow_isVertexCover_weak

-- Example 3.4: the independent domination number of the cycle with `3k` vertices.
#check TopComb.Leray.indepDominationNumber_cycleGraph

/-- info: 'TopComb.Leray.indepDominationNumber_cycleGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.indepDominationNumber_cycleGraph

-- Example 3.4: `2k - 1` covers of this cycle without a rainbow cover.
#check TopComb.Leray.exists_cover_cycleGraph

/-- info: 'TopComb.Leray.exists_cover_cycleGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_cover_cycleGraph
