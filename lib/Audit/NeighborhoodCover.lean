import TopComb.Combinatorics.NeighborhoodCover
import TopComb.Combinatorics.NeighborhoodCoverSharp

/-! # Axiom audit of the library: covering a graph by the neighborhoods of `k` vertices

Source: J. Pach, *How large part of a graph can be covered by the neighborhoods of k vertices?*,
arXiv:2604.27639. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/NeighborhoodCover.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1: average degree `c n`, vertices possibly with repetitions.
#check TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset

/-- info: 'TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset

-- Theorem 1 for average degree at least `c n`.
#check TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset_of_le

/-- info: 'TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset_of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset_of_le

-- Theorem 1 with distinct vertices.
#check TopComb.NeighborhoodCover.exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset

/-- info: 'TopComb.NeighborhoodCover.exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset

-- Lemma 2: the inequality in one variable.
#check TopComb.NeighborhoodCover.min_le_add_mul_geom_sum

/-- info: 'TopComb.NeighborhoodCover.min_le_add_mul_geom_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.min_le_add_mul_geom_sum

-- Tightness of the bound (abstract).
#check TopComb.NeighborhoodCover.eventually_exists_card_biUnion_neighborFinset_le

/-- info: 'TopComb.NeighborhoodCover.eventually_exists_card_biUnion_neighborFinset_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.eventually_exists_card_biUnion_neighborFinset_le

-- First example of the introduction: a random graph.
#check TopComb.NeighborhoodCover.eventually_exists_random_cover_le

/-- info: 'TopComb.NeighborhoodCover.eventually_exists_random_cover_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.eventually_exists_random_cover_le

-- Second example of the introduction: a clique and isolated vertices.
#check TopComb.NeighborhoodCover.eventually_exists_clique_cover_le

/-- info: 'TopComb.NeighborhoodCover.eventually_exists_clique_cover_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodCover.eventually_exists_clique_cover_le

-- The tail bound for events on disjoint blocks.
#check TopComb.FiniteSample.bernoulliProb_le_card_filter_le

/-- info: 'TopComb.FiniteSample.bernoulliProb_le_card_filter_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.bernoulliProb_le_card_filter_le
