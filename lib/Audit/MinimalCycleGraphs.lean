import TopComb.BannerComplexes.BettiTables
import TopComb.BannerComplexes.PseudomanifoldGraphs

/-! # Axiom audit of the library: the graphs of minimal cycles

Source: K. A. Adiprasito, A. Goodarzi, M. Varbaro, *Connectivity of pseudomanifold graphs from an
algebraic point of view*, arXiv:1409.6657. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/MinimalCycleGraphs.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

open TopComb.BannerComplexes

-- Theorem 12.
#check IsMinimalCycleComplex.isVertexConnected

/-- info:
  'TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected

-- Corollary 13, banner complexes.
#check IsMinimalCycleComplex.isVertexConnected_of_isBanner

/-- info:
  'TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isBanner'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isBanner

-- Corollary 13, flag complexes.
#check IsMinimalCycleComplex.isVertexConnected_of_isFlag

/-- info:
  'TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isFlag'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isFlag

-- Theorem 6.
#check isVertexConnected_of_hasProperty

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_of_hasProperty'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_of_hasProperty

-- Proposition 1.
#check vertexConnectivity_add_rowLength

/-- info:
  'TopComb.BannerComplexes.vertexConnectivity_add_rowLength'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.vertexConnectivity_add_rowLength

-- Proposition 1, criterion.
#check isVertexConnected_iff_rowLength

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_iff_rowLength'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_iff_rowLength

-- Proposition 4.
#check add_rowLength_two_le

/-- info:
  'TopComb.BannerComplexes.add_rowLength_two_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.add_rowLength_two_le

-- Lemma 9, banner complexes.
#check two_mul_le_card_of_not_acyc

/-- info:
  'TopComb.BannerComplexes.two_mul_le_card_of_not_acyc'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.two_mul_le_card_of_not_acyc

-- Lemma 9, complexes with banner links.
#check le_card_of_not_acyc_of_links

/-- info:
  'TopComb.BannerComplexes.le_card_of_not_acyc_of_links'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.le_card_of_not_acyc_of_links

-- Section 4, pseudomanifolds are minimal cycles.
#check isMinimalCycleComplex_of_isPseudomanifold

/-- info:
  'TopComb.BannerComplexes.isMinimalCycleComplex_of_isPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isMinimalCycleComplex_of_isPseudomanifold
