import TopComb.BannerComplexes.PseudomanifoldGraphs

/-! # Axiom audit of the library: the graphs of banner pseudomanifolds

Source: A. Björner, K. Vorwerk, *On the connectivity of manifold graphs*, arXiv:1207.5381. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/BannerPseudomanifolds.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

open TopComb.BannerComplexes

-- Theorem 1.1.
#check isVertexConnected_of_isNormalPseudomanifold

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_of_isNormalPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_of_isNormalPseudomanifold

-- Theorem 1.1 without a condition on the links.
#check isVertexConnected_of_isPseudomanifold

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_of_isPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_of_isPseudomanifold

-- Theorem 4.1.
#check isVertexConnected_of_isPureBanner

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_of_isPureBanner'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_of_isPureBanner

-- Proposition 3.2.
#check isVertexConnected_two_mul_of_isFlag

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_two_mul_of_isFlag'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_two_mul_of_isFlag

-- Section 1, the theorem of Barnette for normal simplicial pseudomanifolds.
#check isVertexConnected_succ_of_isNormalPseudomanifold

/-- info:
  'TopComb.BannerComplexes.isVertexConnected_succ_of_isNormalPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isVertexConnected_succ_of_isNormalPseudomanifold

-- Proposition 3.7.
#check IsPureBanner.link_singleton

/-- info:
  'TopComb.BannerComplexes.IsPureBanner.link_singleton'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.IsPureBanner.link_singleton

-- Section 3, flag complexes are banner.
#check isPureBanner_of_isFlag

/-- info:
  'TopComb.BannerComplexes.isPureBanner_of_isFlag'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.isPureBanner_of_isFlag

-- Section 5, the range of the banner number.
#check pureBannerNumber_le

/-- info:
  'TopComb.BannerComplexes.pureBannerNumber_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.pureBannerNumber_le

-- Section 5, banner number zero.
#check pureBannerNumber_eq_zero_iff

/-- info:
  'TopComb.BannerComplexes.pureBannerNumber_eq_zero_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BannerComplexes.pureBannerNumber_eq_zero_iff
