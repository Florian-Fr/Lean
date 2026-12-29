import TopComb.CubeTilings.HighDimensions

/-! # Axiom audit of the library: tilings by unit cubes without two cubes that have a common facet

Source: J. C. Lagarias, P. W. Shor, *Keller's cube-tiling conjecture is false in high dimensions*,
Bull. Amer. Math. Soc. (N.S.) 27 (1992), 279–283, arXiv:math/9210222. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/KellerCubeTilings.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- The main result, tilings of `ℝ^n` for all `n ≥ 10`.
#check TopComb.CubeTilings.exists_isCubeTiling_noCommonFacet

/-- info: 'TopComb.CubeTilings.exists_isCubeTiling_noCommonFacet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_isCubeTiling_noCommonFacet

-- Theorem A, periodic tilings for `n = 10` and `n = 12`.
#check TopComb.CubeTilings.exists_periodic_tiling

/-- info: 'TopComb.CubeTilings.exists_periodic_tiling' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_periodic_tiling

-- Section 1, a tiling of the next dimension.
#check TopComb.CubeTilings.exists_isCubeTiling_succ

/-- info: 'TopComb.CubeTilings.exists_isCubeTiling_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_isCubeTiling_succ

-- Section 2, the criterion of Corrádi and Szabó.
#check TopComb.CubeTilings.exists_tiling_iff_exists_isNClique

/-- info: 'TopComb.CubeTilings.exists_tiling_iff_exists_isNClique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_tiling_iff_exists_isNClique

-- Section 2, tilings and cliques of the graph `G_n`.
#check TopComb.CubeTilings.isCubeTiling_halfIntegerSet_iff

/-- info: 'TopComb.CubeTilings.isCubeTiling_halfIntegerSet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.isCubeTiling_halfIntegerSet_iff

-- Section 2, tilings without common facets and cliques of the graph `G*_n`.
#check TopComb.CubeTilings.noCommonFacet_halfIntegerSet_iff

/-- info: 'TopComb.CubeTilings.noCommonFacet_halfIntegerSet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.noCommonFacet_halfIntegerSet_iff

-- Section 2, the size of a clique of `G_n`.
#check TopComb.CubeTilings.card_le_of_isClique

/-- info: 'TopComb.CubeTilings.card_le_of_isClique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.card_le_of_isClique

-- The claim in the proof of Theorem A, block substitution.
#check TopComb.CubeTilings.isClique_substitution

/-- info: 'TopComb.CubeTilings.isClique_substitution' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.isClique_substitution

-- A clique with `2^10` elements.
#check TopComb.CubeTilings.exists_isNClique_ten

/-- info: 'TopComb.CubeTilings.exists_isNClique_ten' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_isNClique_ten

-- A clique with `2^12` elements.
#check TopComb.CubeTilings.exists_isNClique_twelve

/-- info: 'TopComb.CubeTilings.exists_isNClique_twelve' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.exists_isNClique_twelve

-- Two cubes with a common facet.
#check TopComb.CubeTilings.haveCommonFacet_iff

/-- info: 'TopComb.CubeTilings.haveCommonFacet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeTilings.haveCommonFacet_iff
