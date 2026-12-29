import TopComb.Combinatorics.PartitePerfectMatching
import TopComb.Combinatorics.PartiteFractionalMatching

/-! # Axiom audit of the library: perfect matchings in `r`-partite `r`-graphs

Source: R. Aharoni, A. Georgakopoulos, P. Sprüssel, *Perfect matchings in r-partite r-graphs*,
arXiv:0911.4008. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/PartitePerfectMatching.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 2: two sides, one strict and one weak inequality.
#check TopComb.PartiteHypergraph.exists_isPerfectMatching

/-- info: 'TopComb.PartiteHypergraph.exists_isPerfectMatching' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartiteHypergraph.exists_isPerfectMatching

-- Theorem in the abstract: two strict inequalities.
#check TopComb.PartiteHypergraph.exists_isPerfectMatching_of_lt

/-- info: 'TopComb.PartiteHypergraph.exists_isPerfectMatching_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartiteHypergraph.exists_isPerfectMatching_of_lt

-- Example 1, first part: degrees equal to `n / 2` without a perfect matching.
#check TopComb.PartiteHypergraph.exists_degree_eq_half

/-- info: 'TopComb.PartiteHypergraph.exists_degree_eq_half' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartiteHypergraph.exists_degree_eq_half

-- Example 1, second part: degrees at least `n / 2 - 1` for all `r, n ≥ 1`.
#check TopComb.PartiteHypergraph.exists_half_le_degree_add_one

/-- info: 'TopComb.PartiteHypergraph.exists_half_le_degree_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartiteHypergraph.exists_half_le_degree_add_one

-- Theorem 3: perfect fractional matchings.
#check TopComb.PartiteHypergraph.exists_isPerfectFractionalMatching

/-- info: 'TopComb.PartiteHypergraph.exists_isPerfectFractionalMatching' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartiteHypergraph.exists_isPerfectFractionalMatching
