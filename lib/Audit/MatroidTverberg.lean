import TopComb.Tverberg.MatroidTverberg

/-! # Axiom audit of the library: A Tverberg type theorem for matroids

Source: I. Bárány, G. Kalai, R. Meshulam, *A Tverberg type theorem for matroids*,
arXiv:1607.01599. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/MatroidTverberg.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Claim 2: the connectivity of the deleted join of matroid complexes.
#check TopComb.connGE_matroidDeletedJoin

/-- info: 'TopComb.connGE_matroidDeletedJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_matroidDeletedJoin

-- Claim 2 without rounding.
#check TopComb.isConnBelow_matroidDeletedJoin

/-- info: 'TopComb.isConnBelow_matroidDeletedJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_matroidDeletedJoin

-- Corollary 3.
#check TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase

/-- info: 'TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase

-- Disjoint independent sets with a common image point for `q ^ 2` disjoint bases.
#check TopComb.exists_disjoint_indep_images_meet

/-- info: 'TopComb.exists_disjoint_indep_images_meet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_indep_images_meet

-- The theorem for a family of disjoint bases.
#check TopComb.exists_sqrt_div_two_le_and_hasTopologicalTverbergProperty

/-- info: 'TopComb.exists_sqrt_div_two_le_and_hasTopologicalTverbergProperty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sqrt_div_two_le_and_hasTopologicalTverbergProperty

-- Theorem 1 with a better constant.
#check TopComb.sqrt_disjointBaseNumber_div_two_le

/-- info: 'TopComb.sqrt_disjointBaseNumber_div_two_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrt_disjointBaseNumber_div_two_le

-- Theorem 1.
#check TopComb.sqrt_disjointBaseNumber_div_four_le

/-- info: 'TopComb.sqrt_disjointBaseNumber_div_four_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrt_disjointBaseNumber_div_four_le
