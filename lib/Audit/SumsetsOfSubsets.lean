import TopComb.PolynomialMethod.SumsetsOfSubsets

/-! # Axiom audit of the library: sumsets as unions of sumsets of small subsets

Source: J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Discrete Analysis 2017:14,
arXiv:1612.01929. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SumsetsOfSubsets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The theorem in the abstract.
#check TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow

/-- info: 'TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow

-- Theorem 1.
#check TopComb.PolynomialMethod.exists_add_union_add_eq

/-- info: 'TopComb.PolynomialMethod.exists_add_union_add_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_add_union_add_eq

-- The estimate of the number of monomials.
#check TopComb.PolynomialMethod.exists_threeMonomialCount_le

/-- info: 'TopComb.PolynomialMethod.exists_threeMonomialCount_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_threeMonomialCount_le

-- Corollary 2.
#check TopComb.PolynomialMethod.exists_add_self_eq

/-- info: 'TopComb.PolynomialMethod.exists_add_self_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_add_self_eq

-- Corollary 3, sets without three-term progressions.
#check TopComb.PolynomialMethod.card_le_of_threeAPFree

/-- info: 'TopComb.PolynomialMethod.card_le_of_threeAPFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.card_le_of_threeAPFree

-- Corollary 4, multi-coloured sum-free sets.
#check TopComb.PolynomialMethod.card_le_of_add_eq_add

/-- info: 'TopComb.PolynomialMethod.card_le_of_add_eq_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.card_le_of_add_eq_add

-- Theorem 5, the theorem of Meshulam.
#check TopComb.exists_lines_isLeadingPosition

/-- info: 'TopComb.exists_lines_isLeadingPosition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lines_isLeadingPosition

-- The theorem of König used in the proof.
#check TopComb.exists_lines_and_matching

/-- info: 'TopComb.exists_lines_and_matching' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lines_and_matching
