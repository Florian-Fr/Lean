import TopComb.Piercing.BoxTransversalBounds

/-! # Axiom audit of the library: point coverings of boxes

Source: A. Akopyan, *On Point Coverings of Boxes in `ℝ^d`*, arXiv:0706.3405. Each result is checked
to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/BoxTransversals.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- `f(n, d)` is finite.
#check TopComb.Piercing.bddAbove_piercingNumber

/-- info: 'TopComb.Piercing.bddAbove_piercingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.bddAbove_piercingNumber

-- `f(n, d)` is attained by a family with `ν(F) = n`, for `d ≥ 1`.
#check TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq

/-- info: 'TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq

-- `f(1, d) = 1`.
#check TopComb.Piercing.maxBoxPiercingNumber_one_left

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_one_left' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_one_left

-- `f(n, 1) = n`.
#check TopComb.Piercing.maxBoxPiercingNumber_one

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_one

-- First proposition: the recursion of Fon-Der-Flaass and Kostochka.
#check TopComb.Piercing.maxBoxPiercingNumber_succ_le

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_succ_le

-- First lemma: `f(n, d) ≤ n + log₂ n · f(n, d - 1)`.
#check TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul

-- Second lemma: boxes in the plane that meet one of two parallel lines.
#check TopComb.Piercing.piercingNumber_le_of_two_lines

/-- info: 'TopComb.Piercing.piercingNumber_le_of_two_lines' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.piercingNumber_le_of_two_lines

-- Second proposition: the recursion with three parts.
#check TopComb.Piercing.maxBoxPiercingNumber_two_le_add

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_two_le_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_two_le_add

-- Third proposition: `f(n, 2) ≤ n log_c n + n`.
#check TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add

-- Last remark and introduction: `f(n, 2) < n log_c n` for `n ≥ 5`.
#check TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb

-- An explicit bound for `n ≥ 2` and `d ≥ 2`.
#check TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow

/-- info: 'TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow

-- Last proposition: `f(n, d) < (log_c 2 + o(1)) n (log₂ n)^(d - 1)`.
#check TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt

/-- info: 'TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt
