import TopComb.HammingBalls.RadonNumber
import TopComb.HammingBalls.PairVariants
import TopComb.HammingBalls.Piercing
import TopComb.HammingBalls.SequencesOfSets

/-! # Axiom audit of the library: pairs of points in Hamming spaces and Hamming balls

Source: N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
arXiv:2405.10275. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/HammingBallPairs.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.HammingBalls.hellyNumber_hammingBalls

/-- info: 'TopComb.HammingBalls.hellyNumber_hammingBalls' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.hellyNumber_hammingBalls

-- Theorem 1.2.
#check TopComb.HammingBalls.exists_card_le_iInter_eq

/-- info: 'TopComb.HammingBalls.exists_card_le_iInter_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_card_le_iInter_eq

-- Section 1.1, the Helly number of the convexity space.
#check TopComb.HammingBalls.hellyNumber_hammingConvexity

/-- info: 'TopComb.HammingBalls.hellyNumber_hammingConvexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.hellyNumber_hammingConvexity

-- Section 1.1, the Radon number of the convexity space.
#check TopComb.HammingBalls.radonNumber_hammingConvexity

/-- info: 'TopComb.HammingBalls.radonNumber_hammingConvexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.radonNumber_hammingConvexity

-- Proposition 1.4.
#check TopComb.HammingBalls.le_choose_of_mem_pairSizes

/-- info: 'TopComb.HammingBalls.le_choose_of_mem_pairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.le_choose_of_mem_pairSizes

-- Theorem 1.5.
#check TopComb.HammingBalls.isGreatest_pairSizes

/-- info: 'TopComb.HammingBalls.isGreatest_pairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.isGreatest_pairSizes

-- Theorem 1.6.
#check TopComb.HammingBalls.isGreatest_symmetricPairSizes

/-- info: 'TopComb.HammingBalls.isGreatest_symmetricPairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.isGreatest_symmetricPairSizes

-- The lower bound of Proposition 2.1.
#check TopComb.HammingBalls.two_pow_mem_pairSizes

/-- info: 'TopComb.HammingBalls.two_pow_mem_pairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.two_pow_mem_pairSizes

-- Claim 2.2, the inequality.
#check TopComb.HammingBalls.two_mul_diametricVolume_le

/-- info: 'TopComb.HammingBalls.two_mul_diametricVolume_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.two_mul_diametricVolume_le

-- Claim 2.2, the equality for even distances.
#check TopComb.HammingBalls.diametricVolume_succ_even

/-- info: 'TopComb.HammingBalls.diametricVolume_succ_even' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.diametricVolume_succ_even

-- Theorem 2.3.
#check TopComb.HammingBalls.sum_diametricVolume_div_le_one

/-- info: 'TopComb.HammingBalls.sum_diametricVolume_div_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.sum_diametricVolume_div_le_one

-- Theorem 2.3, the bound for `f(t, s; X)`.
#check TopComb.HammingBalls.mul_diametricVolume_le_of_mem_pairSizes

/-- info: 'TopComb.HammingBalls.mul_diametricVolume_le_of_mem_pairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.mul_diametricVolume_le_of_mem_pairSizes

-- Theorem 3.1.
#check TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool

/-- info: 'TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool

-- Theorem 3.1, the bound for `f'(t, s; {0, 1})`.
#check TopComb.HammingBalls.mul_diametricVolume_le_of_mem_symmetricPairSizes

/-- info: 'TopComb.HammingBalls.mul_diametricVolume_le_of_mem_symmetricPairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.mul_diametricVolume_le_of_mem_symmetricPairSizes

-- Section 3, pairs of points from binary codes.
#check TopComb.HammingBalls.card_mem_pairSizes_of_code

/-- info: 'TopComb.HammingBalls.card_mem_pairSizes_of_code' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.card_mem_pairSizes_of_code

-- Theorem 3.3.
#check TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes

/-- info: 'TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes

-- Theorem 3.4.
#check TopComb.HammingBalls.card_mul_sum_choose_le

/-- info: 'TopComb.HammingBalls.card_mul_sum_choose_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.card_mul_sum_choose_le

-- Theorem 4.1 (1).
#check TopComb.HammingBalls.exists_sq_mul_le_card_ball

/-- info: 'TopComb.HammingBalls.exists_sq_mul_le_card_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_sq_mul_le_card_ball

-- Theorem 4.1 (2).
#check TopComb.HammingBalls.exists_mul_le_card_ball

/-- info: 'TopComb.HammingBalls.exists_mul_le_card_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_mul_le_card_ball

-- Theorem 4.2 for finite `X`.
#check TopComb.HammingBalls.exists_piercing_of_finite

/-- info: 'TopComb.HammingBalls.exists_piercing_of_finite' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_piercing_of_finite

-- Theorem 4.2 for `q = t + 2`.
#check TopComb.HammingBalls.exists_piercing

/-- info: 'TopComb.HammingBalls.exists_piercing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_piercing

-- Section 4, the number `t + 2` cannot be replaced by `t + 1`.
#check TopComb.HammingBalls.exists_forall_card_ball_le

/-- info: 'TopComb.HammingBalls.exists_forall_card_ball_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_forall_card_ball_le

-- Lemma 4.3.
#check TopComb.HammingBalls.exists_covering_by_distance

/-- info: 'TopComb.HammingBalls.exists_covering_by_distance' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_covering_by_distance

-- Lemma 4.6 (1).
#check TopComb.HammingBalls.card_candidates_le

/-- info: 'TopComb.HammingBalls.card_candidates_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.card_candidates_le

-- N. Alon's theorem on sequences of sets.
#check TopComb.HammingBalls.card_le_choose_pow

/-- info: 'TopComb.HammingBalls.card_le_choose_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.card_le_choose_pow

-- Proposition 4.8.
#check TopComb.HammingBalls.exists_isGreatest_setPairSizes

/-- info: 'TopComb.HammingBalls.exists_isGreatest_setPairSizes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.exists_isGreatest_setPairSizes

-- Section 4, the value for `n = t + 1`.
#check TopComb.HammingBalls.isGreatest_setPairSizes_succ

/-- info: 'TopComb.HammingBalls.isGreatest_setPairSizes_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingBalls.isGreatest_setPairSizes_succ
