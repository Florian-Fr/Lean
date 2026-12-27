import TopComb.ManyMeasures.Fractions
import TopComb.ManyMeasures.FanTheorem
import TopComb.ManyMeasures.Optimality

/-! # Axiom audit of the library: convex partitions in which every part meets many measures

The main theorems of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part from
many measures*, arXiv:1710.05118. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ManyMeasures.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Common equipartition of `d` measures
#check TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq

-- Theorem 1.3
#check TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos

/-- info: 'TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos

-- Theorem 1.3 with prescribed measures
#check TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos_of_card_eq

/-- info: 'TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos_of_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos_of_card_eq

-- Density points and convex sets
#check TopComb.ManyMeasures.ae_forall_convex_measure_pos

/-- info: 'TopComb.ManyMeasures.ae_forall_convex_measure_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.ae_forall_convex_measure_pos

-- Theorem 1.4 for every number of parts
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one

-- Theorem 1.4
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one_of_prime_pow

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one_of_prime_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one_of_prime_pow

-- Theorem 1.5 for every number of parts
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum

-- Theorem 1.5
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum_of_prime_pow

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum_of_prime_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum_of_prime_pow

-- Theorem 1.6
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_first

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_first' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_first

-- Corollary 1.7
#check TopComb.ManyMeasures.exists_isConvexPartition_card_pos_of_measure_univ_eq

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_pos_of_measure_univ_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_pos_of_measure_univ_eq

-- Theorem 1.8
#check TopComb.ManyMeasures.exists_measures_forall_isConvexPartition_card_pos_le

/-- info: 'TopComb.ManyMeasures.exists_measures_forall_isConvexPartition_card_pos_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_measures_forall_isConvexPartition_card_pos_le

-- Bound for the sum over all parts
#check TopComb.ManyMeasures.sum_card_skewBallMeasure_pos_le

/-- info: 'TopComb.ManyMeasures.sum_card_skewBallMeasure_pos_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.sum_card_skewBallMeasure_pos_le

-- Theorem 1.9
#check TopComb.ManyMeasures.exists_isConvexPartition_card_fraction

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_fraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_fraction

-- Bound for the fraction in Theorem 1.9
#check TopComb.ManyMeasures.div_le_fraction

/-- info: 'TopComb.ManyMeasures.div_le_fraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.div_le_fraction

-- Theorem 1.10, first part
#check TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction

-- Theorem 1.10, second part
#check TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast

/-- info: 'TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast
