import TopComb.Probability.RandomGraph.Basic
import TopComb.Probability.RandomGraph.Restrict
import TopComb.Probability.RandomGraph.Tail
/-! # Axiom audit of the library: random graphs

Prints the main results of `TopComb/Probability/RandomGraph/` (superpolynomially small sequences,
"with high / overwhelming probability", union bounds, restriction and independence for
independent-edge random graphs, disconnection bounds, a lower tail for independent types) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/RandomGraph.lean`. The file imports only the
modules of the results it checks (and, through them, the vendored PaperLib random-graph modules),
not the root `TopComb`. -/

#check TopComb.RandomGraph.SuperPolySmall.const_mul_pow

/-- info: 'TopComb.RandomGraph.SuperPolySmall.const_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.const_mul_pow

#check TopComb.RandomGraph.SuperPolySmall.add

/-- info: 'TopComb.RandomGraph.SuperPolySmall.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.add

#check TopComb.RandomGraph.SuperPolySmall.sum_card_le

/-- info: 'TopComb.RandomGraph.SuperPolySmall.sum_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.sum_card_le

#check TopComb.RandomGraph.SuperPolySmall.exp_neg_rpow

/-- info: 'TopComb.RandomGraph.SuperPolySmall.exp_neg_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.exp_neg_rpow

#check TopComb.RandomGraph.SuperPolySmall.tendsto_zero

/-- info: 'TopComb.RandomGraph.SuperPolySmall.tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.tendsto_zero

#check TopComb.RandomGraph.pw_coe

/-- info: 'TopComb.RandomGraph.pw_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pw_coe

#check TopComb.RandomGraph.pw_pow

/-- info: 'TopComb.RandomGraph.pw_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pw_pow

#check TopComb.RandomGraph.tendsto_pw

/-- info: 'TopComb.RandomGraph.tendsto_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_pw

#check TopComb.RandomGraph.eventually_one_sub_pw_pow_ge

/-- info: 'TopComb.RandomGraph.eventually_one_sub_pw_pow_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eventually_one_sub_pw_pow_ge

#check TopComb.RandomGraph.whp_iff_tendsto_zero

/-- info: 'TopComb.RandomGraph.whp_iff_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_iff_tendsto_zero

#check TopComb.RandomGraph.WOP.whp

/-- info: 'TopComb.RandomGraph.WOP.whp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WOP.whp

#check TopComb.RandomGraph.WOP.and

/-- info: 'TopComb.RandomGraph.WOP.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WOP.and

#check TopComb.RandomGraph.WOP.forall_of_card_le

/-- info: 'TopComb.RandomGraph.WOP.forall_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WOP.forall_of_card_le

#check TopComb.RandomGraph.WHP.and

/-- info: 'TopComb.RandomGraph.WHP.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WHP.and

#check TopComb.RandomGraph.WHP.mono

/-- info: 'TopComb.RandomGraph.WHP.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WHP.mono

#check TopComb.RandomGraph.map_comap_inhomogeneousRandomMeasure

/-- info: 'TopComb.RandomGraph.map_comap_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.map_comap_inhomogeneousRandomMeasure

#check TopComb.RandomGraph.real_induce_inhomogeneousRandomMeasure

/-- info: 'TopComb.RandomGraph.real_induce_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_induce_inhomogeneousRandomMeasure

#check TopComb.RandomGraph.inhomogeneousRandomMeasure_congr

/-- info: 'TopComb.RandomGraph.inhomogeneousRandomMeasure_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inhomogeneousRandomMeasure_congr

#check TopComb.RandomGraph.real_iInter_inhomogeneousRandomMeasure

/-- info: 'TopComb.RandomGraph.real_iInter_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_iInter_inhomogeneousRandomMeasure

#check TopComb.RandomGraph.real_forall_not_adj_inhomogeneousRandomMeasure

/-- info: 'TopComb.RandomGraph.real_forall_not_adj_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_forall_not_adj_inhomogeneousRandomMeasure

#check TopComb.RandomGraph.binomialRandom_real_not_connected_le

/-- info: 'TopComb.RandomGraph.binomialRandom_real_not_connected_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.binomialRandom_real_not_connected_le

#check TopComb.RandomGraph.real_not_connected_induce_le

/-- info: 'TopComb.RandomGraph.real_not_connected_induce_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_connected_induce_le

#check TopComb.RandomGraph.sum_prod_mul_ite_card_le_le

/-- info: 'TopComb.RandomGraph.sum_prod_mul_ite_card_le_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_prod_mul_ite_card_le_le

#check TopComb.RandomGraph.real_forall_not_common_adj_inhomogeneousRandomMeasure

/-- info: 'TopComb.RandomGraph.real_forall_not_common_adj_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_forall_not_common_adj_inhomogeneousRandomMeasure
