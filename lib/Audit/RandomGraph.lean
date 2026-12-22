import TopComb.Probability.RandomGraph.Basic
import TopComb.Probability.RandomGraph.Restrict
import TopComb.Probability.RandomGraph.Tail
import TopComb.Probability.RandomGraph.InducedCopies
import TopComb.Probability.RandomGraph.Janson
import TopComb.Probability.RandomGraph.MomentTail
/-! # Axiom audit of the library: random graphs

Prints the main results of `TopComb/Probability/RandomGraph/` (superpolynomially small sequences,
"with high / overwhelming probability", union bounds, restriction and independence for
independent-edge random graphs, disconnection bounds, a lower tail for independent types, induced
copies of a balanced graph without vertices adjacent to all of one of two given sets, the Harris
and Janson inequalities, upper tails by high moments and clique counts) and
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

#check TopComb.RandomGraph.tendsto_natCast_rpow_neg

/-- info: 'TopComb.RandomGraph.tendsto_natCast_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_natCast_rpow_neg

#check TopComb.RandomGraph.card_pairsIn

/-- info: 'TopComb.RandomGraph.card_pairsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pairsIn

#check TopComb.RandomGraph.real_forall_mem_edgeSet

/-- info: 'TopComb.RandomGraph.real_forall_mem_edgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_forall_mem_edgeSet

#check TopComb.RandomGraph.real_induced

/-- info: 'TopComb.RandomGraph.real_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_induced

#check TopComb.RandomGraph.real_induced_adj

/-- info: 'TopComb.RandomGraph.real_induced_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_induced_adj

#check TopComb.RandomGraph.real_induced_inter_of_card_le_one

/-- info: 'TopComb.RandomGraph.real_induced_inter_of_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_induced_inter_of_card_le_one

#check TopComb.RandomGraph.integral_copyCount

/-- info: 'TopComb.RandomGraph.integral_copyCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_copyCount

#check TopComb.RandomGraph.integral_badCount_le

/-- info: 'TopComb.RandomGraph.integral_badCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_badCount_le

#check TopComb.RandomGraph.variance_copyCount_le

/-- info: 'TopComb.RandomGraph.variance_copyCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.variance_copyCount_le

#check TopComb.RandomGraph.sum_overlap_copy_le

/-- info: 'TopComb.RandomGraph.sum_overlap_copy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_overlap_copy_le

#check TopComb.RandomGraph.whp_exists_induced_free

/-- info: 'TopComb.RandomGraph.whp_exists_induced_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_exists_induced_free

#check TopComb.RandomGraph.bwt_mul_bwt

/-- info: 'TopComb.RandomGraph.bwt_mul_bwt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bwt_mul_bwt

#check TopComb.RandomGraph.harris_indicator

/-- info: 'TopComb.RandomGraph.harris_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.harris_indicator

#check TopComb.RandomGraph.sum_indicator_mul_eq_of_sdiff

/-- info: 'TopComb.RandomGraph.sum_indicator_mul_eq_of_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_indicator_mul_eq_of_sdiff

#check TopComb.RandomGraph.janson_key

/-- info: 'TopComb.RandomGraph.janson_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.janson_key

#check TopComb.RandomGraph.real_evCount_le_sub_le

/-- info: 'TopComb.RandomGraph.real_evCount_le_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_evCount_le_sub_le

#check TopComb.RandomGraph.real_evCount_le_half_le

/-- info: 'TopComb.RandomGraph.real_evCount_le_half_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_evCount_le_half_le

#check TopComb.RandomGraph.sum_indicator_mul_evCount_pow_le

/-- info: 'TopComb.RandomGraph.sum_indicator_mul_evCount_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_indicator_mul_evCount_pow_le

#check TopComb.RandomGraph.integral_evCount_pow_le

/-- info: 'TopComb.RandomGraph.integral_evCount_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_evCount_pow_le

#check TopComb.RandomGraph.wop_evCount_le

/-- info: 'TopComb.RandomGraph.wop_evCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.wop_evCount_le

#check TopComb.RandomGraph.WOP.finset_forall

/-- info: 'TopComb.RandomGraph.WOP.finset_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WOP.finset_forall

#check TopComb.RandomGraph.wop_cliqueCount_le

/-- info: 'TopComb.RandomGraph.wop_cliqueCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.wop_cliqueCount_le
