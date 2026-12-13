import TopComb.Simplicial.GapCriterion
import TopComb.Probability.RandomGraph.Spectral
/-! # Axiom audit of the library: spectral gaps of random graphs

Prints the main results of `TopComb/Simplicial/GapCriterion.lean` and
`TopComb/Probability/RandomGraph/Spectral.lean` (the gap criterion, the gap from the operator norm
of `A − P`, and the spectral gaps of independent-edge random graphs, of `G(m, p)` and of random
bipartite graphs) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/RandomGraphSpectral.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

#check @TopComb.Spectral.hasGap_of_split
/-- info: 'TopComb.Spectral.hasGap_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_of_split

#check @TopComb.RandomGraph.quadForm_le_opNorm
/-- info: 'TopComb.RandomGraph.quadForm_le_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.quadForm_le_opNorm

#check @TopComb.RandomGraph.hasGap_of_opNorm
/-- info: 'TopComb.RandomGraph.hasGap_of_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hasGap_of_opNorm

#check @TopComb.RandomGraph.real_deg_le_half_le
/-- info: 'TopComb.RandomGraph.real_deg_le_half_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_deg_le_half_le

#check @TopComb.RandomGraph.real_deg_lt_le
/-- info: 'TopComb.RandomGraph.real_deg_lt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_deg_lt_le

#check @TopComb.RandomGraph.real_not_hasGap_le
/-- info: 'TopComb.RandomGraph.real_not_hasGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_hasGap_le

#check @TopComb.RandomGraph.binomialRandom_real_not_hasGap_le
/-- info: 'TopComb.RandomGraph.binomialRandom_real_not_hasGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.binomialRandom_real_not_hasGap_le

#check @TopComb.RandomGraph.eventually_binomialRandom_real_not_hasGap_le
/-- info: 'TopComb.RandomGraph.eventually_binomialRandom_real_not_hasGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eventually_binomialRandom_real_not_hasGap_le

#check @TopComb.RandomGraph.wop_hasGap
/-- info: 'TopComb.RandomGraph.wop_hasGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.wop_hasGap

#check @TopComb.RandomGraph.quadForm_expected_crossProb_nonpos
/-- info: 'TopComb.RandomGraph.quadForm_expected_crossProb_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.quadForm_expected_crossProb_nonpos

#check @TopComb.RandomGraph.crossProb_real_not_hasGap_le
/-- info: 'TopComb.RandomGraph.crossProb_real_not_hasGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossProb_real_not_hasGap_le

#check @TopComb.Spectral.hasGap_of_comap_equiv
/-- info: 'TopComb.Spectral.hasGap_of_comap_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_of_comap_equiv

#check @TopComb.Spectral.hasGap_of_induce
/-- info: 'TopComb.Spectral.hasGap_of_induce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_of_induce

#check @TopComb.RandomGraph.binomialRandom_real_not_hasGap_induce_le
/-- info: 'TopComb.RandomGraph.binomialRandom_real_not_hasGap_induce_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.binomialRandom_real_not_hasGap_induce_le
