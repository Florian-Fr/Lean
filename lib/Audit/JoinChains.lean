import TopComb.Simplicial.Homology.Join
import TopComb.Simplicial.GapCriterion
import TopComb.Probability.RandomGraph.Bipartite
/-! # Axiom audit of the library: joins of set-indexed chains and random bipartite gaps

Prints the main results of `TopComb/Simplicial/Homology/Join.lean` (the boundary of a join, the
reduction steps behind Lemma 21 of arXiv:2210.11316, a Mayer–Vietoris step, `H̃₀` of a connected
complex), `Spectral.hasGap_map` of `TopComb/Simplicial/GapCriterion.lean` and the results of
`TopComb/Probability/RandomGraph/Bipartite.lean` (an upper tail for vertices of random type, the
gap of the subgraph of an independent-edge random graph induced on a set or cut along a
bipartition), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/JoinChains.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.bd_apply
/-- info: 'TopComb.SetChain.bd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_apply

#check @TopComb.SetChain.bd_jf
/-- info: 'TopComb.SetChain.bd_jf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_jf

#check @TopComb.SetChain.hZero_iff_acyc
/-- info: 'TopComb.SetChain.hZero_iff_acyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_iff_acyc

#check @TopComb.SetChain.reduce_plus_iter
/-- info: 'TopComb.SetChain.reduce_plus_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.reduce_plus_iter

#check @TopComb.SetChain.reduce_minus_iter
/-- info: 'TopComb.SetChain.reduce_minus_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.reduce_minus_iter

#check @TopComb.SetChain.reduce
/-- info: 'TopComb.SetChain.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.reduce

#check @TopComb.SetChain.acyc_union
/-- info: 'TopComb.SetChain.acyc_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.acyc_union

#check @TopComb.SetChain.acyc_one_of_reach
/-- info: 'TopComb.SetChain.acyc_one_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.acyc_one_of_reach

#check @TopComb.Spectral.hasGap_map
/-- info: 'TopComb.Spectral.hasGap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_map

#check @TopComb.RandomGraph.sum_prod_mul_ite_le_card_le
/-- info: 'TopComb.RandomGraph.sum_prod_mul_ite_le_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_prod_mul_ite_le_card_le

#check @TopComb.RandomGraph.map_inf_inhomogeneousRandomMeasure
/-- info: 'TopComb.RandomGraph.map_inf_inhomogeneousRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.map_inf_inhomogeneousRandomMeasure

#check @TopComb.RandomGraph.real_not_hasGap_induce_le_of_const
/-- info: 'TopComb.RandomGraph.real_not_hasGap_induce_le_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_hasGap_induce_le_of_const

#check @TopComb.RandomGraph.real_not_hasGap_inf_biGraph_le
/-- info: 'TopComb.RandomGraph.real_not_hasGap_inf_biGraph_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_hasGap_inf_biGraph_le
