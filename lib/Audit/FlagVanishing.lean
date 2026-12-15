import TopComb.Simplicial.Homology.FlagVanishing
import TopComb.Probability.RandomGraph.SmallSubgraphs
/-! # Axiom audit of the library: vanishing of the homology of flag complexes

Prints the main results of `TopComb/Simplicial/Homology/FlagVanishing.lean` (cones, the star of a
vertex, flag complexes on few vertices, degenerate vertex sets, strong classes of cliques,
separated joins of induced subcomplexes) and of
`TopComb/Probability/RandomGraph/SmallSubgraphs.lean` (dense small sets of vertices, the clique
number and the homology of induced subcomplexes of `X(n, n^{-α})`) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/FlagVanishing.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.acyc_of_cone
/-- info: 'TopComb.SetChain.acyc_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.acyc_of_cone

#check @TopComb.SetChain.acyc_of_link
/-- info: 'TopComb.SetChain.acyc_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.acyc_of_link

#check @TopComb.SetChain.hZero_cliqueFaces_step
/-- info: 'TopComb.SetChain.hZero_cliqueFaces_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_cliqueFaces_step

#check @TopComb.SetChain.hZero_cliqueFaces_of_card_le
/-- info: 'TopComb.SetChain.hZero_cliqueFaces_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_cliqueFaces_of_card_le

#check @TopComb.SetChain.hZero_cliqueFaces_of_degenerate
/-- info: 'TopComb.SetChain.hZero_cliqueFaces_of_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_cliqueFaces_of_degenerate

#check @TopComb.SetChain.hZero_cliqueFaces_of_strongClass
/-- info: 'TopComb.SetChain.hZero_cliqueFaces_of_strongClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_cliqueFaces_of_strongClass

#check @TopComb.SetChain.hZero_sepFaces
/-- info: 'TopComb.SetChain.hZero_sepFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_sepFaces

#check @TopComb.RandomGraph.real_hasDense_le
/-- info: 'TopComb.RandomGraph.real_hasDense_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_hasDense_le

#check @TopComb.RandomGraph.whp_not_hasDense
/-- info: 'TopComb.RandomGraph.whp_not_hasDense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_not_hasDense

#check @TopComb.RandomGraph.WHP.forall_lt
/-- info: 'TopComb.RandomGraph.WHP.forall_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.WHP.forall_lt

#check @TopComb.RandomGraph.hasDense_of_le_degree
/-- info: 'TopComb.RandomGraph.hasDense_of_le_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hasDense_of_le_degree

#check @TopComb.RandomGraph.hasDense_of_strongClass
/-- info: 'TopComb.RandomGraph.hasDense_of_strongClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hasDense_of_strongClass

#check @TopComb.RandomGraph.whp_isClique_card_le
/-- info: 'TopComb.RandomGraph.whp_isClique_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_isClique_card_le

#check @TopComb.RandomGraph.whp_hZero_induced
/-- info: 'TopComb.RandomGraph.whp_hZero_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_hZero_induced
