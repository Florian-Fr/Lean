module

import TopComb.Evasive.DecisionTree
import TopComb.Evasive.GraphProperty
import TopComb.Evasive.Scorpion
import TopComb.Evasive.TransitiveFamily
import TopComb.Evasive.Illies

/-! Decision trees, evasive families of sets and graph properties, scorpion graphs, invariant
families, Illies' system. -/

#check TopComb.DecisionTree
/--
info: 'TopComb.DecisionTree' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree

#check TopComb.DecisionTree.run
/--
info: 'TopComb.DecisionTree.run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run

#check TopComb.DecisionTree.queries
/--
info: 'TopComb.DecisionTree.queries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries

#check TopComb.DecisionTree.depth
/--
info: 'TopComb.DecisionTree.depth' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.depth

#check TopComb.DecisionTree.bind
/--
info: 'TopComb.DecisionTree.bind' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.bind

#check TopComb.DecisionTree.run_answer
/--
info: 'TopComb.DecisionTree.run_answer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_answer

#check TopComb.DecisionTree.queries_answer
/--
info: 'TopComb.DecisionTree.queries_answer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_answer

#check TopComb.DecisionTree.run_query_of_mem
/--
info: 'TopComb.DecisionTree.run_query_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_query_of_mem

#check TopComb.DecisionTree.run_query_of_notMem
/--
info: 'TopComb.DecisionTree.run_query_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_query_of_notMem

#check TopComb.DecisionTree.queries_query_of_mem
/--
info: 'TopComb.DecisionTree.queries_query_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_query_of_mem

#check TopComb.DecisionTree.queries_query_of_notMem
/--
info: 'TopComb.DecisionTree.queries_query_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_query_of_notMem

#check TopComb.DecisionTree.queries_le_depth
/--
info: 'TopComb.DecisionTree.queries_le_depth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_le_depth

#check TopComb.DecisionTree.exists_depth_le_queries
/--
info: 'TopComb.DecisionTree.exists_depth_le_queries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.exists_depth_le_queries

#check TopComb.DecisionTree.run_bind
/--
info: 'TopComb.DecisionTree.run_bind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_bind

#check TopComb.DecisionTree.queries_bind
/--
info: 'TopComb.DecisionTree.queries_bind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_bind

#check TopComb.DecisionTree.askList
/--
info: 'TopComb.DecisionTree.askList' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.askList

#check TopComb.DecisionTree.run_askList
/--
info: 'TopComb.DecisionTree.run_askList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_askList

#check TopComb.DecisionTree.queries_askList
/--
info: 'TopComb.DecisionTree.queries_askList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_askList

#check TopComb.DecisionTree.anyOf
/--
info: 'TopComb.DecisionTree.anyOf' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.anyOf

#check TopComb.DecisionTree.run_anyOf
/--
info: 'TopComb.DecisionTree.run_anyOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_anyOf

#check TopComb.DecisionTree.queries_anyOf_le
/--
info: 'TopComb.DecisionTree.queries_anyOf_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_anyOf_le

#check TopComb.DecisionTree.fix
/--
info: 'TopComb.DecisionTree.fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.fix

#check TopComb.DecisionTree.depth_fix_le
/--
info: 'TopComb.DecisionTree.depth_fix_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.depth_fix_le

#check TopComb.DecisionTree.run_fix
/--
info: 'TopComb.DecisionTree.run_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_fix

#check TopComb.DecisionTree.Decides
/--
info: 'TopComb.DecisionTree.Decides' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.Decides

#check TopComb.DecidedWithin
/--
info: 'TopComb.DecidedWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecidedWithin

#check TopComb.IsEvasiveProblem
/--
info: 'TopComb.IsEvasiveProblem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEvasiveProblem

#check TopComb.DecidedWithin.mono
/--
info: 'TopComb.DecidedWithin.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecidedWithin.mono

#check TopComb.decidedWithin_iff_depth
/--
info: 'TopComb.decidedWithin_iff_depth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_iff_depth

#check TopComb.isEvasiveProblem_iff_forall_lt
/--
info: 'TopComb.isEvasiveProblem_iff_forall_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveProblem_iff_forall_lt

#check TopComb.isEvasiveProblem_iff
/--
info: 'TopComb.isEvasiveProblem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveProblem_iff

#check TopComb.not_isEvasiveProblem_iff
/--
info: 'TopComb.not_isEvasiveProblem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveProblem_iff

#check TopComb.DecidedWithin.not_isEvasiveProblem
/--
info: 'TopComb.DecidedWithin.not_isEvasiveProblem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecidedWithin.not_isEvasiveProblem

#check TopComb.decidedWithin_zero
/--
info: 'TopComb.decidedWithin_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_zero

#check TopComb.decidedWithin_preimage_iff
/--
info: 'TopComb.decidedWithin_preimage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_preimage_iff

#check TopComb.isEvasiveProblem_preimage_iff
/--
info: 'TopComb.isEvasiveProblem_preimage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveProblem_preimage_iff

#check TopComb.askFinset
/--
info: 'TopComb.askFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.askFinset

#check TopComb.IsEvasiveFamily
/--
info: 'TopComb.IsEvasiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEvasiveFamily

#check TopComb.not_isEvasiveFamily_iff
/--
info: 'TopComb.not_isEvasiveFamily_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveFamily_iff

#check TopComb.decidedWithin_family_succ
/--
info: 'TopComb.decidedWithin_family_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_family_succ

#check TopComb.decidedWithin_card_of_inter
/--
info: 'TopComb.decidedWithin_card_of_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_card_of_inter

#check TopComb.decidedWithin_natCard
/--
info: 'TopComb.decidedWithin_natCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_natCard

#check TopComb.sum_powerset_run_eq_zero
/--
info: 'TopComb.sum_powerset_run_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_powerset_run_eq_zero

#check TopComb.sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily
/--
info: 'TopComb.sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily

#check TopComb.simplexFamily
/--
info: 'TopComb.simplexFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFamily

#check TopComb.mem_simplexFamily
/--
info: 'TopComb.mem_simplexFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_simplexFamily

#check TopComb.isNonevasive_fullSub_of_decidedWithin
/--
info: 'TopComb.isNonevasive_fullSub_of_decidedWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_fullSub_of_decidedWithin

#check TopComb.IsNonevasive.decidedWithin
/--
info: 'TopComb.IsNonevasive.decidedWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.decidedWithin

#check TopComb.isNonevasive_iff_decidedWithin
/--
info: 'TopComb.isNonevasive_iff_decidedWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_iff_decidedWithin

#check TopComb.isEvasiveFamily_simplexFamily_iff
/--
info: 'TopComb.isEvasiveFamily_simplexFamily_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveFamily_simplexFamily_iff

#check TopComb.isEvasive_iff_isEvasiveFamily
/--
info: 'TopComb.isEvasive_iff_isEvasiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasive_iff_isEvasiveFamily

#check TopComb.PotentialEdge
/--
info: 'TopComb.PotentialEdge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PotentialEdge

#check TopComb.potentialEdge
/--
info: 'TopComb.potentialEdge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.potentialEdge

#check TopComb.natCard_potentialEdge
/--
info: 'TopComb.natCard_potentialEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_potentialEdge

#check TopComb.edgeOracle
/--
info: 'TopComb.edgeOracle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeOracle

#check TopComb.mem_edgeOracle
/--
info: 'TopComb.mem_edgeOracle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_edgeOracle

#check TopComb.potentialEdge_mem_edgeOracle
/--
info: 'TopComb.potentialEdge_mem_edgeOracle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.potentialEdge_mem_edgeOracle

#check TopComb.graphOfEdges
/--
info: 'TopComb.graphOfEdges' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges

#check TopComb.edgeSet_graphOfEdges
/--
info: 'TopComb.edgeSet_graphOfEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSet_graphOfEdges

#check TopComb.edgeOracle_graphOfEdges
/--
info: 'TopComb.edgeOracle_graphOfEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeOracle_graphOfEdges

#check TopComb.edgeOracle_injective
/--
info: 'TopComb.edgeOracle_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeOracle_injective

#check TopComb.graphOfEdges_edgeOracle
/--
info: 'TopComb.graphOfEdges_edgeOracle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges_edgeOracle

#check TopComb.graphOfEdges_mono
/--
info: 'TopComb.graphOfEdges_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges_mono

#check TopComb.graphOfEdges_empty
/--
info: 'TopComb.graphOfEdges_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges_empty

#check TopComb.graphOfEdges_coe_surjective
/--
info: 'TopComb.graphOfEdges_coe_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges_coe_surjective

#check TopComb.IsGraphProperty
/--
info: 'TopComb.IsGraphProperty' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGraphProperty

#check TopComb.isGraphProperty_iff_perm
/--
info: 'TopComb.isGraphProperty_iff_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGraphProperty_iff_perm

#check TopComb.isLowerSet_iff_deleteEdges
/--
info: 'TopComb.isLowerSet_iff_deleteEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLowerSet_iff_deleteEdges

#check TopComb.graphPropertyComplex
/--
info: 'TopComb.graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphPropertyComplex

#check TopComb.mem_graphPropertyComplex
/--
info: 'TopComb.mem_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_graphPropertyComplex

#check TopComb.simplexFamily_graphPropertyComplex
/--
info: 'TopComb.simplexFamily_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFamily_graphPropertyComplex

#check TopComb.graphPropertyComplex_ne_bot_iff
/--
info: 'TopComb.graphPropertyComplex_ne_bot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphPropertyComplex_ne_bot_iff

#check TopComb.IsEvasiveGraphProperty
/--
info: 'TopComb.IsEvasiveGraphProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEvasiveGraphProperty

#check TopComb.decidedWithin_edgeOracle_iff
/--
info: 'TopComb.decidedWithin_edgeOracle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_edgeOracle_iff

#check TopComb.isEvasiveGraphProperty_iff_family
/--
info: 'TopComb.isEvasiveGraphProperty_iff_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_iff_family

#check TopComb.decidedWithin_edgeOracle_choose
/--
info: 'TopComb.decidedWithin_edgeOracle_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_edgeOracle_choose

#check TopComb.isEvasiveGraphProperty_iff_isEvasive
/--
info: 'TopComb.isEvasiveGraphProperty_iff_isEvasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_iff_isEvasive

#check TopComb.nonempty_potentialEdge
/--
info: 'TopComb.nonempty_potentialEdge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_potentialEdge

#check TopComb.not_isEvasiveGraphProperty_iff_isNonevasive
/--
info: 'TopComb.not_isEvasiveGraphProperty_iff_isNonevasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveGraphProperty_iff_isNonevasive

#check TopComb.not_isEvasiveGraphProperty_of_trivial
/--
info: 'TopComb.not_isEvasiveGraphProperty_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveGraphProperty_of_trivial

#check TopComb.isEvasiveGraphProperty_singleton
/--
info: 'TopComb.isEvasiveGraphProperty_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_singleton

#check TopComb.IsScorpionWith
/--
info: 'TopComb.IsScorpionWith' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpionWith

#check TopComb.IsScorpion
/--
info: 'TopComb.IsScorpion' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpion

#check TopComb.IsScorpionWith.sting_ne_tail
/--
info: 'TopComb.IsScorpionWith.sting_ne_tail' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpionWith.sting_ne_tail

#check TopComb.IsScorpionWith.tail_ne_body
/--
info: 'TopComb.IsScorpionWith.tail_ne_body' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpionWith.tail_ne_body

#check TopComb.IsScorpionWith.map
/--
info: 'TopComb.IsScorpionWith.map' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpionWith.map

#check TopComb.isGraphProperty_isScorpion
/--
info: 'TopComb.isGraphProperty_isScorpion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGraphProperty_isScorpion

#check TopComb.not_isScorpion_bot
/--
info: 'TopComb.not_isScorpion_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isScorpion_bot

#check TopComb.not_isLowerSet_isScorpion
/--
info: 'TopComb.not_isLowerSet_isScorpion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isLowerSet_isScorpion

#check TopComb.exists_isScorpion
/--
info: 'TopComb.exists_isScorpion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isScorpion

#check TopComb.neighbors
/--
info: 'TopComb.neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neighbors

#check TopComb.mem_neighbors
/--
info: 'TopComb.mem_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_neighbors

#check TopComb.askNeighbors
/--
info: 'TopComb.askNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.askNeighbors

#check TopComb.run_askNeighbors
/--
info: 'TopComb.run_askNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.run_askNeighbors

#check TopComb.queries_askNeighbors
/--
info: 'TopComb.queries_askNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.queries_askNeighbors

#check TopComb.checkSting
/--
info: 'TopComb.checkSting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.checkSting

#check TopComb.checkBody
/--
info: 'TopComb.checkBody' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.checkBody

#check TopComb.isScorpionWith_iff_neighbors
/--
info: 'TopComb.isScorpionWith_iff_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isScorpionWith_iff_neighbors

#check TopComb.run_checkSting
/--
info: 'TopComb.run_checkSting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.run_checkSting

#check TopComb.run_checkBody
/--
info: 'TopComb.run_checkBody' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.run_checkBody

#check TopComb.queries_checkSting_le
/--
info: 'TopComb.queries_checkSting_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.queries_checkSting_le

#check TopComb.queries_checkBody_le
/--
info: 'TopComb.queries_checkBody_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.queries_checkBody_le

#check TopComb.stingSearch
/--
info: 'TopComb.stingSearch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stingSearch

#check TopComb.queries_stingSearch_le
/--
info: 'TopComb.queries_stingSearch_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.queries_stingSearch_le

#check TopComb.run_stingSearch
/--
info: 'TopComb.run_stingSearch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.run_stingSearch

#check TopComb.scorpionTree
/--
info: 'TopComb.scorpionTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scorpionTree

#check TopComb.run_scorpionTree
/--
info: 'TopComb.run_scorpionTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.run_scorpionTree

#check TopComb.queries_scorpionTree_le
/--
info: 'TopComb.queries_scorpionTree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.queries_scorpionTree_le

#check TopComb.decidedWithin_isScorpion
/--
info: 'TopComb.decidedWithin_isScorpion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_isScorpion

#check TopComb.not_isEvasiveGraphProperty_isScorpion
/--
info: 'TopComb.not_isEvasiveGraphProperty_isScorpion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveGraphProperty_isScorpion

#check TopComb.IsScorpionWith.unique
/--
info: 'TopComb.IsScorpionWith.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsScorpionWith.unique

#check TopComb.card_dvd_card_mul_of_isPretransitive
/--
info: 'TopComb.card_dvd_card_mul_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_card_mul_of_isPretransitive

#check TopComb.dvd_card_filter_card_eq
/--
info: 'TopComb.dvd_card_filter_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_card_filter_card_eq

#check TopComb.dvd_sum_neg_one_pow_card_sub_one
/--
info: 'TopComb.dvd_sum_neg_one_pow_card_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_sum_neg_one_pow_card_sub_one

#check TopComb.isEvasiveFamily_of_isPretransitive
/--
info: 'TopComb.isEvasiveFamily_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveFamily_of_isPretransitive

#check TopComb.DecisionTree.IsPairing
/--
info: 'TopComb.DecisionTree.IsPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.IsPairing

#check TopComb.DecisionTree.IsPairing.nonempty
/--
info: 'TopComb.DecisionTree.IsPairing.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.IsPairing.nonempty

#check TopComb.DecisionTree.IsPairing.decidedWithin
/--
info: 'TopComb.DecisionTree.IsPairing.decidedWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.IsPairing.decidedWithin

#check TopComb.not_isEvasiveFamily_of_isPairing
/--
info: 'TopComb.not_isEvasiveFamily_of_isPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveFamily_of_isPairing

#check TopComb.illiesSquares
/--
info: 'TopComb.illiesSquares' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesSquares

#check TopComb.illiesDiagonals
/--
info: 'TopComb.illiesDiagonals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesDiagonals

#check TopComb.illiesTriangles
/--
info: 'TopComb.illiesTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesTriangles

#check TopComb.illiesSystem
/--
info: 'TopComb.illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesSystem

#check TopComb.illiesTree
/--
info: 'TopComb.illiesTree' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesTree

#check TopComb.card_illiesSystem
/--
info: 'TopComb.card_illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_illiesSystem

#check TopComb.empty_mem_illiesSystem
/--
info: 'TopComb.empty_mem_illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.empty_mem_illiesSystem

#check TopComb.univ_notMem_illiesSystem
/--
info: 'TopComb.univ_notMem_illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_notMem_illiesSystem

#check TopComb.not_isEvasiveFamily_illiesSystem
/--
info: 'TopComb.not_isEvasiveFamily_illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isEvasiveFamily_illiesSystem

#check TopComb.illiesGroup
/--
info: 'TopComb.illiesGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.illiesGroup

#check TopComb.isPretransitive_illiesGroup
/--
info: 'TopComb.isPretransitive_illiesGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_illiesGroup

#check TopComb.mem_illiesSystem_iff
/--
info: 'TopComb.mem_illiesSystem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_illiesSystem_iff

#check TopComb.smul_mem_illiesSystem
/--
info: 'TopComb.smul_mem_illiesSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_illiesSystem

#check TopComb.exists_invariant_not_isEvasiveFamily
/--
info: 'TopComb.exists_invariant_not_isEvasiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_not_isEvasiveFamily
