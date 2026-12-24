module

import TopComb.Evasive.ClosureMatching
import TopComb.Evasive.Crosscut
import TopComb.Evasive.Disconnected

/-! The matching of a closure operator, atom crosscut complexes, complexes of
disconnected graphs. -/

#check TopComb.Nerve.exists_leastMoved
/--
info: 'TopComb.Nerve.exists_leastMoved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_leastMoved

#check TopComb.Nerve.leastMoved
/--
info: 'TopComb.Nerve.leastMoved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.leastMoved

#check TopComb.Nerve.leastMoved_spec
/--
info: 'TopComb.Nerve.leastMoved_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.leastMoved_spec

#check TopComb.Nerve.leastMoved_eq
/--
info: 'TopComb.Nerve.leastMoved_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.leastMoved_eq

#check TopComb.Nerve.le_map_leastMoved
/--
info: 'TopComb.Nerve.le_map_leastMoved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.le_map_leastMoved

#check TopComb.Nerve.map_leastMoved_lt
/--
info: 'TopComb.Nerve.map_leastMoved_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_leastMoved_lt

#check TopComb.Nerve.insert_map_leastMoved_mem
/--
info: 'TopComb.Nerve.insert_map_leastMoved_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.insert_map_leastMoved_mem

#check TopComb.Nerve.closureMatchingLower
/--
info: 'TopComb.Nerve.closureMatchingLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.closureMatchingLower

#check TopComb.Nerve.mem_closureMatchingLower
/--
info: 'TopComb.Nerve.mem_closureMatchingLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_closureMatchingLower

#check TopComb.Nerve.closureMatchingUp
/--
info: 'TopComb.Nerve.closureMatchingUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.closureMatchingUp

#check TopComb.Nerve.closureMatching
/--
info: 'TopComb.Nerve.closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.closureMatching

#check TopComb.Nerve.mem_lower_closureMatching
/--
info: 'TopComb.Nerve.mem_lower_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_lower_closureMatching

#check TopComb.Nerve.up_closureMatching
/--
info: 'TopComb.Nerve.up_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.up_closureMatching

#check TopComb.Nerve.erase_mem_pairs_closureMatching
/--
info: 'TopComb.Nerve.erase_mem_pairs_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.erase_mem_pairs_closureMatching

#check TopComb.Nerve.critical_closureMatching
/--
info: 'TopComb.Nerve.critical_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.critical_closureMatching

#check TopComb.Nerve.isAcyclic_closureMatching
/--
info: 'TopComb.Nerve.isAcyclic_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isAcyclic_closureMatching

#check TopComb.Nerve.collapsesTo_range_of_closureMatching
/--
info: 'TopComb.Nerve.collapsesTo_range_of_closureMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_of_closureMatching

#check TopComb.Nerve.ClosureRetraction.neReducesTo
/--
info: 'TopComb.Nerve.ClosureRetraction.neReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.neReducesTo

#check TopComb.Nerve.ClosureRetraction.of_ge
/--
info: 'TopComb.Nerve.ClosureRetraction.of_ge' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.of_ge

#check TopComb.crosscutComplex
/--
info: 'TopComb.crosscutComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crosscutComplex

#check TopComb.mem_crosscutComplex
/--
info: 'TopComb.mem_crosscutComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_crosscutComplex

#check TopComb.IsJoinOfAtoms
/--
info: 'TopComb.IsJoinOfAtoms' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsJoinOfAtoms

#check TopComb.isJoinOfAtoms_sup
/--
info: 'TopComb.isJoinOfAtoms_sup' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isJoinOfAtoms_sup

#check TopComb.isJoinOfAtoms_bot
/--
info: 'TopComb.isJoinOfAtoms_bot' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isJoinOfAtoms_bot

#check TopComb.IsAtom.isJoinOfAtoms
/--
info: 'TopComb.IsAtom.isJoinOfAtoms' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAtom.isJoinOfAtoms

#check TopComb.IsJoinOfAtoms.sup
/--
info: 'TopComb.IsJoinOfAtoms.sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsJoinOfAtoms.sup

#check TopComb.atomsBelow
/--
info: 'TopComb.atomsBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomsBelow

#check TopComb.mem_atomsBelow
/--
info: 'TopComb.mem_atomsBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_atomsBelow

#check TopComb.atomsBelow_mono
/--
info: 'TopComb.atomsBelow_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomsBelow_mono

#check TopComb.atomSup
/--
info: 'TopComb.atomSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomSup

#check TopComb.atomSup_le
/--
info: 'TopComb.atomSup_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomSup_le

#check TopComb.atomSup_mono
/--
info: 'TopComb.atomSup_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomSup_mono

#check TopComb.isJoinOfAtoms_atomSup
/--
info: 'TopComb.isJoinOfAtoms_atomSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isJoinOfAtoms_atomSup

#check TopComb.subset_atomsBelow_sup
/--
info: 'TopComb.subset_atomsBelow_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_atomsBelow_sup

#check TopComb.isJoinOfAtoms_iff
/--
info: 'TopComb.isJoinOfAtoms_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isJoinOfAtoms_iff

#check TopComb.range_atomSup
/--
info: 'TopComb.range_atomSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_atomSup

#check TopComb.atomsBelow_nonempty
/--
info: 'TopComb.atomsBelow_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomsBelow_nonempty

#check TopComb.sup_ne_bot_of_nonempty
/--
info: 'TopComb.sup_ne_bot_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sup_ne_bot_of_nonempty

#check TopComb.atomSup_ne_bot
/--
info: 'TopComb.atomSup_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomSup_ne_bot

#check TopComb.isAtomistic_iff_forall_isJoinOfAtoms
/--
info: 'TopComb.isAtomistic_iff_forall_isJoinOfAtoms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAtomistic_iff_forall_isJoinOfAtoms

#check TopComb.atomsBelowEmbedding
/--
info: 'TopComb.atomsBelowEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomsBelowEmbedding

#check TopComb.coe_atomsBelowEmbedding
/--
info: 'TopComb.coe_atomsBelowEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_atomsBelowEmbedding

#check TopComb.crosscutJoin
/--
info: 'TopComb.crosscutJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crosscutJoin

#check TopComb.coe_crosscutJoin
/--
info: 'TopComb.coe_crosscutJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_crosscutJoin

#check TopComb.closureRetraction_atomsBelow
/--
info: 'TopComb.closureRetraction_atomsBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closureRetraction_atomsBelow

#check TopComb.joinOfAtomsInclusion
/--
info: 'TopComb.joinOfAtomsInclusion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinOfAtomsInclusion

#check TopComb.coe_joinOfAtomsInclusion
/--
info: 'TopComb.coe_joinOfAtomsInclusion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_joinOfAtomsInclusion

#check TopComb.atomSupHom
/--
info: 'TopComb.atomSupHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.atomSupHom

#check TopComb.coe_atomSupHom
/--
info: 'TopComb.coe_atomSupHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_atomSupHom

#check TopComb.closureRetraction_atomSup
/--
info: 'TopComb.closureRetraction_atomSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closureRetraction_atomSup

#check TopComb.disconnectedGraphComplex
/--
info: 'TopComb.disconnectedGraphComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disconnectedGraphComplex

#check TopComb.mem_disconnectedGraphComplex
/--
info: 'TopComb.mem_disconnectedGraphComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_disconnectedGraphComplex

#check TopComb.reachableSetoid_le_iff
/--
info: 'TopComb.reachableSetoid_le_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachableSetoid_le_iff

#check TopComb.reachableSetoid_eq_top_iff
/--
info: 'TopComb.reachableSetoid_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachableSetoid_eq_top_iff

#check TopComb.blockGraph
/--
info: 'TopComb.blockGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockGraph

#check TopComb.blockGraph_adj
/--
info: 'TopComb.blockGraph_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockGraph_adj

#check TopComb.reachableSetoid_blockGraph
/--
info: 'TopComb.reachableSetoid_blockGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachableSetoid_blockGraph

#check TopComb.blockGraph_le_iff
/--
info: 'TopComb.blockGraph_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockGraph_le_iff

#check TopComb.blockEdges
/--
info: 'TopComb.blockEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockEdges

#check TopComb.coe_blockEdges
/--
info: 'TopComb.coe_blockEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_blockEdges

#check TopComb.mk_mem_blockEdges
/--
info: 'TopComb.mk_mem_blockEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_blockEdges

#check TopComb.blockEdges_mem
/--
info: 'TopComb.blockEdges_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockEdges_mem

#check TopComb.blockEdgesEmbedding
/--
info: 'TopComb.blockEdgesEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockEdgesEmbedding

#check TopComb.coe_blockEdgesEmbedding
/--
info: 'TopComb.coe_blockEdgesEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_blockEdgesEmbedding

#check TopComb.componentHom
/--
info: 'TopComb.componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentHom

#check TopComb.coe_componentHom
/--
info: 'TopComb.coe_componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_componentHom

#check TopComb.closureRetraction_disconnectedGraphs
/--
info: 'TopComb.closureRetraction_disconnectedGraphs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closureRetraction_disconnectedGraphs

#check TopComb.edgeSetoid
/--
info: 'TopComb.edgeSetoid' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSetoid

#check TopComb.edgeSetoid_apply
/--
info: 'TopComb.edgeSetoid_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSetoid_apply

#check TopComb.edgeSetoid_le_iff
/--
info: 'TopComb.edgeSetoid_le_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSetoid_le_iff

#check TopComb.isAtom_edgeSetoid
/--
info: 'TopComb.isAtom_edgeSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAtom_edgeSetoid

#check TopComb.edgeSetoid_injOn
/--
info: 'TopComb.edgeSetoid_injOn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSetoid_injOn

#check TopComb.exists_edgeSetoid_eq
/--
info: 'TopComb.exists_edgeSetoid_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_edgeSetoid_eq

#check TopComb.edgeAtomEquiv
/--
info: 'TopComb.edgeAtomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeAtomEquiv

#check TopComb.coe_edgeAtomEquiv
/--
info: 'TopComb.coe_edgeAtomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_edgeAtomEquiv

#check TopComb.reachableSetoid_fromEdgeSet_le_iff
/--
info: 'TopComb.reachableSetoid_fromEdgeSet_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachableSetoid_fromEdgeSet_le_iff

#check TopComb.isAtomistic_setoid
/--
info: 'TopComb.isAtomistic_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAtomistic_setoid

#check TopComb.sup_edgeAtomEquiv
/--
info: 'TopComb.sup_edgeAtomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sup_edgeAtomEquiv

#check TopComb.map_crosscutComplex_setoid
/--
info: 'TopComb.map_crosscutComplex_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_crosscutComplex_setoid
