module

import CombinatorialAlgebraicTopology.Chapter9.Section1Graphs

/-!
# Axiom audit: Chapter 9, Section 1, complexes of graphs

The statements of the results of `CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean`,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check CombinatorialAlgebraicTopology.definition_9_1
/--
info: 'CombinatorialAlgebraicTopology.definition_9_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_1

#check CombinatorialAlgebraicTopology.definition_9_1_loops
/--
info: 'CombinatorialAlgebraicTopology.definition_9_1_loops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_1_loops

#check CombinatorialAlgebraicTopology.definition_9_1_flag
/--
info: 'CombinatorialAlgebraicTopology.definition_9_1_flag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_1_flag

#check CombinatorialAlgebraicTopology.definition_9_2_complement
/--
info: 'CombinatorialAlgebraicTopology.definition_9_2_complement' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_2_complement

#check CombinatorialAlgebraicTopology.definition_9_2
/--
info: 'CombinatorialAlgebraicTopology.definition_9_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_2

#check CombinatorialAlgebraicTopology.definition_9_2_clique
/--
info: 'CombinatorialAlgebraicTopology.definition_9_2_clique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_2_clique

#check CombinatorialAlgebraicTopology.classComplex
/--
info: 'CombinatorialAlgebraicTopology.classComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex

#check CombinatorialAlgebraicTopology.mem_classComplex
/--
info: 'CombinatorialAlgebraicTopology.mem_classComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.mem_classComplex

#check CombinatorialAlgebraicTopology.graphSetoid
/--
info: 'CombinatorialAlgebraicTopology.graphSetoid' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.graphSetoid

#check CombinatorialAlgebraicTopology.DirectedGraph
/--
info: 'CombinatorialAlgebraicTopology.DirectedGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.DirectedGraph

#check CombinatorialAlgebraicTopology.directedGraphSetoid
/--
info: 'CombinatorialAlgebraicTopology.directedGraphSetoid' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.directedGraphSetoid

#check CombinatorialAlgebraicTopology.mk_mem_classes_iff
/--
info: 'CombinatorialAlgebraicTopology.mk_mem_classes_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.mk_mem_classes_iff

#check CombinatorialAlgebraicTopology.classComplex_graphProperty
/--
info: 'CombinatorialAlgebraicTopology.classComplex_graphProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex_graphProperty

#check CombinatorialAlgebraicTopology.classComplex_monotone
/--
info: 'CombinatorialAlgebraicTopology.classComplex_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex_monotone

#check CombinatorialAlgebraicTopology.classComplex_disconnected
/--
info: 'CombinatorialAlgebraicTopology.classComplex_disconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex_disconnected

#check CombinatorialAlgebraicTopology.classComplex_disconnected_homotopyEquiv
/--
info: 'CombinatorialAlgebraicTopology.classComplex_disconnected_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex_disconnected_homotopyEquiv

#check CombinatorialAlgebraicTopology.classComplex_directedForests
/--
info: 'CombinatorialAlgebraicTopology.classComplex_directedForests' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.classComplex_directedForests

#check CombinatorialAlgebraicTopology.definition_9_9
/--
info: 'CombinatorialAlgebraicTopology.definition_9_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_9

#check CombinatorialAlgebraicTopology.neighborSet
/--
info: 'CombinatorialAlgebraicTopology.neighborSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.neighborSet

#check CombinatorialAlgebraicTopology.definition_9_9_commonNeighbors
/--
info: 'CombinatorialAlgebraicTopology.definition_9_9_commonNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_9_commonNeighbors

#check CombinatorialAlgebraicTopology.definition_9_9_maximal
/--
info: 'CombinatorialAlgebraicTopology.definition_9_9_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_9_maximal

#check CombinatorialAlgebraicTopology.definition_9_9_operator
/--
info: 'CombinatorialAlgebraicTopology.definition_9_9_operator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_9_operator

#check CombinatorialAlgebraicTopology.definition_9_10
/--
info: 'CombinatorialAlgebraicTopology.definition_9_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_10

#check CombinatorialAlgebraicTopology.definition_9_10_collapse
/--
info: 'CombinatorialAlgebraicTopology.definition_9_10_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_9_10_collapse
