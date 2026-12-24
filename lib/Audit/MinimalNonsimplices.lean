module

import TopComb.Examples.MinimalNonsimplices
import TopComb.Examples.DirectedForests

/-!
# Axiom audit: minimal nonsimplices and complexes of directed forests

The statements of the results on minimal nonsimplices and complexes of directed forests,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.avoidingComplex
/--
info: 'TopComb.avoidingComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.avoidingComplex

#check TopComb.avoidingComplex_isMinimalNonFace
/--
info: 'TopComb.avoidingComplex_isMinimalNonFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.avoidingComplex_isMinimalNonFace

#check TopComb.IsMinimalNonFace.eq_of_subset
/--
info: 'TopComb.IsMinimalNonFace.eq_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMinimalNonFace.eq_of_subset

#check TopComb.isMinimalNonFace_avoidingComplex_iff
/--
info: 'TopComb.isMinimalNonFace_avoidingComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_avoidingComplex_iff

#check TopComb.complexEquivNonsimplices
/--
info: 'TopComb.complexEquivNonsimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexEquivNonsimplices

#check TopComb.isMinimalNonFace_cliqueComplex_iff
/--
info: 'TopComb.isMinimalNonFace_cliqueComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_cliqueComplex_iff

#check TopComb.orderComplex_eq_cliqueComplex
/--
info: 'TopComb.orderComplex_eq_cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplex_eq_cliqueComplex

#check TopComb.isMinimalNonFace_orderComplex_iff
/--
info: 'TopComb.isMinimalNonFace_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_orderComplex_iff

#check TopComb.isMinimalNonFace_disconnectedGraphComplex_iff
/--
info: 'TopComb.isMinimalNonFace_disconnectedGraphComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_disconnectedGraphComplex_iff

#check TopComb.IsDirectedForest
/--
info: 'TopComb.IsDirectedForest' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDirectedForest

#check TopComb.IsDirectedForest.mono
/--
info: 'TopComb.IsDirectedForest.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDirectedForest.mono

#check TopComb.IsDirectedForest.ne
/--
info: 'TopComb.IsDirectedForest.ne' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDirectedForest.ne

#check TopComb.directedForestComplex
/--
info: 'TopComb.directedForestComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.directedForestComplex

#check TopComb.singleton_mem_directedForestComplex
/--
info: 'TopComb.singleton_mem_directedForestComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_directedForestComplex

#check TopComb.directedCycle
/--
info: 'TopComb.directedCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.directedCycle

#check TopComb.exists_directedCycle
/--
info: 'TopComb.exists_directedCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_directedCycle

#check TopComb.eq_of_mem_directedCycle
/--
info: 'TopComb.eq_of_mem_directedCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_mem_directedCycle

#check TopComb.transGen_directedCycle
/--
info: 'TopComb.transGen_directedCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transGen_directedCycle

#check TopComb.isDirectedForest_of_ssubset_directedCycle
/--
info: 'TopComb.isDirectedForest_of_ssubset_directedCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDirectedForest_of_ssubset_directedCycle

#check TopComb.isMinimalNonFace_directedForestComplex_iff
/--
info: 'TopComb.isMinimalNonFace_directedForestComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_directedForestComplex_iff
