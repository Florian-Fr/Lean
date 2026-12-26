module

import TopComb.GraphComplexes.Overview

/-!
# Axiom audit: complexes of graphs

The statements of the main results on complexes of graphs, and a check that they depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.HasCriticalSets.union_insert
/--
info: 'TopComb.HasCriticalSets.union_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCriticalSets.union_insert

#check TopComb.HasCriticalSets.sum_neg_one_pow
/--
info: 'TopComb.HasCriticalSets.sum_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCriticalSets.sum_neg_one_pow

#check TopComb.HasCriticalSets.hasSphereMatching
/--
info: 'TopComb.HasCriticalSets.hasSphereMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCriticalSets.hasSphereMatching

#check TopComb.nonempty_alexanderDuality
/--
info: 'TopComb.nonempty_alexanderDuality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_alexanderDuality

#check TopComb.finrank_redHom_alexanderDual
/--
info: 'TopComb.finrank_redHom_alexanderDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_redHom_alexanderDual

#check TopComb.SetChain.redCohomDualEquiv
/--
info: 'TopComb.SetChain.redCohomDualEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.redCohomDualEquiv

#check TopComb.nonempty_homotopyEquiv_spanAvoidingComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_spanAvoidingComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_spanAvoidingComplex

#check TopComb.GraphComplexes.HasCriticalGraphs.nonempty_homotopyEquiv
/--
info: 'TopComb.GraphComplexes.HasCriticalGraphs.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.HasCriticalGraphs.nonempty_homotopyEquiv

#check TopComb.GraphComplexes.link_graphPropertyComplex
/--
info: 'TopComb.GraphComplexes.link_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.link_graphPropertyComplex

#check TopComb.GraphComplexes.deletion_graphPropertyComplex
/--
info: 'TopComb.GraphComplexes.deletion_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.deletion_graphPropertyComplex

#check TopComb.GraphComplexes.alexanderDual_graphPropertyComplex
/--
info: 'TopComb.GraphComplexes.alexanderDual_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.alexanderDual_graphPropertyComplex

#check TopComb.GraphComplexes.nonempty_redCohom_dualProperty_equiv
/--
info: 'TopComb.GraphComplexes.nonempty_redCohom_dualProperty_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_redCohom_dualProperty_equiv

#check TopComb.GraphComplexes.finrank_redHom_dualProperty
/--
info: 'TopComb.GraphComplexes.finrank_redHom_dualProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.finrank_redHom_dualProperty

#check TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex
/--
info: 'TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex

#check TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex_properPartition
/--
info: 'TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex_properPartition'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex_properPartition

#check TopComb.GraphComplexes.isHomotopyCohenMacaulay_forestComplex
/--
info: 'TopComb.GraphComplexes.isHomotopyCohenMacaulay_forestComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.isHomotopyCohenMacaulay_forestComplex

#check TopComb.GraphComplexes.nonempty_homotopyEquiv_forestComplex
/--
info: 'TopComb.GraphComplexes.nonempty_homotopyEquiv_forestComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_homotopyEquiv_forestComplex

#check TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two
/--
info: 'TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two

#check TopComb.GraphComplexes.bipartiteSignSum_exp_generatingFunction
/--
info: 'TopComb.GraphComplexes.bipartiteSignSum_exp_generatingFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.bipartiteSignSum_exp_generatingFunction

#check TopComb.GraphComplexes.sum_choose_mul_bipartiteSignSum
/--
info: 'TopComb.GraphComplexes.sum_choose_mul_bipartiteSignSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.sum_choose_mul_bipartiteSignSum

#check TopComb.GraphComplexes.nonempty_homotopyEquiv_bipartiteComplex
/--
info: 'TopComb.GraphComplexes.nonempty_homotopyEquiv_bipartiteComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_homotopyEquiv_bipartiteComplex

#check TopComb.GraphComplexes.map_boundedDegreeComplex_one
/--
info: 'TopComb.GraphComplexes.map_boundedDegreeComplex_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.map_boundedDegreeComplex_one

#check TopComb.GraphComplexes.connGE_boundedDegreeComplex_one_iff
/--
info: 'TopComb.GraphComplexes.connGE_boundedDegreeComplex_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.connGE_boundedDegreeComplex_one_iff

#check TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one
/--
info: 'TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one

#check TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv
/--
info: 'TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv

#check TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod
/--
info: 'TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod

#check TopComb.GraphComplexes.not_acyc_matchingPre
/--
info: 'TopComb.GraphComplexes.not_acyc_matchingPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.not_acyc_matchingPre

#check TopComb.GraphComplexes.connGE_matchingPre_two_iff
/--
info: 'TopComb.GraphComplexes.connGE_matchingPre_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.connGE_matchingPre_two_iff

#check TopComb.GraphComplexes.nonempty_redHom_matchingPre_equiv
/--
info: 'TopComb.GraphComplexes.nonempty_redHom_matchingPre_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_redHom_matchingPre_equiv

#check TopComb.GraphComplexes.nonempty_singularHomology_matchingPre_equiv
/--
info: 'TopComb.GraphComplexes.nonempty_singularHomology_matchingPre_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.nonempty_singularHomology_matchingPre_equiv

#check TopComb.GraphComplexes.not_acyc_rookPre
/--
info: 'TopComb.GraphComplexes.not_acyc_rookPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.not_acyc_rookPre

#check TopComb.GraphComplexes.isConnBelow_poly_rookPre_iff
/--
info: 'TopComb.GraphComplexes.isConnBelow_poly_rookPre_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphComplexes.isConnBelow_poly_rookPre_iff
