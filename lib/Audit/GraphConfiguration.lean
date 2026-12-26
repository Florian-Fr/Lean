module

import TopComb.GraphConfiguration.Overview

/-! # Axiom audit of the library: configuration spaces of graphs

Prints the main results of the folder `TopComb.GraphConfiguration` (finite models, Abrams's theorem,
the Euler characteristic, the homological dimension, and the examples interval, circle and star), and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/GraphConfiguration.lean`.
-/

#check TopComb.StratifyingPoset.exists_homotopyEquiv
/-- info: 'TopComb.StratifyingPoset.exists_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratifyingPoset.exists_homotopyEquiv

#check TopComb.StratifyingPoset.exists_homotopyEquiv_inclusion
/-- info: 'TopComb.StratifyingPoset.exists_homotopyEquiv_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratifyingPoset.exists_homotopyEquiv_inclusion

#check TopComb.StratifyingPoset.nonempty_homotopyEquiv_orderComplex
/-- info: 'TopComb.StratifyingPoset.nonempty_homotopyEquiv_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratifyingPoset.nonempty_homotopyEquiv_orderComplex

#check TopComb.StratifyingPoset.exists_homotopyEquiv_orbitSpace
/-- info: 'TopComb.StratifyingPoset.exists_homotopyEquiv_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratifyingPoset.exists_homotopyEquiv_orbitSpace

#check TopComb.StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex
/-- info: 'TopComb.StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex

#check TopComb.Multigraph.discretizedConfiguration
/-- info: 'TopComb.Multigraph.discretizedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discretizedConfiguration

#check TopComb.Multigraph.exists_homotopyEquiv_discretized_sparse
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_discretized_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_discretized_sparse

#check TopComb.Multigraph.exists_homotopyEquiv_discretized
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_discretized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_discretized

#check TopComb.Multigraph.exists_homotopyEquiv_discretized_of_le
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_discretized_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_discretized_of_le

#check TopComb.Multigraph.exists_homotopyEquiv_discretized_two
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_discretized_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_discretized_two

#check TopComb.Multigraph.exists_homotopyEquiv_unordered
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_unordered

#check TopComb.Multigraph.exists_homotopyEquiv_unordered_of_le
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_unordered_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_unordered_of_le

#check TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_pattern
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_pattern

#check TopComb.Multigraph.nonempty_homotopyEquiv_unordered_orderComplex
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_unordered_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_unordered_orderComplex

#check TopComb.exists_homotopyEquiv_disjoint_support
/-- info: 'TopComb.exists_homotopyEquiv_disjoint_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_disjoint_support

#check TopComb.exists_homotopyEquiv_orbitSpace_of_homotopy
/-- info: 'TopComb.exists_homotopyEquiv_orbitSpace_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_orbitSpace_of_homotopy

#check TopComb.eulerChar_orderComplex_eq_sum
/-- info: 'TopComb.eulerChar_orderComplex_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orderComplex_eq_sum

#check TopComb.Multigraph.isQuotientCoveringMap_configuration
/-- info: 'TopComb.Multigraph.isQuotientCoveringMap_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isQuotientCoveringMap_configuration

#check TopComb.Multigraph.eulerChar_configuration_eq_factorial_mul
/-- info: 'TopComb.Multigraph.eulerChar_configuration_eq_factorial_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.eulerChar_configuration_eq_factorial_mul

#check TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow
/-- info: 'TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow

#check TopComb.Multigraph.eulerChar_configuration_two
/-- info: 'TopComb.Multigraph.eulerChar_configuration_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.eulerChar_configuration_two

#check TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_leafFree
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_leafFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_leafFree

#check TopComb.Multigraph.isZero_singularHomology_configuration
/-- info: 'TopComb.Multigraph.isZero_singularHomology_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_singularHomology_configuration

#check TopComb.nonempty_homotopyEquiv_configuration_convex
/-- info: 'TopComb.nonempty_homotopyEquiv_configuration_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_configuration_convex

#check TopComb.nonempty_homotopyEquiv_configuration_circle
/-- info: 'TopComb.nonempty_homotopyEquiv_configuration_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_configuration_circle

#check TopComb.Multigraph.nonempty_homotopyEquiv_intervalGraph
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_intervalGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_intervalGraph

#check TopComb.Multigraph.nonempty_homotopyEquiv_loopGraph
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_loopGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_loopGraph

#check TopComb.Multigraph.nonempty_homotopyEquiv_sphereBouquet_configuration
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_sphereBouquet_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_sphereBouquet_configuration

#check TopComb.Multigraph.pathConnectedSpace_configuration_star
/-- info: 'TopComb.Multigraph.pathConnectedSpace_configuration_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pathConnectedSpace_configuration_star

#check TopComb.Multigraph.eulerChar_configuration_star
/-- info: 'TopComb.Multigraph.eulerChar_configuration_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.eulerChar_configuration_star

#check TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star

#check TopComb.Multigraph.nonempty_homotopyEquiv_configuration_tripod
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_configuration_tripod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_configuration_tripod

#check TopComb.Multigraph.eulerChar_configuration_completeFive
/-- info: 'TopComb.Multigraph.eulerChar_configuration_completeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.eulerChar_configuration_completeFive

#check TopComb.Multigraph.eulerChar_configuration_completeBipartiteThree
/-- info: 'TopComb.Multigraph.eulerChar_configuration_completeBipartiteThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.eulerChar_configuration_completeBipartiteThree

#check TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le
