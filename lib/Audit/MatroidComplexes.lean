module

import TopComb.Examples.MatroidComplex
import TopComb.Examples.MatroidCircuits

/-!
# Axiom audit: complexes of matroids

The statements of the results on complexes of matroids,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.matroidComplex
/--
info: 'TopComb.matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidComplex

#check TopComb.singleton_mem_matroidComplex
/--
info: 'TopComb.singleton_mem_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_matroidComplex

#check TopComb.finite_matroidComplex
/--
info: 'TopComb.finite_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_matroidComplex

#check TopComb.matroidComplex_eq_bot_iff
/--
info: 'TopComb.matroidComplex_eq_bot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidComplex_eq_bot_iff

#check TopComb.isPure_matroidComplex
/--
info: 'TopComb.isPure_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_matroidComplex

#check TopComb.exists_isPure_matroidComplex
/--
info: 'TopComb.exists_isPure_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPure_matroidComplex

#check TopComb.deletion_matroidComplex
/--
info: 'TopComb.deletion_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletion_matroidComplex

#check TopComb.link_matroidComplex
/--
info: 'TopComb.link_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.link_matroidComplex

#check TopComb.isVertexDecomposable_matroidComplex
/--
info: 'TopComb.isVertexDecomposable_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_matroidComplex

#check TopComb.isShellable_matroidComplex
/--
info: 'TopComb.isShellable_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_matroidComplex

#check TopComb.IsShellable.exists_homotopyEquiv_sphereBouquet_poly
/--
info: 'TopComb.IsShellable.exists_homotopyEquiv_sphereBouquet_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.exists_homotopyEquiv_sphereBouquet_poly

#check TopComb.exists_homotopyEquiv_sphereBouquet_matroidComplex
/--
info: 'TopComb.exists_homotopyEquiv_sphereBouquet_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_sphereBouquet_matroidComplex

#check TopComb.IsCircuitFamily
/--
info: 'TopComb.IsCircuitFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircuitFamily

#check TopComb.IsCircuitFamily.exists_insert
/--
info: 'TopComb.IsCircuitFamily.exists_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircuitFamily.exists_insert

#check TopComb.matroidOfCircuits
/--
info: 'TopComb.matroidOfCircuits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidOfCircuits

#check TopComb.indep_matroidOfCircuits
/--
info: 'TopComb.indep_matroidOfCircuits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indep_matroidOfCircuits

#check TopComb.indep_matroidOfCircuits'
/--
info: 'TopComb.indep_matroidOfCircuits'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indep_matroidOfCircuits'

#check TopComb.isCircuit_matroidOfCircuits
/--
info: 'TopComb.isCircuit_matroidOfCircuits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCircuit_matroidOfCircuits

#check TopComb.finitary_matroidOfCircuits
/--
info: 'TopComb.finitary_matroidOfCircuits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitary_matroidOfCircuits

#check TopComb.isCircuitFamily_setOf_isCircuit
/--
info: 'TopComb.isCircuitFamily_setOf_isCircuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCircuitFamily_setOf_isCircuit

#check TopComb.matroidEquivCircuitFamily
/--
info: 'TopComb.matroidEquivCircuitFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidEquivCircuitFamily

#check TopComb.isMinimalNonFace_matroidComplex_iff
/--
info: 'TopComb.isMinimalNonFace_matroidComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinimalNonFace_matroidComplex_iff
