module

import CombinatorialAlgebraicTopology.Chapter9.Section1Nonsimplices

/-!
# Axiom audit: Chapter 9, Section 1, minimal nonsimplices

The statements of the results of `CombinatorialAlgebraicTopology/Chapter9/Section1Nonsimplices.lean`,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check CombinatorialAlgebraicTopology.minimalNonsimplex_presentation
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_presentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_presentation

#check CombinatorialAlgebraicTopology.minimalNonsimplex_equiv
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_equiv

#check CombinatorialAlgebraicTopology.minimalNonsimplex_flag
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_flag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_flag

#check CombinatorialAlgebraicTopology.minimalNonsimplex_orderComplex
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_orderComplex

#check CombinatorialAlgebraicTopology.minimalNonsimplex_disconnected
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_disconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_disconnected

#check CombinatorialAlgebraicTopology.minimalNonsimplex_directedForests
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_directedForests' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_directedForests

#check CombinatorialAlgebraicTopology.minimalNonsimplex_rips
/--
info: 'CombinatorialAlgebraicTopology.minimalNonsimplex_rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.minimalNonsimplex_rips
