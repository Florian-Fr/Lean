module

import TopComb.Simplicial.CSTriangulation
import TopComb.Simplicial.Staircase

/-!
# Axiom audit of the library: staircase triangulations and centrally symmetric triangulations

Run with `lake env lean -DwarningAsError=true Audit/Staircase.lean` from `lib/`.
From the formalization of arXiv:2509.07247 (Remark 2.3 and Theorem 6.4): the staircase map from
a product of two order complexes to the order complex of the product poset, and centrally
symmetric triangulations of spheres (also used by arXiv:2309.14539).
-/

#check TopComb.Staircase.stair_isChainWeight

/--
info: 'TopComb.Staircase.stair_isChainWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Staircase.stair_isChainWeight

#check TopComb.Staircase.continuous_stair

/--
info: 'TopComb.Staircase.continuous_stair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Staircase.continuous_stair

#check TopComb.Staircase.stair_map

/--
info: 'TopComb.Staircase.stair_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Staircase.stair_map

#check TopComb.CSTriangulation.finite_vertices

/--
info: 'TopComb.CSTriangulation.finite_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.finite_vertices

#check TopComb.CSTriangulation.symm_neg

/--
info: 'TopComb.CSTriangulation.symm_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.symm_neg
