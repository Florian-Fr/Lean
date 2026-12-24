module

import CombinatorialAlgebraicTopology.Chapter20.Section3
import CombinatorialAlgebraicTopology.Chapter20.Section4
import CombinatorialAlgebraicTopology.Chapter20.Section6Signs

/-!
The generators of the first page for `Hom₊(C_m, K_n)`, arc pictures and the second tableau:
Section 20.3, Subsections 20.4.1 and 20.4.5, and Subsections 20.6.2 and 20.6.3.
-/



#check CombinatorialAlgebraicTopology.IsArc
/--
info: 'CombinatorialAlgebraicTopology.IsArc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.IsArc

#check CombinatorialAlgebraicTopology.definition_20_11
/--
info: 'CombinatorialAlgebraicTopology.definition_20_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_11

#check CombinatorialAlgebraicTopology.definition_20_11_equiv
/--
info: 'CombinatorialAlgebraicTopology.definition_20_11_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_11_equiv

#check CombinatorialAlgebraicTopology.definition_20_11_equiv_apply
/--
info: 'CombinatorialAlgebraicTopology.definition_20_11_equiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_11_equiv_apply

#check CombinatorialAlgebraicTopology.first_vertices
/--
info: 'CombinatorialAlgebraicTopology.first_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.first_vertices

#check CombinatorialAlgebraicTopology.marked_hull
/--
info: 'CombinatorialAlgebraicTopology.marked_hull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.marked_hull

#check CombinatorialAlgebraicTopology.display_20_7
/--
info: 'CombinatorialAlgebraicTopology.display_20_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_7

#check CombinatorialAlgebraicTopology.display_20_7_cocycle
/--
info: 'CombinatorialAlgebraicTopology.display_20_7_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_7_cocycle

#check CombinatorialAlgebraicTopology.display_20_7_representatives
/--
info: 'CombinatorialAlgebraicTopology.display_20_7_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_7_representatives

#check CombinatorialAlgebraicTopology.display_20_7_basis
/--
info: 'CombinatorialAlgebraicTopology.display_20_7_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_7_basis

#check CombinatorialAlgebraicTopology.first_page_generators
/--
info: 'CombinatorialAlgebraicTopology.first_page_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.first_page_generators

#check CombinatorialAlgebraicTopology.display_20_8
/--
info: 'CombinatorialAlgebraicTopology.display_20_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_8

#check CombinatorialAlgebraicTopology.display_20_8_cochains
/--
info: 'CombinatorialAlgebraicTopology.display_20_8_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_8_cochains

#check CombinatorialAlgebraicTopology.display_20_8_united
/--
info: 'CombinatorialAlgebraicTopology.display_20_8_united' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_8_united

#check CombinatorialAlgebraicTopology.reducedComplex
/--
info: 'CombinatorialAlgebraicTopology.reducedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.reducedComplex

#check CombinatorialAlgebraicTopology.proposition_20_12
/--
info: 'CombinatorialAlgebraicTopology.proposition_20_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_20_12

#check CombinatorialAlgebraicTopology.display_20_9
/--
info: 'CombinatorialAlgebraicTopology.display_20_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_9

#check CombinatorialAlgebraicTopology.definition_20_13
/--
info: 'CombinatorialAlgebraicTopology.definition_20_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_13

#check CombinatorialAlgebraicTopology.definition_20_13_distances
/--
info: 'CombinatorialAlgebraicTopology.definition_20_13_distances' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_13_distances

#check CombinatorialAlgebraicTopology.definition_20_13_vertices
/--
info: 'CombinatorialAlgebraicTopology.definition_20_13_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_13_vertices

#check CombinatorialAlgebraicTopology.definition_20_13_facets
/--
info: 'CombinatorialAlgebraicTopology.definition_20_13_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_13_facets

#check CombinatorialAlgebraicTopology.definition_20_13_zero
/--
info: 'CombinatorialAlgebraicTopology.definition_20_13_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_20_13_zero

#check CombinatorialAlgebraicTopology.proposition_20_14
/--
info: 'CombinatorialAlgebraicTopology.proposition_20_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_20_14

#check CombinatorialAlgebraicTopology.secondTableau
/--
info: 'CombinatorialAlgebraicTopology.secondTableau' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.secondTableau

#check CombinatorialAlgebraicTopology.second_tableau_zero
/--
info: 'CombinatorialAlgebraicTopology.second_tableau_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.second_tableau_zero

#check CombinatorialAlgebraicTopology.proposition_20_21
/--
info: 'CombinatorialAlgebraicTopology.proposition_20_21' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_20_21

#check CombinatorialAlgebraicTopology.proposition_20_21_last
/--
info: 'CombinatorialAlgebraicTopology.proposition_20_21_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_20_21_last

#check CombinatorialAlgebraicTopology.display_20_17
/--
info: 'CombinatorialAlgebraicTopology.display_20_17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_17

#check CombinatorialAlgebraicTopology.display_20_18
/--
info: 'CombinatorialAlgebraicTopology.display_20_18' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_18

#check CombinatorialAlgebraicTopology.display_20_20
/--
info: 'CombinatorialAlgebraicTopology.display_20_20' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_20

#check CombinatorialAlgebraicTopology.display_20_19_cochains
/--
info: 'CombinatorialAlgebraicTopology.display_20_19_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_19_cochains

#check CombinatorialAlgebraicTopology.display_20_19_united
/--
info: 'CombinatorialAlgebraicTopology.display_20_19_united' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_19_united

#check CombinatorialAlgebraicTopology.display_20_19
/--
info: 'CombinatorialAlgebraicTopology.display_20_19' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_20_19

#check CombinatorialAlgebraicTopology.table_20_1_coefficients
/--
info: 'CombinatorialAlgebraicTopology.table_20_1_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.table_20_1_coefficients

#check CombinatorialAlgebraicTopology.table_20_1_parity
/--
info: 'CombinatorialAlgebraicTopology.table_20_1_parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.table_20_1_parity

#check CombinatorialAlgebraicTopology.table_20_1
/--
info: 'CombinatorialAlgebraicTopology.table_20_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.table_20_1

#check CombinatorialAlgebraicTopology.table_20_1_proper
/--
info: 'CombinatorialAlgebraicTopology.table_20_1_proper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.table_20_1_proper
