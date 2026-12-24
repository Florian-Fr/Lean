module

import CombinatorialAlgebraicTopology.Chapter19.Section3Bound
import CombinatorialAlgebraicTopology.Chapter19.Section3Examples
import CombinatorialAlgebraicTopology.Chapter19.Section3Gluing

/-!
# Axiom audit: examples of homology tests and Proposition 19.19 (pp. 341–346)
-/

#check CombinatorialAlgebraicTopology.homologyTestBound_eq_of_largest
/--
info: 'CombinatorialAlgebraicTopology.homologyTestBound_eq_of_largest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.homologyTestBound_eq_of_largest

#check CombinatorialAlgebraicTopology.homologyTestBound_le_chromaticNumber
/--
info: 'CombinatorialAlgebraicTopology.homologyTestBound_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.homologyTestBound_le_chromaticNumber

#check CombinatorialAlgebraicTopology.exists_largest_degree
/--
info: 'CombinatorialAlgebraicTopology.exists_largest_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.exists_largest_degree

#check CombinatorialAlgebraicTopology.example_19_3_4_1_complexes
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_1_complexes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_1_complexes

#check CombinatorialAlgebraicTopology.example_19_3_4_1_homology
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_1_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_1_homology

#check CombinatorialAlgebraicTopology.example_19_3_4_1
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_1

#check CombinatorialAlgebraicTopology.example_19_3_4_2_maximal_cells
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2_maximal_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2_maximal_cells

#check CombinatorialAlgebraicTopology.example_19_3_4_2_bip
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2_bip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2_bip

#check CombinatorialAlgebraicTopology.example_19_3_4_2_homology
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2_homology

#check CombinatorialAlgebraicTopology.example_19_3_4_2_complexes
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2_complexes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2_complexes

#check CombinatorialAlgebraicTopology.example_19_3_4_2_connected
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2_connected

#check CombinatorialAlgebraicTopology.example_19_3_4_2
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_2

#check CombinatorialAlgebraicTopology.example_19_3_4_3_chromaticNumber
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_chromaticNumber

#check CombinatorialAlgebraicTopology.example_19_3_4_3_star
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_star

#check CombinatorialAlgebraicTopology.example_19_3_4_3_bip_subgraph
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_bip_subgraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_bip_subgraph

#check CombinatorialAlgebraicTopology.example_19_3_4_3_bip
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_bip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_bip

#check CombinatorialAlgebraicTopology.example_19_3_4_3_pentagon
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_pentagon

#check CombinatorialAlgebraicTopology.example_19_3_4_3_path
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_path

#check CombinatorialAlgebraicTopology.example_19_3_4_3_connected
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3_connected

#check CombinatorialAlgebraicTopology.example_19_3_4_3
/--
info: 'CombinatorialAlgebraicTopology.example_19_3_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_19_3_4_3

#check CombinatorialAlgebraicTopology.proposition_19_19_triangle
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19_triangle

#check CombinatorialAlgebraicTopology.proposition_19_19_hom_triangle
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19_hom_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19_hom_triangle

#check CombinatorialAlgebraicTopology.proposition_19_19_edge
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19_edge

#check CombinatorialAlgebraicTopology.proposition_19_19
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19

#check CombinatorialAlgebraicTopology.proposition_19_19_homology
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19_homology

#check CombinatorialAlgebraicTopology.proposition_19_19_disjoint
/--
info: 'CombinatorialAlgebraicTopology.proposition_19_19_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.proposition_19_19_disjoint
