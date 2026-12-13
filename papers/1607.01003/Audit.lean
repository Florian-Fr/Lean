import IntersectionPatterns.Core
import IntersectionPatterns.Colored
import IntersectionPatterns.Kneser
import IntersectionPatterns.Obstructions
import IntersectionPatterns.Equivariant
import IntersectionPatterns.Kriz

/-!
# Statement and axiom audit for arXiv:1607.01003: Sections 2–4

The indexed theorems use only the three foundational axioms listed in each guard. Example 4.9
and Sections 5–6 are audited in `AuditPart2.lean`; each file imports only the modules it checks.
-/

#check IntersectionPatterns.Conjecture_4_12

#check IntersectionPatterns.counterexampleComplex

#check IntersectionPatterns.lemma_3_1

/--
info: 'IntersectionPatterns.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_3_1

#check IntersectionPatterns.lemma_4_1

/--
info: 'IntersectionPatterns.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_4_1

#check IntersectionPatterns.lemma_4_2

/--
info: 'IntersectionPatterns.lemma_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_4_2

#check IntersectionPatterns.lemma_4_4

/--
info: 'IntersectionPatterns.lemma_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_4_4

#check IntersectionPatterns.theorem_4_5

/--
info: 'IntersectionPatterns.theorem_4_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_4_5

#check IntersectionPatterns.corollary_4_6

/--
info: 'IntersectionPatterns.corollary_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_6

#check IntersectionPatterns.corollary_4_7

/--
info: 'IntersectionPatterns.corollary_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_7

#check IntersectionPatterns.theorem_2_3

/--
info: 'IntersectionPatterns.theorem_2_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_2_3

#check IntersectionPatterns.theorem_2_4

/--
info: 'IntersectionPatterns.theorem_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_2_4

#check IntersectionPatterns.remark_4_10_labeled

/--
info: 'IntersectionPatterns.remark_4_10_labeled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.remark_4_10_labeled

#check IntersectionPatterns.remark_4_10

/--
info: 'IntersectionPatterns.remark_4_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.remark_4_10

#check IntersectionPatterns.corollary_4_13

/--
info: 'IntersectionPatterns.corollary_4_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_13

#check IntersectionPatterns.kneserHypergraph_lower_bound

/--
info: 'IntersectionPatterns.kneserHypergraph_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.kneserHypergraph_lower_bound

#check IntersectionPatterns.kneserHypergraph_chromatic_lower_bound

/--
info: 'IntersectionPatterns.kneserHypergraph_chromatic_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.kneserHypergraph_chromatic_lower_bound

#check IntersectionPatterns.theorem_3_2

/--
info: 'IntersectionPatterns.theorem_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_3_2

#check IntersectionPatterns.theorem_3_2_family

/--
info: 'IntersectionPatterns.theorem_3_2_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_3_2_family

#check IntersectionPatterns.theorem_3_2_graph

/--
info: 'IntersectionPatterns.theorem_3_2_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_3_2_graph

#check IntersectionPatterns.theorem_3_2_chromatic

/--
info: 'IntersectionPatterns.theorem_3_2_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_3_2_chromatic

#check IntersectionPatterns.theorem_4_14

/--
info: 'IntersectionPatterns.theorem_4_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_4_14

#check IntersectionPatterns.counterexampleComplex_colorable

/--
info: 'IntersectionPatterns.counterexampleComplex_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.counterexampleComplex_colorable

#check IntersectionPatterns.counterexampleComplex_chromatic

/--
info: 'IntersectionPatterns.counterexampleComplex_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.counterexampleComplex_chromatic

#check IntersectionPatterns.example_4_11

/--
info: 'IntersectionPatterns.example_4_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_11

#check IntersectionPatterns.not_corollary_4_7_colorability

/--
info: 'IntersectionPatterns.not_corollary_4_7_colorability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.not_corollary_4_7_colorability

#check IntersectionPatterns.not_corollary_4_7

/--
info: 'IntersectionPatterns.not_corollary_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.not_corollary_4_7

#check IntersectionPatterns.corollary_4_15_not_colorable

/--
info: 'IntersectionPatterns.corollary_4_15_not_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_15_not_colorable

#check IntersectionPatterns.corollary_4_15

/--
info: 'IntersectionPatterns.corollary_4_15' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_15

#check IntersectionPatterns.theorem_4_3

/--
info: 'IntersectionPatterns.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_4_3

#check IntersectionPatterns.theorem_4_3_colorable

/--
info: 'IntersectionPatterns.theorem_4_3_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_4_3_colorable

#check IntersectionPatterns.dolnikov

/--
info: 'IntersectionPatterns.dolnikov' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.dolnikov

#check IntersectionPatterns.corollary_4_6_tverbergNumber

/--
info: 'IntersectionPatterns.corollary_4_6_tverbergNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_4_6_tverbergNumber

#check IntersectionPatterns.sum_card_le_of_faces

/--
info: 'IntersectionPatterns.sum_card_le_of_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.sum_card_le_of_faces

#check IntersectionPatterns.krizWidth_minNonfaces_le

/--
info: 'IntersectionPatterns.krizWidth_minNonfaces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.krizWidth_minNonfaces_le

#check IntersectionPatterns.kriz_le_corollary_4_7

/--
info: 'IntersectionPatterns.kriz_le_corollary_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.kriz_le_corollary_4_7

#check IntersectionPatterns.example_4_8

/--
info: 'IntersectionPatterns.example_4_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_8

#check IntersectionPatterns.example_4_8_corollary_4_7

/--
info: 'IntersectionPatterns.example_4_8_corollary_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_8_corollary_4_7

#check IntersectionPatterns.example_4_8_chromatic

/--
info: 'IntersectionPatterns.example_4_8_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_8_chromatic

#check IntersectionPatterns.conjecture_4_12_of_isPrimePow

/--
info: 'IntersectionPatterns.conjecture_4_12_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.conjecture_4_12_of_isPrimePow
