module

import FreeAbelianPi1

/-! # Statements and axiom audit of arXiv:2109.11952

The definitions and the statement of every formalized result, and for each result a check that it
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run by
`scripts/verify.sh`. -/

#check FreeAbelianPi1.W
#check FreeAbelianPi1.IsSpur
#check FreeAbelianPi1.Compatible
#check FreeAbelianPi1.collapse
#check FreeAbelianPi1.collapseMap
#check FreeAbelianPi1.OrthogonalPair
#check FreeAbelianPi1.Word3
#check FreeAbelianPi1.Word3.IsNormal
#check FreeAbelianPi1.ThreePres
#check FreeAbelianPi1.ThreePres.dimS
#check FreeAbelianPi1.ThreePres.dimR
#check FreeAbelianPi1.ThreePres.relsOn
#check FreeAbelianPi1.ThreePres.Sparse
#check FreeAbelianPi1.ThreePres.Critical
#check FreeAbelianPi1.Word3.dropGen
#check FreeAbelianPi1.Word3.mergeGen
#check FreeAbelianPi1.Word3.map
#check FreeAbelianPi1.dropGens
#check FreeAbelianPi1.IsPlanarHypergraph

#check FreeAbelianPi1.theorem_1_1_a
/--
info: 'FreeAbelianPi1.theorem_1_1_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_1_1_a

#check FreeAbelianPi1.card_wVertex
/--
info: 'FreeAbelianPi1.card_wVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.card_wVertex

#check FreeAbelianPi1.lemma_2_2
/--
info: 'FreeAbelianPi1.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_2

#check FreeAbelianPi1.edgePathGroupWEquiv
/--
info: 'FreeAbelianPi1.edgePathGroupWEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.edgePathGroupWEquiv

#check FreeAbelianPi1.lemma_2_5_injOn
/--
info: 'FreeAbelianPi1.lemma_2_5_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_5_injOn

#check FreeAbelianPi1.lemma_2_5_faces
/--
info: 'FreeAbelianPi1.lemma_2_5_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_5_faces

#check FreeAbelianPi1.lemma_2_5
/--
info: 'FreeAbelianPi1.lemma_2_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_5

#check FreeAbelianPi1.IsSpur.collapseEdgePathEquiv
/--
info: 'FreeAbelianPi1.IsSpur.collapseEdgePathEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.IsSpur.collapseEdgePathEquiv

#check FreeAbelianPi1.lemma_2_6_a
/--
info: 'FreeAbelianPi1.lemma_2_6_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_6_a

#check FreeAbelianPi1.lemma_2_6_b
/--
info: 'FreeAbelianPi1.lemma_2_6_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_6_b

#check FreeAbelianPi1.lemma_2_7_even
/--
info: 'FreeAbelianPi1.lemma_2_7_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_7_even

#check FreeAbelianPi1.lemma_2_7_odd
/--
info: 'FreeAbelianPi1.lemma_2_7_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_2_7_odd

#check FreeAbelianPi1.exists_collapse_list
/--
info: 'FreeAbelianPi1.exists_collapse_list' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.exists_collapse_list

#check FreeAbelianPi1.theorem_2_8_even
/--
info: 'FreeAbelianPi1.theorem_2_8_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_2_8_even

#check FreeAbelianPi1.theorem_2_8_odd
/--
info: 'FreeAbelianPi1.theorem_2_8_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_2_8_odd

#check FreeAbelianPi1.lemma_3_2
/--
info: 'FreeAbelianPi1.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_3_2

#check FreeAbelianPi1.lemma_3_3
/--
info: 'FreeAbelianPi1.lemma_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.lemma_3_3

#check FreeAbelianPi1.ThreePres.choose_two_le_card
/--
info: 'FreeAbelianPi1.ThreePres.choose_two_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.choose_two_le_card

#check FreeAbelianPi1.proposition_3_5
/--
info: 'FreeAbelianPi1.proposition_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.proposition_3_5

#check FreeAbelianPi1.ThreePres.lemma_3_8
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_8

#check FreeAbelianPi1.ThreePres.lemma_3_9
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_9

#check FreeAbelianPi1.ThreePres.lemma_3_10
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_10

#check FreeAbelianPi1.ThreePres.lemma_3_13
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_13

#check FreeAbelianPi1.ThreePres.corollary_3_14
/--
info: 'FreeAbelianPi1.ThreePres.corollary_3_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.corollary_3_14

#check FreeAbelianPi1.ThreePres.lemma_3_15
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_15' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_15

#check FreeAbelianPi1.ThreePres.lemma_3_15_of_minimal
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_15_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_15_of_minimal

#check FreeAbelianPi1.ThreePres.lemma_3_16
/--
info: 'FreeAbelianPi1.ThreePres.lemma_3_16' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.lemma_3_16

#check FreeAbelianPi1.theorem_3_19
/--
info: 'FreeAbelianPi1.theorem_3_19' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_3_19

#check FreeAbelianPi1.theorem_3_19_le
/--
info: 'FreeAbelianPi1.theorem_3_19_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_3_19_le

#check FreeAbelianPi1.finrank_altSpan_le
/--
info: 'FreeAbelianPi1.finrank_altSpan_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.finrank_altSpan_le

#check FreeAbelianPi1.ThreePres.exists_choose_two_le
/--
info: 'FreeAbelianPi1.ThreePres.exists_choose_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.exists_choose_two_le

#check FreeAbelianPi1.ThreePres.theorem_3_20
/--
info: 'FreeAbelianPi1.ThreePres.theorem_3_20' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.theorem_3_20

#check FreeAbelianPi1.ThreePres.theorem_3_20'
/--
info: 'FreeAbelianPi1.ThreePres.theorem_3_20'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.ThreePres.theorem_3_20'

#check FreeAbelianPi1.theorem_3_21
/--
info: 'FreeAbelianPi1.theorem_3_21' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_3_21

#check FreeAbelianPi1.theorem_1_1_b
/--
info: 'FreeAbelianPi1.theorem_1_1_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeAbelianPi1.theorem_1_1_b
