module

import EuclideanRips

/-!
# Statements and transitive axioms

The results of arXiv:1602.04131 formalized by this package, the structural steps
in the finite Euclidean realization theorem, and the geometric lemmas behind
Proposition 3.6.
-/

#check EuclideanRips.remark_1_4_strict
/-- info: 'EuclideanRips.remark_1_4_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_1_4_strict

#check EuclideanRips.remark_1_4_closed
/-- info: 'EuclideanRips.remark_1_4_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_1_4_closed

#check EuclideanRips.lemma_5_3
/-- info: 'EuclideanRips.lemma_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_5_3

#check EuclideanRips.lemma_5_3_of_nonempty
/-- info: 'EuclideanRips.lemma_5_3_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_5_3_of_nonempty

#check EuclideanRips.theorem_5_4_forall
/-- info: 'EuclideanRips.theorem_5_4_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_5_4_forall

#check EuclideanRips.theorem_5_4
/-- info: 'EuclideanRips.theorem_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_5_4

#check EuclideanRips.theorem_II
/-- info: 'EuclideanRips.theorem_II' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_II

#check EuclideanRips.scaleHomeomorph
/-- info: 'EuclideanRips.scaleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.scaleHomeomorph

#check EuclideanRips.starConvex_openStar
/-- info: 'EuclideanRips.starConvex_openStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.starConvex_openStar

#check EuclideanRips.openStar_nonempty_iff
/-- info: 'EuclideanRips.openStar_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.openStar_nonempty_iff

#check EuclideanRips.openStar_eq_iInter
/-- info: 'EuclideanRips.openStar_eq_iInter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.openStar_eq_iInter

#check EuclideanRips.rips_model_of_stars
/-- info: 'EuclideanRips.rips_model_of_stars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.rips_model_of_stars

#check EuclideanRips.range_proj
/-- info: 'EuclideanRips.range_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.range_proj

#check EuclideanRips.continuous_proj
/-- info: 'EuclideanRips.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.continuous_proj

#check EuclideanRips.shadow_eq_biUnion_card_le
/-- info: 'EuclideanRips.shadow_eq_biUnion_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.shadow_eq_biUnion_card_le

#check EuclideanRips.lemma_2_2
/-- info: 'EuclideanRips.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_2_2

#check EuclideanRips.proposition_3_1
/-- info: 'EuclideanRips.proposition_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_1

#check EuclideanRips.proposition_3_2
/-- info: 'EuclideanRips.proposition_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_2

#check EuclideanRips.proposition_3_2_of_convex
/-- info: 'EuclideanRips.proposition_3_2_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_2_of_convex

#check EuclideanRips.convex_dist_lt_dist
/-- info: 'EuclideanRips.convex_dist_lt_dist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.convex_dist_lt_dist

#check EuclideanRips.remark_3_5
/-- info: 'EuclideanRips.remark_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_3_5

#check EuclideanRips.proposition_3_6
/-- info: 'EuclideanRips.proposition_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_6

#check EuclideanRips.convexHull_inter_cases
/-- info: 'EuclideanRips.convexHull_inter_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.convexHull_inter_cases

#check EuclideanRips.exists_subsets_card_add_le
/-- info: 'EuclideanRips.exists_subsets_card_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.exists_subsets_card_add_le

#check EuclideanRips.proposition_4_1
/-- info: 'EuclideanRips.proposition_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_4_1

#check EuclideanRips.remark_4_2
/-- info: 'EuclideanRips.remark_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_2

#check EuclideanRips.remark_4_3
/-- info: 'EuclideanRips.remark_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_3

#check EuclideanRips.shadow_linkPts_subset
/-- info: 'EuclideanRips.shadow_linkPts_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.shadow_linkPts_subset

#check EuclideanRips.example_6_4
/-- info: 'EuclideanRips.example_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.example_6_4

#check EuclideanRips.example_6_4_homeomorph
/-- info: 'EuclideanRips.example_6_4_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.example_6_4_homeomorph

#check EuclideanRips.proposition_4_1_zerothHomotopy
/-- info: 'EuclideanRips.proposition_4_1_zerothHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_4_1_zerothHomotopy
