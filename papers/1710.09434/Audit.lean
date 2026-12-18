import StableKneser

/-!
# Stable Kneser hypergraphs: statement and axiom audit

The numbered statements of arXiv:1710.09434 and the other theorems of this package depend only
on the axioms in the guards.
-/

#check StableKneser.Conjecture_3_9

#check StableKneser.theorem_2_1

/--
info: 'StableKneser.theorem_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_2_1

#check StableKneser.theorem_2_2

/--
info: 'StableKneser.theorem_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_2_2

#check StableKneser.theorem_3_1

/--
info: 'StableKneser.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_1

#check StableKneser.lemma_3_2

/--
info: 'StableKneser.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_3_2

#check StableKneser.lemma_3_2_stretched

/--
info: 'StableKneser.lemma_3_2_stretched' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_3_2_stretched

#check StableKneser.theorem_3_3_matching

/--
info: 'StableKneser.theorem_3_3_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_3_matching

#check StableKneser.theorem_3_3_paths

/--
info: 'StableKneser.theorem_3_3_paths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_3_paths

#check StableKneser.theorem_3_3_cycles

/--
info: 'StableKneser.theorem_3_3_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_3_cycles

#check StableKneser.theorem_3_4

/--
info: 'StableKneser.theorem_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_4

#check StableKneser.lemma_3_5

/--
info: 'StableKneser.lemma_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_3_5

#check StableKneser.theorem_3_6

/--
info: 'StableKneser.theorem_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_6

#check StableKneser.theorem_3_8

/--
info: 'StableKneser.theorem_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_8

#check StableKneser.theorem_3_10

/--
info: 'StableKneser.theorem_3_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_3_10

#check StableKneser.corollary_3_11

/--
info: 'StableKneser.corollary_3_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.corollary_3_11

#check StableKneser.alternatingRankEmb

#check StableKneser.alternatingClass

#check StableKneser.IsAlternatingStableUnion

#check StableKneser.consecutiveBlockColor

#check StableKneser.isAlternatingStableUnion_of_transversal

/--
info: 'StableKneser.isAlternatingStableUnion_of_transversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.isAlternatingStableUnion_of_transversal

#check StableKneser.familyChromatic_alternating_stable_kSets

/--
info: 'StableKneser.familyChromatic_alternating_stable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.familyChromatic_alternating_stable_kSets

#check StableKneser.alternatingClass_card

/--
info: 'StableKneser.alternatingClass_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.alternatingClass_card

#check StableKneser.alternatingClass_subset

/--
info: 'StableKneser.alternatingClass_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.alternatingClass_subset

#check StableKneser.alternatingClass_disjoint

/--
info: 'StableKneser.alternatingClass_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.alternatingClass_disjoint

#check StableKneser.alternatingClass_union

/--
info: 'StableKneser.alternatingClass_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.alternatingClass_union

#check StableKneser.consecutiveBlockColor_card_le

/--
info: 'StableKneser.consecutiveBlockColor_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.consecutiveBlockColor_card_le

#check StableKneser.theorem_4_1

/--
info: 'StableKneser.theorem_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_1

#check StableKneser.theorem_4_1_chromatic

/--
info: 'StableKneser.theorem_4_1_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_1_chromatic

#check StableKneser.theorem_4_2

/--
info: 'StableKneser.theorem_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_2

#check StableKneser.theorem_4_2_chromatic

/--
info: 'StableKneser.theorem_4_2_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_2_chromatic

#check StableKneser.theorem_4_3

/--
info: 'StableKneser.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_3

#check StableKneser.theorem_4_3_chromatic

/--
info: 'StableKneser.theorem_4_3_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_3_chromatic

#check StableKneser.lemma_4_5

/--
info: 'StableKneser.lemma_4_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_4_5

#check StableKneser.theorem_4_6

/--
info: 'StableKneser.theorem_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_6

#check StableKneser.theorem_4_6_chromatic

/--
info: 'StableKneser.theorem_4_6_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_6_chromatic

#check StableKneser.theorem_4_7

/--
info: 'StableKneser.theorem_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_7

#check StableKneser.theorem_4_7_chromatic

/--
info: 'StableKneser.theorem_4_7_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_7_chromatic

#check StableKneser.remark_after_4_6

/--
info: 'StableKneser.remark_after_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.remark_after_4_6

#check StableKneser.remark_after_4_6_not_bound

/--
info: 'StableKneser.remark_after_4_6_not_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.remark_after_4_6_not_bound

#check StableKneser.remark_after_4_7

/--
info: 'StableKneser.remark_after_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.remark_after_4_7

#check StableKneser.theorem_4_8

/--
info: 'StableKneser.theorem_4_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_8

#check StableKneser.theorem_4_9

/--
info: 'StableKneser.theorem_4_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_4_9

#check StableKneser.corollary_4_10

/--
info: 'StableKneser.corollary_4_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.corollary_4_10

#check StableKneser.tcd_two_sub_cd_two

/--
info: 'StableKneser.tcd_two_sub_cd_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.tcd_two_sub_cd_two

#check StableKneser.exists_tcd_two_sub_cd_two

/--
info: 'StableKneser.exists_tcd_two_sub_cd_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.exists_tcd_two_sub_cd_two

#check StableKneser.exists_ball_tcd_two_sub_cd_two

/--
info: 'StableKneser.exists_ball_tcd_two_sub_cd_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.exists_ball_tcd_two_sub_cd_two

#check StableKneser.StairBall.nonempty_homeomorph_closedBall

/--
info: 'StableKneser.StairBall.nonempty_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.StairBall.nonempty_homeomorph_closedBall

#check StableKneser.lemma_5_1_cohomologySphere

/--
info: 'StableKneser.lemma_5_1_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_5_1_cohomologySphere

#check StableKneser.lemma_5_1

/--
info: 'StableKneser.lemma_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.lemma_5_1

#check StableKneser.theorem_5_2

/--
info: 'StableKneser.theorem_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_5_2

#check StableKneser.theorem_5_2_chromatic

/--
info: 'StableKneser.theorem_5_2_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_5_2_chromatic

#check StableKneser.theorem_5_2_not_colorable

/--
info: 'StableKneser.theorem_5_2_not_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_5_2_not_colorable

#check StableKneser.example_5_3_chromatic

/--
info: 'StableKneser.example_5_3_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.example_5_3_chromatic

#check StableKneser.example_5_3_affine

/--
info: 'StableKneser.example_5_3_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.example_5_3_affine

#check StableKneser.example_5_3_no_map

/--
info: 'StableKneser.example_5_3_no_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.example_5_3_no_map

#check StableKneser.example_5_3_map

/--
info: 'StableKneser.example_5_3_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.example_5_3_map

#check StableKneser.example_5_3_map_iff

/--
info: 'StableKneser.example_5_3_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.example_5_3_map_iff

#check StableKneser.theorem_5_4

/--
info: 'StableKneser.theorem_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StableKneser.theorem_5_4
