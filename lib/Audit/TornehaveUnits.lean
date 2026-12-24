module

import TopComb.BurnsideRing.TornehaveUnits.FiniteLieGroups

/-! Axiom checks for the theorem of Tornehave on the units of the Burnside ring of a finite 2-group
(tom Dieck, *Transformation Groups*, IV (2.11)). -/

#check @TopComb.TornehaveUnits.IsRealized
/--
info: 'TopComb.TornehaveUnits.IsRealized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.IsRealized

#check @TopComb.TornehaveUnits.HasSignMarks
/--
info: 'TopComb.TornehaveUnits.HasSignMarks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.HasSignMarks

#check @TopComb.TornehaveUnits.isUnit_iff_hasSignMarks
/--
info: 'TopComb.TornehaveUnits.isUnit_iff_hasSignMarks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isUnit_iff_hasSignMarks

#check @TopComb.TornehaveUnits.isRealized_iff_exists_eq
/--
info: 'TopComb.TornehaveUnits.isRealized_iff_exists_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_iff_exists_eq

#check @TopComb.TornehaveUnits.IsRealized.of_rep
/--
info: 'TopComb.TornehaveUnits.IsRealized.of_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.IsRealized.of_rep

#check @TopComb.TornehaveUnits.IsRealized.mul
/--
info: 'TopComb.TornehaveUnits.IsRealized.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.IsRealized.mul

#check @TopComb.TornehaveUnits.isRealized_one
/--
info: 'TopComb.TornehaveUnits.isRealized_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_one

#check @TopComb.TornehaveUnits.isRealized_neg_one
/--
info: 'TopComb.TornehaveUnits.isRealized_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_neg_one

#check @TopComb.TornehaveUnits.IsRealized.of_neg
/--
info: 'TopComb.TornehaveUnits.IsRealized.of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.IsRealized.of_neg

#check @TopComb.TornehaveUnits.IsRealized.res_quotient
/--
info: 'TopComb.TornehaveUnits.IsRealized.res_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.IsRealized.res_quotient

#check @TopComb.TornehaveUnits.inflatePart
/--
info: 'TopComb.TornehaveUnits.inflatePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.inflatePart

#check @TopComb.TornehaveUnits.mark_inflatePart
/--
info: 'TopComb.TornehaveUnits.mark_inflatePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.mark_inflatePart

#check @TopComb.TornehaveUnits.isRealized_inflatePart
/--
info: 'TopComb.TornehaveUnits.isRealized_inflatePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_inflatePart

#check @TopComb.TornehaveUnits.isRealized_of_mul_inflatePart
/--
info: 'TopComb.TornehaveUnits.isRealized_of_mul_inflatePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_mul_inflatePart

#check @TopComb.TornehaveUnits.weylPreimage_zpowers_mk
/--
info: 'TopComb.TornehaveUnits.weylPreimage_zpowers_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.weylPreimage_zpowers_mk

#check @TopComb.TornehaveUnits.mark_conj_sup_zpowers
/--
info: 'TopComb.TornehaveUnits.mark_conj_sup_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.mark_conj_sup_zpowers

#check @TopComb.TornehaveUnits.card_dvd_sum_mark_sup_zpowers
/--
info: 'TopComb.TornehaveUnits.card_dvd_sum_mark_sup_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.card_dvd_sum_mark_sup_zpowers

#check @TopComb.TornehaveUnits.homOfInvolution
/--
info: 'TopComb.TornehaveUnits.homOfInvolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.homOfInvolution

#check @TopComb.TornehaveUnits.four_dvd_of_involutions
/--
info: 'TopComb.TornehaveUnits.four_dvd_of_involutions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.four_dvd_of_involutions

#check @TopComb.TornehaveUnits.mark_eq_mul_of_involutions
/--
info: 'TopComb.TornehaveUnits.mark_eq_mul_of_involutions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.mark_eq_mul_of_involutions

#check @TopComb.TornehaveUnits.eq_mul_inflatePart
/--
info: 'TopComb.TornehaveUnits.eq_mul_inflatePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.eq_mul_inflatePart

#check @TopComb.TornehaveUnits.isRealized_of_central_plane
/--
info: 'TopComb.TornehaveUnits.isRealized_of_central_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_central_plane

#check @TopComb.TornehaveUnits.sum_character_eq_card_mul_finrank
/--
info: 'TopComb.TornehaveUnits.sum_character_eq_card_mul_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.sum_character_eq_card_mul_finrank

#check @TopComb.TornehaveUnits.sum_indTerm_one
/--
info: 'TopComb.TornehaveUnits.sum_indTerm_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.sum_indTerm_one

#check @TopComb.TornehaveUnits.sum_indTerm_eq
/--
info: 'TopComb.TornehaveUnits.sum_indTerm_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.sum_indTerm_eq

#check @TopComb.TornehaveUnits.card_mul_finrank_ind
/--
info: 'TopComb.TornehaveUnits.card_mul_finrank_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.card_mul_finrank_ind

#check @TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_le
/--
info: 'TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_le

#check @TopComb.TornehaveUnits.card_eq_two_mul_card_inf
/--
info: 'TopComb.TornehaveUnits.card_eq_two_mul_card_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.card_eq_two_mul_card_inf

#check @TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_not_le
/--
info: 'TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.finrank_repFixedSpace_ind_of_not_le

#check @TopComb.TornehaveUnits.FourGroup
/--
info: 'TopComb.TornehaveUnits.FourGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup

#check @TopComb.TornehaveUnits.FourGroup.bijective_elements
/--
info: 'TopComb.TornehaveUnits.FourGroup.bijective_elements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.bijective_elements

#check @TopComb.TornehaveUnits.FourGroup.sum_elements
/--
info: 'TopComb.TornehaveUnits.FourGroup.sum_elements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.sum_elements

#check @TopComb.TornehaveUnits.FourGroup.mem_of_mem
/--
info: 'TopComb.TornehaveUnits.FourGroup.mem_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.mem_of_mem

#check @TopComb.TornehaveUnits.FourGroup.z_mem_C
/--
info: 'TopComb.TornehaveUnits.FourGroup.z_mem_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.z_mem_C

#check @TopComb.TornehaveUnits.FourGroup.l_mem_C
/--
info: 'TopComb.TornehaveUnits.FourGroup.l_mem_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.l_mem_C

#check @TopComb.TornehaveUnits.FourGroup.normal_l
/--
info: 'TopComb.TornehaveUnits.FourGroup.normal_l' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.normal_l

#check @TopComb.TornehaveUnits.FourGroup.l_mem_normalizer
/--
info: 'TopComb.TornehaveUnits.FourGroup.l_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.l_mem_normalizer

#check @TopComb.TornehaveUnits.FourGroup.map_conj_l
/--
info: 'TopComb.TornehaveUnits.FourGroup.map_conj_l' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.map_conj_l

#check @TopComb.TornehaveUnits.FourGroup.mark_eq_mul
/--
info: 'TopComb.TornehaveUnits.FourGroup.mark_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.mark_eq_mul

#check @TopComb.TornehaveUnits.FourGroup.mark_conj_l
/--
info: 'TopComb.TornehaveUnits.FourGroup.mark_conj_l' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.mark_conj_l

#check @TopComb.TornehaveUnits.FourGroup.mark_eq_of_not_le
/--
info: 'TopComb.TornehaveUnits.FourGroup.mark_eq_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.mark_eq_of_not_le

#check @TopComb.TornehaveUnits.FourGroup.isRealized
/--
info: 'TopComb.TornehaveUnits.FourGroup.isRealized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.FourGroup.isRealized

#check @TopComb.TornehaveUnits.exists_fourGroup
/--
info: 'TopComb.TornehaveUnits.exists_fourGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.exists_fourGroup

#check @TopComb.TornehaveUnits.isRealized_of_normal_plane
/--
info: 'TopComb.TornehaveUnits.isRealized_of_normal_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_normal_plane

#check @TopComb.TornehaveUnits.exists_simple_notMem_ker
/--
info: 'TopComb.TornehaveUnits.exists_simple_notMem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.exists_simple_notMem_ker

#check @TopComb.TornehaveUnits.isRealized_of_card_two
/--
info: 'TopComb.TornehaveUnits.isRealized_of_card_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_card_two

#check @TopComb.TornehaveUnits.isRealized_of_frame
/--
info: 'TopComb.TornehaveUnits.isRealized_of_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_frame

#check @TopComb.TornehaveUnits.card_ne_two_of_involution
/--
info: 'TopComb.TornehaveUnits.card_ne_two_of_involution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.card_ne_two_of_involution

#check @TopComb.TornehaveUnits.isRealized_of_no_plane
/--
info: 'TopComb.TornehaveUnits.isRealized_of_no_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_no_plane

#check @TopComb.TornehaveUnits.isRealized_of_hasSignMarks
/--
info: 'TopComb.TornehaveUnits.isRealized_of_hasSignMarks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TornehaveUnits.isRealized_of_hasSignMarks

#check @TopComb.BurnsideRing.exists_eq_representationUnits_of_isPGroup
/--
info: 'TopComb.BurnsideRing.exists_eq_representationUnits_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eq_representationUnits_of_isPGroup

#check @TopComb.BurnsideRing.unitHom_surjective_of_isPGroup
/--
info: 'TopComb.BurnsideRing.unitHom_surjective_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitHom_surjective_of_isPGroup

#check @TopComb.LieBurnsideRing.unitHom_surjective_of_isPGroup
/--
info: 'TopComb.LieBurnsideRing.unitHom_surjective_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.unitHom_surjective_of_isPGroup
