module

import TopComb.LeraySchauder.SubspaceReduction
import TopComb.LeraySchauder.CompactMap
import TopComb.LeraySchauder.WindingNumber
import TopComb.LeraySchauder.Degree
import TopComb.LeraySchauder.FreeZeros
import TopComb.LeraySchauder.EquivariantComparison
import TopComb.LeraySchauder.FiniteOrder
import TopComb.LeraySchauder.NearbySubspace
import TopComb.LeraySchauder.CyclicComparison
import TopComb.LeraySchauder.SubmanifoldFixedPoints
import TopComb.LeraySchauder.OneOrbitType

/-! Compact maps, the winding number and the degree of a compact vector field, and equivariant
comparison of winding numbers. -/

#check @TopComb.LeraySchauder.linearMap_det_one_sub_comp_comm
/--
info: 'TopComb.LeraySchauder.linearMap_det_one_sub_comp_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.linearMap_det_one_sub_comp_comm

#check @TopComb.LeraySchauder.isBounded_preimage_linearIsometry
/--
info: 'TopComb.LeraySchauder.isBounded_preimage_linearIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isBounded_preimage_linearIsometry

#check @TopComb.LeraySchauder.exists_pos_forall_le_norm
/--
info: 'TopComb.LeraySchauder.exists_pos_forall_le_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_pos_forall_le_norm

#check @TopComb.LeraySchauder.exists_norm_lt_forall_det_ne_zero
/--
info: 'TopComb.LeraySchauder.exists_norm_lt_forall_det_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_norm_lt_forall_det_ne_zero

#check @TopComb.LeraySchauder.brouwerDegree_id_sub_linearIsometry
/--
info: 'TopComb.LeraySchauder.brouwerDegree_id_sub_linearIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.brouwerDegree_id_sub_linearIsometry

#check @TopComb.LeraySchauder.IsCompactMapOn
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn

#check @TopComb.LeraySchauder.IsCompactField
/--
info: 'TopComb.LeraySchauder.IsCompactField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField

#check @TopComb.LeraySchauder.IsCompactMapOn.mono
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.mono

#check @TopComb.LeraySchauder.IsCompactMapOn.congr
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.congr

#check @TopComb.LeraySchauder.IsCompactMapOn.const
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.const

#check @TopComb.LeraySchauder.IsCompactMapOn.continuous_comp
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.continuous_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.continuous_comp

#check @TopComb.LeraySchauder.IsCompactMapOn.comp
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.comp

#check @TopComb.LeraySchauder.IsCompactMapOn.prodMk
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.prodMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.prodMk

#check @TopComb.LeraySchauder.IsCompactMapOn.add
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.add

#check @TopComb.LeraySchauder.IsCompactMapOn.sub
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.sub

#check @TopComb.LeraySchauder.IsCompactMapOn.neg
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.neg

#check @TopComb.LeraySchauder.IsCompactMapOn.smul
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.smul

#check @TopComb.LeraySchauder.IsCompactMapOn.of_isCompact
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.of_isCompact

#check @TopComb.LeraySchauder.IsCompactMapOn.isCompact_closure_image
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.isCompact_closure_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.isCompact_closure_image

#check @TopComb.LeraySchauder.isCompactMapOn_iff
/--
info: 'TopComb.LeraySchauder.isCompactMapOn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isCompactMapOn_iff

#check @TopComb.LeraySchauder.IsCompactField.mono
/--
info: 'TopComb.LeraySchauder.IsCompactField.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.mono

#check @TopComb.LeraySchauder.IsCompactField.congr
/--
info: 'TopComb.LeraySchauder.IsCompactField.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.congr

#check @TopComb.LeraySchauder.IsCompactField.continuousOn
/--
info: 'TopComb.LeraySchauder.IsCompactField.continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.continuousOn

#check @TopComb.LeraySchauder.IsCompactField.id
/--
info: 'TopComb.LeraySchauder.IsCompactField.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.id

#check @TopComb.LeraySchauder.IsCompactField.sub_const
/--
info: 'TopComb.LeraySchauder.IsCompactField.sub_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.sub_const

#check @TopComb.LeraySchauder.IsCompactField.of_finiteDimensional
/--
info: 'TopComb.LeraySchauder.IsCompactField.of_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.of_finiteDimensional

#check @TopComb.LeraySchauder.exists_pos_forall_le_norm_sub
/--
info: 'TopComb.LeraySchauder.exists_pos_forall_le_norm_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_pos_forall_le_norm_sub

#check @TopComb.LeraySchauder.IsCompactField.exists_pos_forall_le_norm
/--
info: 'TopComb.LeraySchauder.IsCompactField.exists_pos_forall_le_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactField.exists_pos_forall_le_norm

#check @TopComb.LeraySchauder.exists_schauderProjection
/--
info: 'TopComb.LeraySchauder.exists_schauderProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_schauderProjection

#check @TopComb.LeraySchauder.exists_finiteDimensional_approx
/--
info: 'TopComb.LeraySchauder.exists_finiteDimensional_approx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_finiteDimensional_approx

#check @TopComb.LeraySchauder.exists_continuous_eqOn
/--
info: 'TopComb.LeraySchauder.exists_continuous_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_continuous_eqOn

#check @TopComb.LeraySchauder.traceDegree
/--
info: 'TopComb.LeraySchauder.traceDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.traceDegree

#check @TopComb.LeraySchauder.IsTraceDegree
/--
info: 'TopComb.LeraySchauder.IsTraceDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsTraceDegree

#check @TopComb.LeraySchauder.windingNumber
/--
info: 'TopComb.LeraySchauder.windingNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber

#check @TopComb.LeraySchauder.traceDegree_eq_of_homotopy
/--
info: 'TopComb.LeraySchauder.traceDegree_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.traceDegree_eq_of_homotopy

#check @TopComb.LeraySchauder.traceDegree_comp
/--
info: 'TopComb.LeraySchauder.traceDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.traceDegree_comp

#check @TopComb.LeraySchauder.traceDegree_eq_traceDegree
/--
info: 'TopComb.LeraySchauder.traceDegree_eq_traceDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.traceDegree_eq_traceDegree

#check @TopComb.LeraySchauder.windingNumber_eq_traceDegree
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_traceDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_traceDegree

#check @TopComb.LeraySchauder.exists_trace_approx
/--
info: 'TopComb.LeraySchauder.exists_trace_approx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_trace_approx

#check @TopComb.LeraySchauder.windingNumber_congr
/--
info: 'TopComb.LeraySchauder.windingNumber_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_congr

#check @TopComb.LeraySchauder.windingNumber_eq_of_homotopy
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_of_homotopy

#check @TopComb.LeraySchauder.windingNumber_eq_of_segment
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_of_segment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_of_segment

#check @TopComb.LeraySchauder.windingNumber_eq_of_norm_sub_lt
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_of_norm_sub_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_of_norm_sub_lt

#check @TopComb.LeraySchauder.degree
/--
info: 'TopComb.LeraySchauder.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree

#check @TopComb.LeraySchauder.degree_zero
/--
info: 'TopComb.LeraySchauder.degree_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_zero

#check @TopComb.LeraySchauder.degree_sub_const
/--
info: 'TopComb.LeraySchauder.degree_sub_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_sub_const

#check @TopComb.LeraySchauder.degree_congr
/--
info: 'TopComb.LeraySchauder.degree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_congr

#check @TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_ne
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_ne

#check @TopComb.LeraySchauder.exists_mem_eq_zero_of_windingNumber_ne_zero
/--
info: 'TopComb.LeraySchauder.exists_mem_eq_zero_of_windingNumber_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_mem_eq_zero_of_windingNumber_ne_zero

#check @TopComb.LeraySchauder.exists_mem_eq_of_degree_ne_zero
/--
info: 'TopComb.LeraySchauder.exists_mem_eq_of_degree_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_mem_eq_of_degree_ne_zero

#check @TopComb.LeraySchauder.degree_eq_of_homotopy
/--
info: 'TopComb.LeraySchauder.degree_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_eq_of_homotopy

#check @TopComb.LeraySchauder.degree_eq_of_path
/--
info: 'TopComb.LeraySchauder.degree_eq_of_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_eq_of_path

#check @TopComb.LeraySchauder.degree_id_of_mem
/--
info: 'TopComb.LeraySchauder.degree_id_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_id_of_mem

#check @TopComb.LeraySchauder.degree_id_of_notMem
/--
info: 'TopComb.LeraySchauder.degree_id_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_id_of_notMem

#check @TopComb.LeraySchauder.windingNumber_eq_add
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_add

#check @TopComb.LeraySchauder.windingNumber_eq_of_subset
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_of_subset

#check @TopComb.LeraySchauder.windingNumber_id_sub_linearIsometry
/--
info: 'TopComb.LeraySchauder.windingNumber_id_sub_linearIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_id_sub_linearIsometry

#check @TopComb.LeraySchauder.windingNumber_conj
/--
info: 'TopComb.LeraySchauder.windingNumber_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_conj

#check @TopComb.LeraySchauder.windingNumber_eq_brouwerDegree
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_brouwerDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_brouwerDegree

#check @TopComb.LeraySchauder.degree_eq_brouwerDegree
/--
info: 'TopComb.LeraySchauder.degree_eq_brouwerDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.degree_eq_brouwerDegree

#check @TopComb.LeraySchauder.odd_windingNumber
/--
info: 'TopComb.LeraySchauder.odd_windingNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.odd_windingNumber

#check @TopComb.LeraySchauder.windingNumber_eq_one_of_forall_ne_smul
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_one_of_forall_ne_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_one_of_forall_ne_smul

#check @TopComb.LeraySchauder.card_dvd_sum_of_character
/--
info: 'TopComb.LeraySchauder.card_dvd_sum_of_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_sum_of_character

#check @TopComb.LeraySchauder.brouwerDegree_eq_sum_balls
/--
info: 'TopComb.LeraySchauder.brouwerDegree_eq_sum_balls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.brouwerDegree_eq_sum_balls

#check @TopComb.LeraySchauder.orientationCharacter
/--
info: 'TopComb.LeraySchauder.orientationCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.orientationCharacter

#check @TopComb.LeraySchauder.card_dvd_brouwerDegree_of_finite_zeros
/--
info: 'TopComb.LeraySchauder.card_dvd_brouwerDegree_of_finite_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_brouwerDegree_of_finite_zeros

#check @TopComb.LeraySchauder.card_dvd_brouwerDegree_of_free_zeros
/--
info: 'TopComb.LeraySchauder.card_dvd_brouwerDegree_of_free_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_brouwerDegree_of_free_zeros

#check @TopComb.LeraySchauder.exists_equivariant_extension
/--
info: 'TopComb.LeraySchauder.exists_equivariant_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_equivariant_extension

#check @TopComb.LeraySchauder.card_dvd_brouwerDegree_sub
/--
info: 'TopComb.LeraySchauder.card_dvd_brouwerDegree_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_brouwerDegree_sub

#check @TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le_complex
/--
info: 'TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le_complex

#check @TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le
/--
info: 'TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le

#check @TopComb.LeraySchauder.IsCloseTo
/--
info: 'TopComb.LeraySchauder.IsCloseTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCloseTo

#check @TopComb.LeraySchauder.exists_finiteDimensional_forall_norm_sub_lt
/--
info: 'TopComb.LeraySchauder.exists_finiteDimensional_forall_norm_sub_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_finiteDimensional_forall_norm_sub_lt

#check @TopComb.LeraySchauder.exists_invariant_finiteDimensional
/--
info: 'TopComb.LeraySchauder.exists_invariant_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_invariant_finiteDimensional

#check @TopComb.LeraySchauder.exists_orthonormalBasis_inner_map_eq_zero
/--
info: 'TopComb.LeraySchauder.exists_orthonormalBasis_inner_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_orthonormalBasis_inner_map_eq_zero

#check @TopComb.LeraySchauder.exists_linearIsometryEquiv_norm_sub_le
/--
info: 'TopComb.LeraySchauder.exists_linearIsometryEquiv_norm_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_linearIsometryEquiv_norm_sub_le

#check @TopComb.LeraySchauder.norm_pow_sub_pow_le
/--
info: 'TopComb.LeraySchauder.norm_pow_sub_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.norm_pow_sub_pow_le

#check @TopComb.LeraySchauder.exists_isometry_finiteOrder_of_isCloseTo
/--
info: 'TopComb.LeraySchauder.exists_isometry_finiteOrder_of_isCloseTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isometry_finiteOrder_of_isCloseTo

#check @TopComb.LeraySchauder.isCompactOperator_sub_of_equivariant
/--
info: 'TopComb.LeraySchauder.isCompactOperator_sub_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isCompactOperator_sub_of_equivariant

#check @TopComb.LeraySchauder.card_dvd_windingNumber_sub
/--
info: 'TopComb.LeraySchauder.card_dvd_windingNumber_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_windingNumber_sub

#check @TopComb.LeraySchauder.isSmoothSubmanifold_unitSphere
/--
info: 'TopComb.LeraySchauder.isSmoothSubmanifold_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isSmoothSubmanifold_unitSphere

#check @TopComb.LeraySchauder.exists_nhds_forall_apply_eq
/--
info: 'TopComb.LeraySchauder.exists_nhds_forall_apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_nhds_forall_apply_eq

#check @TopComb.LeraySchauder.eqOn_id_of_isSmoothSubmanifold
/--
info: 'TopComb.LeraySchauder.eqOn_id_of_isSmoothSubmanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.eqOn_id_of_isSmoothSubmanifold

#check @TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_mem
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_mem

#check @TopComb.LeraySchauder.index_dvd_windingNumber_sub
/--
info: 'TopComb.LeraySchauder.index_dvd_windingNumber_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.index_dvd_windingNumber_sub

#check @TopComb.LeraySchauder.HasInvariantApproximations
/--
info: 'TopComb.LeraySchauder.HasInvariantApproximations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.HasInvariantApproximations

#check @TopComb.LeraySchauder.hasInvariantApproximations_of_finite_rank
/--
info: 'TopComb.LeraySchauder.hasInvariantApproximations_of_finite_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.hasInvariantApproximations_of_finite_rank

#check @TopComb.LeraySchauder.hasInvariantApproximations_of_isCyclic
/--
info: 'TopComb.LeraySchauder.hasInvariantApproximations_of_isCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.hasInvariantApproximations_of_isCyclic

#check @TopComb.LeraySchauder.card_dvd_windingNumber_sub_of_approx
/--
info: 'TopComb.LeraySchauder.card_dvd_windingNumber_sub_of_approx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_windingNumber_sub_of_approx

#check @TopComb.LeraySchauder.card_dvd_windingNumber_sub_one
/--
info: 'TopComb.LeraySchauder.card_dvd_windingNumber_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.card_dvd_windingNumber_sub_one
