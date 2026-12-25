module

import TopComb.GroupTheory.InducedPrimeSemidirect
import TopComb.GroupTheory.SelfNormalizingPrime
import TopComb.Index.DegreeFactorization
import TopComb.Index.EquivHopf.FixedSphereDegree
import TopComb.Index.EquivHopf.OrbitTypeComparison
import TopComb.TransformationGroups.JoinSphereAction
import TopComb.TransformationGroups.SelfNormalizingExtension
import TopComb.TransformationGroups.StratumCover
import TopComb.TransformationGroups.StratumExtension

/-! Comparison of the degrees of equivariant maps with a dimension bound for each orbit type, and
actions of semidirect products of groups of prime order: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check @TopComb.IsENR.extendsOnSections_univ
/--
info: 'TopComb.IsENR.extendsOnSections_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.extendsOnSections_univ

#check @TopComb.hasCoveringDimLE_orbit_image
/--
info: 'TopComb.hasCoveringDimLE_orbit_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbit_image

#check @TopComb.exists_equivariant_extension_of_orbitTypes
/--
info: 'TopComb.exists_equivariant_extension_of_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_orbitTypes

#check @TopComb.exists_equivariant_extension_near_of_orbitTypes
/--
info: 'TopComb.exists_equivariant_extension_near_of_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_near_of_orbitTypes

#check @TopComb.exists_equivariant_extension_union_of_orbitTypes
/--
info: 'TopComb.exists_equivariant_extension_union_of_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_union_of_orbitTypes

#check @TopComb.exists_equivariant_map_of_orbitTypes
/--
info: 'TopComb.exists_equivariant_map_of_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_map_of_orbitTypes

#check @TopComb.isLocallyClosed_pointsOfType_of_finite
/--
info: 'TopComb.isLocallyClosed_pointsOfType_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyClosed_pointsOfType_of_finite

#check @TopComb.exists_cover_small_frontier_orbitTypes
/--
info: 'TopComb.exists_cover_small_frontier_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cover_small_frontier_orbitTypes

#check @TopComb.stabilizer_smul_eq_map_conj
/--
info: 'TopComb.stabilizer_smul_eq_map_conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_eq_map_conj

#check @TopComb.stabilizer_eq_of_fixed
/--
info: 'TopComb.stabilizer_eq_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_fixed

#check @TopComb.mem_of_smul_fixed
/--
info: 'TopComb.mem_of_smul_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_smul_fixed

#check @TopComb.exists_equivariant_extension_saturation
/--
info: 'TopComb.exists_equivariant_extension_saturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_saturation

#check @TopComb.exists_equivariant_extension_of_selfNormalizing
/--
info: 'TopComb.exists_equivariant_extension_of_selfNormalizing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_selfNormalizing

#check @TopComb.radialSMul
/--
info: 'TopComb.radialSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialSMul

#check @TopComb.radialSMul_zero
/--
info: 'TopComb.radialSMul_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialSMul_zero

#check @TopComb.radialSMul_smul
/--
info: 'TopComb.radialSMul_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialSMul_smul

#check @TopComb.eq_zero_or_exists_smul_sphere
/--
info: 'TopComb.eq_zero_or_exists_smul_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_or_exists_smul_sphere

#check @TopComb.norm_radialSMul
/--
info: 'TopComb.norm_radialSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialSMul

#check @TopComb.radialSMul_one
/--
info: 'TopComb.radialSMul_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialSMul_one

#check @TopComb.radialSMul_mul
/--
info: 'TopComb.radialSMul_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialSMul_mul

#check @TopComb.eq_one_or_eq_zero_of_radialSMul_eq
/--
info: 'TopComb.eq_one_or_eq_zero_of_radialSMul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_or_eq_zero_of_radialSMul_eq

#check @TopComb.joinSphereAction
/--
info: 'TopComb.joinSphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinSphereAction

#check @TopComb.joinSphereAction_fst
/--
info: 'TopComb.joinSphereAction_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinSphereAction_fst

#check @TopComb.joinSphereAction_snd
/--
info: 'TopComb.joinSphereAction_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinSphereAction_snd

#check @TopComb.joinSphereAction_smul
/--
info: 'TopComb.joinSphereAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinSphereAction_smul

#check @TopComb.continuousConstSMul_joinSphereAction
/--
info: 'TopComb.continuousConstSMul_joinSphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_joinSphereAction

#check @TopComb.eq_one_or_snd_eq_zero
/--
info: 'TopComb.eq_one_or_snd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_or_snd_eq_zero

#check @TopComb.homotopic_of_hasCoveringDimLE
/--
info: 'TopComb.homotopic_of_hasCoveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_hasCoveringDimLE

#check @TopComb.degree_comp_eq_zero_of_subsingleton_homology
/--
info: 'TopComb.degree_comp_eq_zero_of_subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_comp_eq_zero_of_subsingleton_homology

#check @TopComb.degree_comp_eq_zero_of_hasCoveringDimLE
/--
info: 'TopComb.degree_comp_eq_zero_of_hasCoveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_comp_eq_zero_of_hasCoveringDimLE

#check @TopComb.EquivHopf.exists_invariant_closed_nhds
/--
info: 'TopComb.EquivHopf.exists_invariant_closed_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_invariant_closed_nhds

#check @TopComb.EquivHopf.exists_ball_map_orbitType_partition
/--
info: 'TopComb.EquivHopf.exists_ball_map_orbitType_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_ball_map_orbitType_partition

#check @TopComb.EquivHopf.exists_degree_sub_eq_sum_index_of_partition
/--
info: 'TopComb.EquivHopf.exists_degree_sub_eq_sum_index_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_degree_sub_eq_sum_index_of_partition

#check @TopComb.EquivHopf.exists_degree_sub_eq_sum_index
/--
info: 'TopComb.EquivHopf.exists_degree_sub_eq_sum_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_degree_sub_eq_sum_index

#check @TopComb.EquivHopf.degree_modEq_of_dvd_index
/--
info: 'TopComb.EquivHopf.degree_modEq_of_dvd_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_modEq_of_dvd_index

#check @TopComb.EquivHopf.degree_modEq_card
/--
info: 'TopComb.EquivHopf.degree_modEq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_modEq_card

#check @TopComb.EquivHopf.exists_equivariant_extension_of_free
/--
info: 'TopComb.EquivHopf.exists_equivariant_extension_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_extension_of_free

#check @TopComb.EquivHopf.hasCoveringDimLE_sphere
/--
info: 'TopComb.EquivHopf.hasCoveringDimLE_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.hasCoveringDimLE_sphere

#check @TopComb.EquivHopf.isCoprime_degree_of_free
/--
info: 'TopComb.EquivHopf.isCoprime_degree_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isCoprime_degree_of_free

#check @TopComb.EquivHopf.degree_modEq_card_of_eq_on_fixedPoints
/--
info: 'TopComb.EquivHopf.degree_modEq_card_of_eq_on_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_modEq_card_of_eq_on_fixedPoints

#check @TopComb.EquivHopf.card_dvd_degree_of_eq_on_fixedPoints
/--
info: 'TopComb.EquivHopf.card_dvd_degree_of_eq_on_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_of_eq_on_fixedPoints

#check @TopComb.EquivHopf.card_dvd_degree_of_finrank_lt
/--
info: 'TopComb.EquivHopf.card_dvd_degree_of_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_of_finrank_lt

#check @TopComb.IsPrimeSemidirect
/--
info: 'TopComb.IsPrimeSemidirect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect

#check @TopComb.IsPrimeSemidirect.card_group
/--
info: 'TopComb.IsPrimeSemidirect.card_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.card_group

#check @TopComb.IsPrimeSemidirect.index_left
/--
info: 'TopComb.IsPrimeSemidirect.index_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.index_left

#check @TopComb.IsPrimeSemidirect.index_right
/--
info: 'TopComb.IsPrimeSemidirect.index_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.index_right

#check @TopComb.IsPrimeSemidirect.finite
/--
info: 'TopComb.IsPrimeSemidirect.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.finite

#check @TopComb.IsPrimeSemidirect.right_ne_bot
/--
info: 'TopComb.IsPrimeSemidirect.right_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.right_ne_bot

#check @TopComb.IsPrimeSemidirect.eq_bot_or_exists_conj
/--
info: 'TopComb.IsPrimeSemidirect.eq_bot_or_exists_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.eq_bot_or_exists_conj

#check @TopComb.IsPrimeSemidirect.eq_one_of_conj_mem
/--
info: 'TopComb.IsPrimeSemidirect.eq_one_of_conj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.eq_one_of_conj_mem

#check @TopComb.IsPrimeSemidirect.bijective_conj
/--
info: 'TopComb.IsPrimeSemidirect.bijective_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.bijective_conj

#check @TopComb.IsPrimeSemidirect.invariants_comp_subtype_eq_bot
/--
info: 'TopComb.IsPrimeSemidirect.invariants_comp_subtype_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.invariants_comp_subtype_eq_bot

#check @TopComb.IsPrimeSemidirect.finrank_eq_mul_finrank_invariants
/--
info: 'TopComb.IsPrimeSemidirect.finrank_eq_mul_finrank_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.finrank_eq_mul_finrank_invariants

#check @TopComb.IsPrimeSemidirect.isIrreducible_of_finrank_eq
/--
info: 'TopComb.IsPrimeSemidirect.isIrreducible_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.isIrreducible_of_finrank_eq

#check @TopComb.IsPrimeSemidirect.eq_zero_of_coind_eq
/--
info: 'TopComb.IsPrimeSemidirect.eq_zero_of_coind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.eq_zero_of_coind_eq

#check @TopComb.IsPrimeSemidirect.finrank_invariants_coind
/--
info: 'TopComb.IsPrimeSemidirect.finrank_invariants_coind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.finrank_invariants_coind

#check @TopComb.IsPrimeSemidirect.eq_zero_of_isIrreducible
/--
info: 'TopComb.IsPrimeSemidirect.eq_zero_of_isIrreducible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.eq_zero_of_isIrreducible

#check @TopComb.IsPrimeSemidirect.induced_properties
/--
info: 'TopComb.IsPrimeSemidirect.induced_properties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeSemidirect.induced_properties

#check @TopComb.exists_unitary_model_of_finite
/--
info: 'TopComb.exists_unitary_model_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_model_of_finite
