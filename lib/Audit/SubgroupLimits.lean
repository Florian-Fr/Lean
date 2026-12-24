module

import TopComb.LieGroups.SubgroupLimits.Approximation
import TopComb.LieGroups.SubgroupLimits.Characters
import TopComb.LieGroups.SubgroupLimits.NormalizerComponents
import TopComb.LieGroups.SubgroupLimits.ProperSubgroups
import TopComb.LieGroups.SubgroupLimits.Semisimple
import TopComb.LieGroups.SubgroupLimits.SemisimpleSubgroups
import TopComb.LieGroups.SubgroupLimits.UniformWeylBound

/-!
# Axiom audit: approximation of compact Lie groups by proper subgroups

Run with `lake env lean Audit/SubgroupLimits.lean`.
-/

/-! ### `TopComb.LieGroups.SubgroupLimits.Approximation` -/

#check TopComb.eventually_forall_inter_nonempty_of_mul_eq_univ
/-- info: 'TopComb.eventually_forall_inter_nonempty_of_mul_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_inter_nonempty_of_mul_eq_univ

#check TopComb.eventually_forall_mem_of_forall_mem_of_mul_eq_univ
/-- info: 'TopComb.eventually_forall_mem_of_forall_mem_of_mul_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_mem_of_forall_mem_of_mul_eq_univ

#check TopComb.eventually_forall_conj_mem
/-- info: 'TopComb.eventually_forall_conj_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_conj_mem

#check TopComb.eventually_forall_map_conj_mul_ne_univ
/-- info: 'TopComb.eventually_forall_map_conj_mul_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_map_conj_mul_ne_univ

#check TopComb.eventually_forall_eq_top_of_finite_orbitType
/-- info: 'TopComb.eventually_forall_eq_top_of_finite_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_eq_top_of_finite_orbitType

#check TopComb.eq_top_of_mul_eq_univ_of_subset
/-- info: 'TopComb.eq_top_of_mul_eq_univ_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_top_of_mul_eq_univ_of_subset

#check TopComb.mul_comap_eq_univ
/-- info: 'TopComb.mul_comap_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mul_comap_eq_univ

#check TopComb.exists_proper_isClosed_mul_eq_univ_of_quotient
/-- info: 'TopComb.exists_proper_isClosed_mul_eq_univ_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_proper_isClosed_mul_eq_univ_of_quotient

/-! ### `TopComb.LieGroups.SubgroupLimits.Characters` -/

#check TopComb.pow_factorial_eq_one_of_mem_spectrum
/-- info: 'TopComb.pow_factorial_eq_one_of_mem_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pow_factorial_eq_one_of_mem_spectrum

#check TopComb.map_pow_factorial_eq_one_of_mem_center
/-- info: 'TopComb.map_pow_factorial_eq_one_of_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.map_pow_factorial_eq_one_of_mem_center

/-! ### `TopComb.LieGroups.SubgroupLimits.Semisimple` -/

#check TopComb.IsSemisimpleLieGroup
/-- info: 'TopComb.IsSemisimpleLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsSemisimpleLieGroup

#check TopComb.topologicalClosure_commutator_eq_top_of_forall_eq_one
/--
info: 'TopComb.topologicalClosure_commutator_eq_top_of_forall_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.topologicalClosure_commutator_eq_top_of_forall_eq_one

#check TopComb.finite_center_of_forall_eq_one
/-- info: 'TopComb.finite_center_of_forall_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_center_of_forall_eq_one

#check TopComb.isSemisimpleLieGroup_iff_finite_center
/-- info: 'TopComb.isSemisimpleLieGroup_iff_finite_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSemisimpleLieGroup_iff_finite_center

#check TopComb.isSemisimple_leftInvariantDerivation_of_center_eq_bot
/--
info: 'TopComb.isSemisimple_leftInvariantDerivation_of_center_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.isSemisimple_leftInvariantDerivation_of_center_eq_bot

#check TopComb.finite_center_of_lieAlgebra_center_eq_bot
/-- info: 'TopComb.finite_center_of_lieAlgebra_center_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_center_of_lieAlgebra_center_eq_bot

#check TopComb.isSemisimpleLieGroup_tfae
/-- info: 'TopComb.isSemisimpleLieGroup_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSemisimpleLieGroup_tfae

#check TopComb.isSemisimpleLieGroup_iff_topologicalClosure_commutator
/--
info: 'TopComb.isSemisimpleLieGroup_iff_topologicalClosure_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.isSemisimpleLieGroup_iff_topologicalClosure_commutator

/-! ### `TopComb.LieGroups.SubgroupLimits.ProperSubgroups` -/

#check TopComb.connectedComponentOfOne_le_centralizer_sup
/-- info: 'TopComb.connectedComponentOfOne_le_centralizer_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.connectedComponentOfOne_le_centralizer_sup

#check TopComb.finite_setOf_normal_isConnected
/-- info: 'TopComb.finite_setOf_normal_isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_setOf_normal_isConnected

#check TopComb.exists_pow_eq_of_mem_connectedComponentOfOne
/-- info: 'TopComb.exists_pow_eq_of_mem_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pow_eq_of_mem_connectedComponentOfOne

#check TopComb.eventually_forall_commutator_le_of_mul_eq_univ
/-- info: 'TopComb.eventually_forall_commutator_le_of_mul_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_commutator_le_of_mul_eq_univ

#check TopComb.connectedComponentOfOne_le_of_commutator_le
/-- info: 'TopComb.connectedComponentOfOne_le_of_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.connectedComponentOfOne_le_of_commutator_le

#check TopComb.eventually_forall_eq_top_of_mul_eq_univ
/-- info: 'TopComb.eventually_forall_eq_top_of_mul_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_eq_top_of_mul_eq_univ

#check TopComb.exists_mem_nhds_forall_eq_top_of_mul_eq_univ
/-- info: 'TopComb.exists_mem_nhds_forall_eq_top_of_mul_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_nhds_forall_eq_top_of_mul_eq_univ

#check TopComb.exists_normal_isTorus_quotient_of_not_isSemisimple
/-- info: 'TopComb.exists_normal_isTorus_quotient_of_not_isSemisimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_normal_isTorus_quotient_of_not_isSemisimple

/-! ### `TopComb.LieGroups.SubgroupLimits.SemisimpleSubgroups` -/

#check TopComb.isConnected_subgroupOf
/-- info: 'TopComb.isConnected_subgroupOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnected_subgroupOf

#check TopComb.isSemisimpleLieGroup_subgroup_iff
/-- info: 'TopComb.isSemisimpleLieGroup_subgroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSemisimpleLieGroup_subgroup_iff

#check TopComb.isSemisimpleLieGroup_connectedComponentOfOne_iff
/-- info: 'TopComb.isSemisimpleLieGroup_connectedComponentOfOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSemisimpleLieGroup_connectedComponentOfOne_iff

#check TopComb.finite_setOf_semisimple_normalizer_eq
/-- info: 'TopComb.finite_setOf_semisimple_normalizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_setOf_semisimple_normalizer_eq

#check TopComb.finite_orbitType_semisimple
/-- info: 'TopComb.finite_orbitType_semisimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_semisimple

/-! ### `TopComb.LieGroups.SubgroupLimits.NormalizerComponents` -/

#check TopComb.exists_forall_relIndex_component_le
/-- info: 'TopComb.exists_forall_relIndex_component_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_component_le

#check TopComb.exists_forall_relIndex_component_commutant_inf_le
/-- info: 'TopComb.exists_forall_relIndex_component_commutant_inf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_component_commutant_inf_le

#check TopComb.exists_forall_relIndex_component_commutant_le
/-- info: 'TopComb.exists_forall_relIndex_component_commutant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_component_commutant_le

#check TopComb.center_quotient_eq_map
/-- info: 'TopComb.center_quotient_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.center_quotient_eq_map

#check TopComb.relIndex_component_center_le
/-- info: 'TopComb.relIndex_component_center_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_component_center_le

#check TopComb.exists_adjoint_orthogonalHom
/-- info: 'TopComb.exists_adjoint_orthogonalHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_adjoint_orthogonalHom

/-! ### `TopComb.LieGroups.SubgroupLimits.UniformWeylBound` -/

#check TopComb.le_normalizer_of_isConnected_of_relIndex_ne_zero
/-- info: 'TopComb.le_normalizer_of_isConnected_of_relIndex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_normalizer_of_isConnected_of_relIndex_ne_zero

#check TopComb.finrank_lieSubalgebraOfSubgroup_le
/-- info: 'TopComb.finrank_lieSubalgebraOfSubgroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finrank_lieSubalgebraOfSubgroup_le

#check TopComb.closedDerivedSeries_map_connectedComponentOfOne
/-- info: 'TopComb.closedDerivedSeries_map_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_map_connectedComponentOfOne

#check TopComb.exists_forall_relIndex_component_normalizer_le
/-- info: 'TopComb.exists_forall_relIndex_component_normalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_component_normalizer_le

#check TopComb.exists_forall_relIndex_normalizer_le_modulo_normal_uniform
/--
info: 'TopComb.exists_forall_relIndex_normalizer_le_modulo_normal_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_normalizer_le_modulo_normal_uniform

#check TopComb.exists_forall_relIndex_normalizer_le_of_isClosed_uniform
/--
info: 'TopComb.exists_forall_relIndex_normalizer_le_of_isClosed_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_normalizer_le_of_isClosed_uniform
