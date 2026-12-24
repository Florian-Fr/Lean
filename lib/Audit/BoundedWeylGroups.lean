import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.BoundedWeylGroups.CentralElements
import TopComb.LieGroups.BoundedWeylGroups.InnerPowers
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupOrder
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents

/-!
# Axiom audit: the groups `N(H)/H` have boundedly many components

Run from `lib/` with `lake env lean Audit/BoundedWeylGroups.lean`.
-/

/-! ### `TopComb.LieGroups.BoundedWeylGroups.MaximalRank` -/

#check TopComb.le_of_isConnected_of_relIndex_ne_zero
/-- info: 'TopComb.le_of_isConnected_of_relIndex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_of_isConnected_of_relIndex_ne_zero

#check TopComb.eq_of_isConnected_of_relIndex_ne_zero
/-- info: 'TopComb.eq_of_isConnected_of_relIndex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_of_isConnected_of_relIndex_ne_zero

#check TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus
/-- info: 'TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus

#check TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus_le
/-- info: 'TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_normalizer_ne_zero_of_isMaximalTorus_le

#check TopComb.exists_isMaximalTorus_le_of_lieRank_eq
/-- info: 'TopComb.exists_isMaximalTorus_le_of_lieRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isMaximalTorus_le_of_lieRank_eq

#check TopComb.finite_orbitType_maximalRank
/-- info: 'TopComb.finite_orbitType_maximalRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_maximalRank

/-! ### `TopComb.LieGroups.BoundedWeylGroups.CentralElements` -/

#check TopComb.exists_isTorus_mem_mem_of_lie_eq_zero
/-- info: 'TopComb.exists_isTorus_mem_mem_of_lie_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isTorus_mem_mem_of_lie_eq_zero

#check TopComb.Ad_eq_self_of_forall_mem_normalizer
/-- info: 'TopComb.Ad_eq_self_of_forall_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Ad_eq_self_of_forall_mem_normalizer

#check TopComb.lieExp_smul_mem_center
/-- info: 'TopComb.lieExp_smul_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lieExp_smul_mem_center

#check TopComb.pow_relIndex_normalizer_eq_one
/-- info: 'TopComb.pow_relIndex_normalizer_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pow_relIndex_normalizer_eq_one

/-! ### `TopComb.LieGroups.BoundedWeylGroups.InnerPowers` -/

#check TopComb.pow_apply_eq_self_of_forall_mem
/-- info: 'TopComb.pow_apply_eq_self_of_forall_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pow_apply_eq_self_of_forall_mem

#check TopComb.inv_mul_pow_apply_mem
/-- info: 'TopComb.inv_mul_pow_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.inv_mul_pow_apply_mem

#check TopComb.exists_pow_eq_conj_of_inv_mul_mem
/-- info: 'TopComb.exists_pow_eq_conj_of_inv_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pow_eq_conj_of_inv_mul_mem

#check TopComb.exists_pow_eq_conj
/-- info: 'TopComb.exists_pow_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pow_eq_conj

#check TopComb.pow_mem_of_commute
/-- info: 'TopComb.pow_mem_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pow_mem_of_commute

/-! ### `TopComb.LieGroups.BoundedWeylGroups.WeylGroupOrder` -/

#check TopComb.exists_pos_forall_mul_norm_sq_le
/-- info: 'TopComb.exists_pos_forall_mul_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pos_forall_mul_norm_sq_le

#check TopComb.eq_self_of_third_mem
/-- info: 'TopComb.eq_self_of_third_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_self_of_third_mem

#check TopComb.card_circle_torsion_le
/-- info: 'TopComb.card_circle_torsion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_circle_torsion_le

#check TopComb.card_torsion_le
/-- info: 'TopComb.card_torsion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_torsion_le

#check TopComb.mem_centralizer_of_forall_pow_three
/-- info: 'TopComb.mem_centralizer_of_forall_pow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mem_centralizer_of_forall_pow_three

#check TopComb.relIndex_centralizer_normalizer_le
/-- info: 'TopComb.relIndex_centralizer_normalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_centralizer_normalizer_le

#check TopComb.mem_of_mem_centralizer_of_mem_connectedComponentOfOne
/--
info: 'TopComb.mem_of_mem_centralizer_of_mem_connectedComponentOfOne' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_mem_centralizer_of_mem_connectedComponentOfOne

#check TopComb.relIndex_centralizer_dvd
/-- info: 'TopComb.relIndex_centralizer_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_centralizer_dvd

#check TopComb.relIndex_normalizer_le
/-- info: 'TopComb.relIndex_normalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_normalizer_le

/-! ### `TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups` -/

#check TopComb.relIndex_le_card_torsion
/-- info: 'TopComb.relIndex_le_card_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_le_card_torsion

#check TopComb.isTorusOrCyclicFactor_of_isCyclic
/-- info: 'TopComb.isTorusOrCyclicFactor_of_isCyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isTorusOrCyclicFactor_of_isCyclic

#check TopComb.exists_chain_isTorusOrCyclicFactor
/-- info: 'TopComb.exists_chain_isTorusOrCyclicFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_chain_isTorusOrCyclicFactor

#check TopComb.index_connectedComponentOfOne_ne_zero
/-- info: 'TopComb.index_connectedComponentOfOne_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.index_connectedComponentOfOne_ne_zero

#check TopComb.relIndex_normalizer_ne_zero_and_le
/-- info: 'TopComb.relIndex_normalizer_ne_zero_and_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_normalizer_ne_zero_and_le

#check TopComb.card_center_le
/-- info: 'TopComb.card_center_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_center_le

#check TopComb.exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne
/--
info: 'TopComb.exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne

#check TopComb.pow_eq_one_of_mem_centralizer
/-- info: 'TopComb.pow_eq_one_of_mem_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pow_eq_one_of_mem_centralizer

#check TopComb.card_le_of_forall_pow_eq_one
/-- info: 'TopComb.card_le_of_forall_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_le_of_forall_pow_eq_one

#check TopComb.exists_forall_relIndex_normalizer_le
/-- info: 'TopComb.exists_forall_relIndex_normalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_normalizer_le

/-! ### `TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents` -/

#check TopComb.exists_forall_of_finite_orbitType
/-- info: 'TopComb.exists_forall_of_finite_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_of_finite_orbitType

#check TopComb.normalizer_le_normalizer_centralizer
/-- info: 'TopComb.normalizer_le_normalizer_centralizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.normalizer_le_normalizer_centralizer

#check TopComb.normalizer_le_normalizer_centralizer_sup
/-- info: 'TopComb.normalizer_le_normalizer_centralizer_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.normalizer_le_normalizer_centralizer_sup

#check TopComb.exists_forall_relIndex_normalizer_le_modulo_normal
/-- info: 'TopComb.exists_forall_relIndex_normalizer_le_modulo_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_normalizer_le_modulo_normal

#check TopComb.exists_forall_relIndex_normalizer_le_of_isClosed
/-- info: 'TopComb.exists_forall_relIndex_normalizer_le_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_normalizer_le_of_isClosed

#check TopComb.exists_forall_relIndex_centralizer_sup_le
/-- info: 'TopComb.exists_forall_relIndex_centralizer_sup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_centralizer_sup_le

#check TopComb.exists_forall_relIndex_component_centralizer_le
/-- info: 'TopComb.exists_forall_relIndex_component_centralizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_relIndex_component_centralizer_le

#check TopComb.exists_forall_index_weylGroup_le
/-- info: 'TopComb.exists_forall_index_weylGroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_index_weylGroup_le
