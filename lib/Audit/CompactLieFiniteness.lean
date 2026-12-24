import TopComb.LieGroups.Finiteness.SmallLogarithm
import TopComb.LieGroups.Finiteness.JordanCore
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength

/-!
# Axiom audit: finiteness theorems for compact Lie groups

Run from `lib/` with `lake env lean Audit/CompactLieFiniteness.lean`.
-/

/-! ### `TopComb.LieGroups.Finiteness.SmallLogarithm` -/

#check TopComb.hasDerivAt_eq_zero_of_halving
/-- info: 'TopComb.hasDerivAt_eq_zero_of_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasDerivAt_eq_zero_of_halving

#check TopComb.exp_halving_mul_self
/-- info: 'TopComb.exp_halving_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exp_halving_mul_self

#check TopComb.exists_forall_norm_exp_halving_sub_one_lt
/-- info: 'TopComb.exists_forall_norm_exp_halving_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_norm_exp_halving_sub_one_lt

#check TopComb.exists_forall_apply_eq_zero_of_exp_apply_eq
/-- info: 'TopComb.exists_forall_apply_eq_zero_of_exp_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_apply_eq_zero_of_exp_apply_eq

#check TopComb.exists_small_log
/-- info: 'TopComb.exists_small_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_small_log

#check TopComb.exists_forall_commute_of_commute_exp
/-- info: 'TopComb.exists_forall_commute_of_commute_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_commute_of_commute_exp

#check TopComb.exists_forall_derivation_of_exp
/-- info: 'TopComb.exists_forall_derivation_of_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_derivation_of_exp

#check TopComb.eq_zero_of_skew_of_trace_sq
/-- info: 'TopComb.eq_zero_of_skew_of_trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_zero_of_skew_of_trace_sq

#check TopComb.exists_eq_of_skew_derivation
/-- info: 'TopComb.exists_eq_of_skew_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_of_skew_derivation

#check TopComb.exists_forall_commuting_generators
/-- info: 'TopComb.exists_forall_commuting_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_commuting_generators

/-! ### `TopComb.LieGroups.Finiteness.JordanCore` -/

#check TopComb.IsJordanFamily
/-- info: 'TopComb.IsJordanFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsJordanFamily

#check TopComb.IsJordanFamily.mono_bound
/-- info: 'TopComb.IsJordanFamily.mono_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsJordanFamily.mono_bound

#check TopComb.eq_one_of_forall_norm_pow_sub_one_le
/-- info: 'TopComb.eq_one_of_forall_norm_pow_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_one_of_forall_norm_pow_sub_one_le

#check TopComb.norm_map_commutator_sub_one_le
/-- info: 'TopComb.norm_map_commutator_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.norm_map_commutator_sub_one_le

#check TopComb.norm_map_conj_sub_one
/-- info: 'TopComb.norm_map_conj_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.norm_map_conj_sub_one

#check TopComb.map_commutator_eq_one_of_commute
/-- info: 'TopComb.map_commutator_eq_one_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.map_commutator_eq_one_of_commute

#check TopComb.commute_of_mem_finite_of_near_one
/-- info: 'TopComb.commute_of_mem_finite_of_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commute_of_mem_finite_of_near_one

#check TopComb.nearIdentitySubgroup
/-- info: 'TopComb.nearIdentitySubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nearIdentitySubgroup

#check TopComb.nearIdentitySubgroup_mono
/-- info: 'TopComb.nearIdentitySubgroup_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nearIdentitySubgroup_mono

#check TopComb.nearIdentitySubgroup_le
/-- info: 'TopComb.nearIdentitySubgroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nearIdentitySubgroup_le

#check TopComb.nearIdentitySubgroup_map_conj
/-- info: 'TopComb.nearIdentitySubgroup_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nearIdentitySubgroup_map_conj

#check TopComb.exists_classes_of_unit_ball
/-- info: 'TopComb.exists_classes_of_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_classes_of_unit_ball

#check TopComb.exists_forall_isJordanFamily
/-- info: 'TopComb.exists_forall_isJordanFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_isJordanFamily

#check TopComb.norm_le_one_of_mem_unitary
/-- info: 'TopComb.norm_le_one_of_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.norm_le_one_of_mem_unitary

#check TopComb.exists_forall_isJordanFamily_of_injective
/-- info: 'TopComb.exists_forall_isJordanFamily_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_isJordanFamily_of_injective

#check TopComb.exists_isJordanFamily_unitary
/-- info: 'TopComb.exists_isJordanFamily_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isJordanFamily_unitary

/-! ### `TopComb.LieGroups.Finiteness.Jordan` -/

#check TopComb.connectedComponentsEquivQuotient
/-- info: 'TopComb.connectedComponentsEquivQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.connectedComponentsEquivQuotient

#check TopComb.index_connectedComponentOfOne
/-- info: 'TopComb.index_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.index_connectedComponentOfOne

#check TopComb.exists_orthogonal_adjoint_coordinates
/-- info: 'TopComb.exists_orthogonal_adjoint_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_orthogonal_adjoint_coordinates

#check TopComb.Ad_apply_eq_self_of_mem_connectedComponentOfOne
/-- info: 'TopComb.Ad_apply_eq_self_of_mem_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Ad_apply_eq_self_of_mem_connectedComponentOfOne

#check TopComb.exists_forall_commute_of_commute_Ad
/-- info: 'TopComb.exists_forall_commute_of_commute_Ad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_commute_of_commute_Ad

#check TopComb.exists_forall_isJordanFamily_lieGroup
/-- info: 'TopComb.exists_forall_isJordanFamily_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_isJordanFamily_lieGroup

/-! ### `TopComb.LieGroups.Finiteness.WeylCentralizer` -/

#check TopComb.eventually_forall_commutator_mem
/-- info: 'TopComb.eventually_forall_commutator_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_forall_commutator_mem

#check TopComb.eventually_mem_centralizer_sup
/-- info: 'TopComb.eventually_mem_centralizer_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_mem_centralizer_sup

#check TopComb.centralizer_sup_relIndex_normalizer_ne_zero
/-- info: 'TopComb.centralizer_sup_relIndex_normalizer_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.centralizer_sup_relIndex_normalizer_ne_zero

#check TopComb.finite_normalizer_quotient
/-- info: 'TopComb.finite_normalizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_normalizer_quotient

#check TopComb.relIndex_normalizer_eq
/-- info: 'TopComb.relIndex_normalizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_normalizer_eq

#check TopComb.finite_weyl_iff_finite_centralizer_quotient
/-- info: 'TopComb.finite_weyl_iff_finite_centralizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_weyl_iff_finite_centralizer_quotient

#check TopComb.isClosed_centralizer_sup
/-- info: 'TopComb.isClosed_centralizer_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_centralizer_sup

#check TopComb.finite_normalizer_quotient_centralizer_sup
/-- info: 'TopComb.finite_normalizer_quotient_centralizer_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_normalizer_quotient_centralizer_sup

/-! ### `TopComb.LieGroups.Finiteness.ConjugacyClasses` -/

#check TopComb.finite_orbitType_stabilizers
/-- info: 'TopComb.finite_orbitType_stabilizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_stabilizers

#check TopComb.finite_orbitType_commutants
/-- info: 'TopComb.finite_orbitType_commutants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_commutants

#check TopComb.finite_orbitType_centralizers
/-- info: 'TopComb.finite_orbitType_centralizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_centralizers

#check TopComb.le_of_lieSubalgebraOfSubgroup_le
/-- info: 'TopComb.le_of_lieSubalgebraOfSubgroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_of_lieSubalgebraOfSubgroup_le

#check TopComb.mem_normalizer_iff_map_Ad
/-- info: 'TopComb.mem_normalizer_iff_map_Ad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mem_normalizer_iff_map_Ad

#check TopComb.finite_orbitType_normalizers
/-- info: 'TopComb.finite_orbitType_normalizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_orbitType_normalizers

/-! ### `TopComb.LieGroups.Finiteness.ClosedDerivedSeries` -/

#check TopComb.map_subtype_derivedSeries
/-- info: 'TopComb.map_subtype_derivedSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.map_subtype_derivedSeries

#check TopComb.derivedSeries_quotient_eq_bot_iff
/-- info: 'TopComb.derivedSeries_quotient_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.derivedSeries_quotient_eq_bot_iff

#check TopComb.isSolvable_quotient_iff_exists_derivedIter_le
/-- info: 'TopComb.isSolvable_quotient_iff_exists_derivedIter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSolvable_quotient_iff_exists_derivedIter_le

#check TopComb.closedDerivedSeries
/-- info: 'TopComb.closedDerivedSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries

#check TopComb.closedDerivedSeries_zero
/-- info: 'TopComb.closedDerivedSeries_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_zero

#check TopComb.closedDerivedSeries_succ
/-- info: 'TopComb.closedDerivedSeries_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_succ

#check TopComb.closedSolvableResidual
/-- info: 'TopComb.closedSolvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual

#check TopComb.commutator_topologicalClosure_le
/-- info: 'TopComb.commutator_topologicalClosure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutator_topologicalClosure_le

#check TopComb.isClosed_closedDerivedSeries
/-- info: 'TopComb.isClosed_closedDerivedSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_closedDerivedSeries

#check TopComb.closedDerivedSeries_eq_topologicalClosure
/-- info: 'TopComb.closedDerivedSeries_eq_topologicalClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_eq_topologicalClosure

#check TopComb.closedDerivedSeries_mono
/-- info: 'TopComb.closedDerivedSeries_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_mono

#check TopComb.closedDerivedSeries_add
/-- info: 'TopComb.closedDerivedSeries_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_add

#check TopComb.closedDerivedSeries_antitone
/-- info: 'TopComb.closedDerivedSeries_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_antitone

#check TopComb.closedDerivedSeries_le_iff
/-- info: 'TopComb.closedDerivedSeries_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_le_iff

#check TopComb.isSolvable_quotient_iff_exists_closedDerivedSeries_le
/-- info: 'TopComb.isSolvable_quotient_iff_exists_closedDerivedSeries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSolvable_quotient_iff_exists_closedDerivedSeries_le

#check TopComb.isSolvable_iff_exists_closedDerivedSeries_eq_bot
/-- info: 'TopComb.isSolvable_iff_exists_closedDerivedSeries_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSolvable_iff_exists_closedDerivedSeries_eq_bot

#check TopComb.closedDerivedSeries_map
/-- info: 'TopComb.closedDerivedSeries_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_map

#check TopComb.closedSolvableResidual_map
/-- info: 'TopComb.closedSolvableResidual_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_map

#check TopComb.closedSolvableResidual_le_closedDerivedSeries
/-- info: 'TopComb.closedSolvableResidual_le_closedDerivedSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_le_closedDerivedSeries

#check TopComb.closedSolvableResidual_le
/-- info: 'TopComb.closedSolvableResidual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_le

#check TopComb.isClosed_closedSolvableResidual
/-- info: 'TopComb.isClosed_closedSolvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_closedSolvableResidual

#check TopComb.isClosedEmbedding_conj
/-- info: 'TopComb.isClosedEmbedding_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosedEmbedding_conj

#check TopComb.closedSolvableResidual_map_conj
/-- info: 'TopComb.closedSolvableResidual_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_map_conj

#check TopComb.normal_subgroupOf_of_forall_map_conj
/-- info: 'TopComb.normal_subgroupOf_of_forall_map_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.normal_subgroupOf_of_forall_map_conj

#check TopComb.map_conj_eq_of_mem
/-- info: 'TopComb.map_conj_eq_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.map_conj_eq_of_mem

#check TopComb.closedSolvableResidual_subgroupOf_normal
/-- info: 'TopComb.closedSolvableResidual_subgroupOf_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_subgroupOf_normal

#check TopComb.closedSolvableResidual_map_automorphism
/-- info: 'TopComb.closedSolvableResidual_map_automorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_map_automorphism

#check TopComb.closedSolvableResidual_le_of_isSolvable_quotient
/-- info: 'TopComb.closedSolvableResidual_le_of_isSolvable_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_le_of_isSolvable_quotient

#check TopComb.closedSolvableResidual_eq_of_isSolvable_quotient
/-- info: 'TopComb.closedSolvableResidual_eq_of_isSolvable_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_eq_of_isSolvable_quotient

#check TopComb.closedDerivedSeries_eq_closedSolvableResidual
/-- info: 'TopComb.closedDerivedSeries_eq_closedSolvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_eq_closedSolvableResidual

#check TopComb.exists_closedDerivedSeries_eq
/-- info: 'TopComb.exists_closedDerivedSeries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_closedDerivedSeries_eq

#check TopComb.closedDerivedSeries_one_closedSolvableResidual
/-- info: 'TopComb.closedDerivedSeries_one_closedSolvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_one_closedSolvableResidual

#check TopComb.isSolvable_quotient_closedSolvableResidual
/-- info: 'TopComb.isSolvable_quotient_closedSolvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSolvable_quotient_closedSolvableResidual

#check TopComb.closedSolvableResidual_eq_self_iff
/-- info: 'TopComb.closedSolvableResidual_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_eq_self_iff

#check TopComb.closedSolvableResidual_eq_solvableResidual
/-- info: 'TopComb.closedSolvableResidual_eq_solvableResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedSolvableResidual_eq_solvableResidual

/-! ### `TopComb.LieGroups.Finiteness.QuotientLieGroup` -/

#check TopComb.lieGroup_quotientOfIsClosed
/-- info: 'TopComb.lieGroup_quotientOfIsClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lieGroup_quotientOfIsClosed

#check TopComb.finrank_quotientModelSpace_le
/-- info: 'TopComb.finrank_quotientModelSpace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finrank_quotientModelSpace_le

#check TopComb.isFiniteDimRealLieGroup_quotient
/-- info: 'TopComb.isFiniteDimRealLieGroup_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isFiniteDimRealLieGroup_quotient

/-! ### `TopComb.LieGroups.Finiteness.ConnectedSolvable` -/

#check TopComb.le_center_of_forall_commute_commutator
/-- info: 'TopComb.le_center_of_forall_commute_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_center_of_forall_commute_commutator

#check TopComb.isConnected_topologicalClosure_commutator
/-- info: 'TopComb.isConnected_topologicalClosure_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnected_topologicalClosure_commutator

#check TopComb.isConnected_closedDerivedSeries
/-- info: 'TopComb.isConnected_closedDerivedSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnected_closedDerivedSeries

#check TopComb.commutator_eq_bot_of_commutator_topologicalClosure_eq_bot
/-- info: 'TopComb.commutator_eq_bot_of_commutator_topologicalClosure_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commutator_eq_bot_of_commutator_topologicalClosure_eq_bot

#check TopComb.commutator_eq_bot_of_isConnected_of_isSolvable
/-- info: 'TopComb.commutator_eq_bot_of_isConnected_of_isSolvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutator_eq_bot_of_isConnected_of_isSolvable

/-! ### `TopComb.LieGroups.Finiteness.DerivedLength` -/

#check TopComb.derivedSeries_eq_bot_of_index
/-- info: 'TopComb.derivedSeries_eq_bot_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.derivedSeries_eq_bot_of_index

#check TopComb.closedDerivedSeries_eq_of_relIndex
/-- info: 'TopComb.closedDerivedSeries_eq_of_relIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.closedDerivedSeries_eq_of_relIndex

#check TopComb.exists_forall_abelian_modulo_normal
/-- info: 'TopComb.exists_forall_abelian_modulo_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_abelian_modulo_normal

#check TopComb.exists_identity_component
/-- info: 'TopComb.exists_identity_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_identity_component

#check TopComb.exists_forall_closedDerivedSeries_eq
/-- info: 'TopComb.exists_forall_closedDerivedSeries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_forall_closedDerivedSeries_eq
