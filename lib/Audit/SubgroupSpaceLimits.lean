module

import TopComb.TransformationGroups.SubgroupSpaceLimits.FiniteRetractions
import TopComb.TransformationGroups.SubgroupSpaceLimits.IdentityComponents
import TopComb.TransformationGroups.SubgroupSpaceLimits.LeastSubgroup
import TopComb.TransformationGroups.SubgroupSpaceLimits.ProperSubgroups
import TopComb.TransformationGroups.SubgroupSpaceLimits.Relations
import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylComponents
import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori

/-!
# Audit: limits in the space of closed subgroups

Run with `lake env lean Audit/SubgroupSpaceLimits.lean`.
-/

/-! ### Relations -/

#check TopComb.SubgroupSpace.instOrderClosedTopology
/-- info: 'TopComb.SubgroupSpace.instOrderClosedTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.instOrderClosedTopology

#check TopComb.SubgroupSpace.isClosed_setOf_mem
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_mem

#check TopComb.SubgroupSpace.isClosed_setOf_forall_mem
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_forall_mem

#check TopComb.SubgroupSpace.le_normalizer_iff
/-- info: 'TopComb.SubgroupSpace.le_normalizer_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.le_normalizer_iff

#check TopComb.SubgroupSpace.isClosed_setOf_le_normalizer
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_le_normalizer

#check TopComb.SubgroupSpace.isClosed_setOf_commutator_le
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_commutator_le

#check TopComb.SubgroupSpace.isClosed_setOf_subset_mul
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_subset_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_subset_mul

/-! ### ProperSubgroups -/

#check TopComb.SubgroupSpace.comap
/-- info: 'TopComb.SubgroupSpace.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.comap

#check TopComb.SubgroupSpace.mem_comap
/-- info: 'TopComb.SubgroupSpace.mem_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.mem_comap

#check TopComb.SubgroupSpace.comap_eq_top_iff
/-- info: 'TopComb.SubgroupSpace.comap_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.comap_eq_top_iff

#check TopComb.SubgroupSpace.tendsto_comap_top
/-- info: 'TopComb.SubgroupSpace.tendsto_comap_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.tendsto_comap_top

#check TopComb.eventually_nhds_top_eq_top
/-- info: 'TopComb.eventually_nhds_top_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_nhds_top_eq_top

#check TopComb.exists_ne_top_tendsto_top
/-- info: 'TopComb.exists_ne_top_tendsto_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_ne_top_tendsto_top

#check TopComb.exists_tendsto_top_iff_not_isSemisimpleLieGroup
/-- info: 'TopComb.exists_tendsto_top_iff_not_isSemisimpleLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tendsto_top_iff_not_isSemisimpleLieGroup

#check TopComb.isOpen_singleton_top_iff_isSemisimpleLieGroup
/-- info: 'TopComb.isOpen_singleton_top_iff_isSemisimpleLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isOpen_singleton_top_iff_isSemisimpleLieGroup

#check TopComb.exists_isPGroup_tendsto_top
/-- info: 'TopComb.exists_isPGroup_tendsto_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isPGroup_tendsto_top

/-! ### LeastSubgroup -/

#check TopComb.SubgroupSpace.leastAbove
/-- info: 'TopComb.SubgroupSpace.leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove

#check TopComb.SubgroupSpace.mem_leastAbove
/-- info: 'TopComb.SubgroupSpace.mem_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.mem_leastAbove

#check TopComb.SubgroupSpace.le_leastAbove
/-- info: 'TopComb.SubgroupSpace.le_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.le_leastAbove

#check TopComb.SubgroupSpace.leastAbove_le
/-- info: 'TopComb.SubgroupSpace.leastAbove_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_le

#check TopComb.SubgroupSpace.leastAbove_le_iff
/-- info: 'TopComb.SubgroupSpace.leastAbove_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_le_iff

#check TopComb.SubgroupSpace.leastAbove_eq_self
/-- info: 'TopComb.SubgroupSpace.leastAbove_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_eq_self

#check TopComb.SubgroupSpace.leastAbove_mono
/-- info: 'TopComb.SubgroupSpace.leastAbove_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_mono

#check TopComb.SubgroupSpace.leastAbove_leastAbove
/-- info: 'TopComb.SubgroupSpace.leastAbove_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_leastAbove

#check TopComb.SubgroupSpace.leastAbove_smul
/-- info: 'TopComb.SubgroupSpace.leastAbove_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.leastAbove_smul

#check TopComb.SubgroupSpace.isLeast_leastAbove
/-- info: 'TopComb.SubgroupSpace.isLeast_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isLeast_leastAbove

#check TopComb.SubgroupSpace.continuous_leastAbove
/-- info: 'TopComb.SubgroupSpace.continuous_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.continuous_leastAbove

#check TopComb.SubgroupSpace.smul_mem_of_continuous_leastAbove
/-- info: 'TopComb.SubgroupSpace.smul_mem_of_continuous_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.smul_mem_of_continuous_leastAbove

#check TopComb.SubgroupSpace.continuous_leastAbove_iff
/-- info: 'TopComb.SubgroupSpace.continuous_leastAbove_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.continuous_leastAbove_iff

#check TopComb.SubgroupSpace.not_continuous_leastAbove_pair
/-- info: 'TopComb.SubgroupSpace.not_continuous_leastAbove_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.not_continuous_leastAbove_pair

#check TopComb.SubgroupClassSpace.leastAbove
/-- info: 'TopComb.SubgroupClassSpace.leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.leastAbove

#check TopComb.SubgroupClassSpace.leastAbove_mk
/-- info: 'TopComb.SubgroupClassSpace.leastAbove_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.leastAbove_mk

#check TopComb.SubgroupClassSpace.continuous_leastAbove
/-- info: 'TopComb.SubgroupClassSpace.continuous_leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.continuous_leastAbove

/-! ### IdentityComponents -/

#check TopComb.identityComponentOf
/-- info: 'TopComb.identityComponentOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.identityComponentOf

#check TopComb.identityComponentOf_le
/-- info: 'TopComb.identityComponentOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.identityComponentOf_le

#check TopComb.isConnected_identityComponentOf
/-- info: 'TopComb.isConnected_identityComponentOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnected_identityComponentOf

#check TopComb.le_identityComponentOf
/-- info: 'TopComb.le_identityComponentOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_identityComponentOf

#check TopComb.identityComponentOf_mono
/-- info: 'TopComb.identityComponentOf_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.identityComponentOf_mono

#check TopComb.isClosed_identityComponentOf
/-- info: 'TopComb.isClosed_identityComponentOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_identityComponentOf

#check TopComb.relIndex_identityComponentOf_ne_zero
/-- info: 'TopComb.relIndex_identityComponentOf_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_identityComponentOf_ne_zero

#check TopComb.identityComponentOf_le_of_relIndex_ne_zero
/-- info: 'TopComb.identityComponentOf_le_of_relIndex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.identityComponentOf_le_of_relIndex_ne_zero

#check TopComb.relIndex_sup_ne_zero_of_le_normalizer
/-- info: 'TopComb.relIndex_sup_ne_zero_of_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.relIndex_sup_ne_zero_of_le_normalizer

#check TopComb.identityComponentOf_normalizer_le
/-- info: 'TopComb.identityComponentOf_normalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.identityComponentOf_normalizer_le

#check TopComb.finite_normalizerQuotient_iff
/-- info: 'TopComb.finite_normalizerQuotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_normalizerQuotient_iff

#check TopComb.SubgroupSpace.IsConnectedExtension
/-- info: 'TopComb.SubgroupSpace.IsConnectedExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsConnectedExtension

#check TopComb.SubgroupSpace.IsConnectedExtension.isConnected_map
/-- info: 'TopComb.SubgroupSpace.IsConnectedExtension.isConnected_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsConnectedExtension.isConnected_map

#check TopComb.SubgroupSpace.IsConnectedExtension.smul
/-- info: 'TopComb.SubgroupSpace.IsConnectedExtension.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsConnectedExtension.smul

#check TopComb.SubgroupSpace.IsConnectedExtension.of_tendsto
/-- info: 'TopComb.SubgroupSpace.IsConnectedExtension.of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsConnectedExtension.of_tendsto

/-! ### WeylComponents -/

#check TopComb.SubgroupSpace.mem_weylPreimage_iff
/-- info: 'TopComb.SubgroupSpace.mem_weylPreimage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.mem_weylPreimage_iff

#check TopComb.SubgroupSpace.isClosed_weylPreimage_of_isClosed
/-- info: 'TopComb.SubgroupSpace.isClosed_weylPreimage_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_weylPreimage_of_isClosed

#check TopComb.SubgroupSpace.isConnectedExtension_of_weylPreimage
/-- info: 'TopComb.SubgroupSpace.isConnectedExtension_of_weylPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isConnectedExtension_of_weylPreimage

#check TopComb.SubgroupSpace.weylComponent
/-- info: 'TopComb.SubgroupSpace.weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.weylComponent

#check TopComb.SubgroupSpace.mem_weylComponent_iff
/-- info: 'TopComb.SubgroupSpace.mem_weylComponent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.mem_weylComponent_iff

#check TopComb.SubgroupSpace.le_weylComponent
/-- info: 'TopComb.SubgroupSpace.le_weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.le_weylComponent

#check TopComb.SubgroupSpace.IsConnectedExtension.le_weylComponent
/-- info: 'TopComb.SubgroupSpace.IsConnectedExtension.le_weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsConnectedExtension.le_weylComponent

#check TopComb.SubgroupSpace.identityComponentOf_normalizer_le_weylComponent
/-- info: 'TopComb.SubgroupSpace.identityComponentOf_normalizer_le_weylComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.identityComponentOf_normalizer_le_weylComponent

#check TopComb.SubgroupSpace.isConnectedExtension_weylComponent
/-- info: 'TopComb.SubgroupSpace.isConnectedExtension_weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isConnectedExtension_weylComponent

#check TopComb.SubgroupSpace.weylComponent_le
/-- info: 'TopComb.SubgroupSpace.weylComponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.weylComponent_le

#check TopComb.SubgroupSpace.weylComponent_smul
/-- info: 'TopComb.SubgroupSpace.weylComponent_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.weylComponent_smul

#check TopComb.SubgroupSpace.identityComponentOf_centralizer_le_weylComponent
/-- info: 'TopComb.SubgroupSpace.identityComponentOf_centralizer_le_weylComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.identityComponentOf_centralizer_le_weylComponent

#check TopComb.SubgroupSpace.continuous_weylComponent
/-- info: 'TopComb.SubgroupSpace.continuous_weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.continuous_weylComponent

#check TopComb.SubgroupSpace.finite_normalizerQuotient_weylComponent
/-- info: 'TopComb.SubgroupSpace.finite_normalizerQuotient_weylComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.finite_normalizerQuotient_weylComponent

#check TopComb.SubgroupSpace.weylComponent_eq_self_iff
/-- info: 'TopComb.SubgroupSpace.weylComponent_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.weylComponent_eq_self_iff

#check TopComb.SubgroupClassSpace.weylComponent
/-- info: 'TopComb.SubgroupClassSpace.weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylComponent

#check TopComb.SubgroupClassSpace.weylComponent_mk
/-- info: 'TopComb.SubgroupClassSpace.weylComponent_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylComponent_mk

#check TopComb.SubgroupClassSpace.continuous_weylComponent
/-- info: 'TopComb.SubgroupClassSpace.continuous_weylComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.continuous_weylComponent

#check TopComb.SubgroupClassSpace.weylComponent_mem
/-- info: 'TopComb.SubgroupClassSpace.weylComponent_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylComponent_mem

#check TopComb.SubgroupClassSpace.weylComponent_eq_self
/-- info: 'TopComb.SubgroupClassSpace.weylComponent_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylComponent_eq_self

/-! ### WeylTori -/

#check TopComb.isTorus_sup_of_le_centralizer
/-- info: 'TopComb.isTorus_sup_of_le_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isTorus_sup_of_le_centralizer

#check TopComb.SubgroupSpace.IsMaximalTorusPreimage
/-- info: 'TopComb.SubgroupSpace.IsMaximalTorusPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsMaximalTorusPreimage

#check TopComb.SubgroupSpace.map_subgroupOf_weylPreimage
/-- info: 'TopComb.SubgroupSpace.map_subgroupOf_weylPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.map_subgroupOf_weylPreimage

#check TopComb.SubgroupSpace.commutator_weylPreimage_le
/-- info: 'TopComb.SubgroupSpace.commutator_weylPreimage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.commutator_weylPreimage_le

#check TopComb.SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient
/-- info: 'TopComb.SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient

#check TopComb.SubgroupSpace.exists_isMaximalTorusPreimage
/-- info: 'TopComb.SubgroupSpace.exists_isMaximalTorusPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.exists_isMaximalTorusPreimage

#check TopComb.SubgroupSpace.IsMaximalTorusPreimage.exists_smul_eq
/-- info: 'TopComb.SubgroupSpace.IsMaximalTorusPreimage.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsMaximalTorusPreimage.exists_smul_eq

#check TopComb.SubgroupSpace.IsMaximalTorusPreimage.identityComponentOf_centralizer_le
/-- info: 'TopComb.SubgroupSpace.IsMaximalTorusPreimage.identityComponentOf_centralizer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsMaximalTorusPreimage.identityComponentOf_centralizer_le

#check TopComb.SubgroupSpace.isMaximalTorusPreimage_iff
/-- info: 'TopComb.SubgroupSpace.isMaximalTorusPreimage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isMaximalTorusPreimage_iff

#check TopComb.SubgroupSpace.finite_normalizerQuotient_smul
/-- info: 'TopComb.SubgroupSpace.finite_normalizerQuotient_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.finite_normalizerQuotient_smul

#check TopComb.SubgroupSpace.IsMaximalTorusPreimage.smul
/-- info: 'TopComb.SubgroupSpace.IsMaximalTorusPreimage.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.IsMaximalTorusPreimage.smul

#check TopComb.SubgroupSpace.isClosed_setOf_isMaximalTorusPreimage
/-- info: 'TopComb.SubgroupSpace.isClosed_setOf_isMaximalTorusPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_isMaximalTorusPreimage

#check TopComb.SubgroupSpace.isMaximalTorusPreimage_iff_eq_weylComponent
/-- info: 'TopComb.SubgroupSpace.isMaximalTorusPreimage_iff_eq_weylComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupSpace.isMaximalTorusPreimage_iff_eq_weylComponent

#check TopComb.SubgroupClassSpace.weylTorus
/-- info: 'TopComb.SubgroupClassSpace.weylTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylTorus

#check TopComb.SubgroupClassSpace.weylTorus_mk
/-- info: 'TopComb.SubgroupClassSpace.weylTorus_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylTorus_mk

#check TopComb.SubgroupClassSpace.continuous_weylTorus
/-- info: 'TopComb.SubgroupClassSpace.continuous_weylTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.continuous_weylTorus

#check TopComb.SubgroupClassSpace.weylTorus_mem
/-- info: 'TopComb.SubgroupClassSpace.weylTorus_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylTorus_mem

#check TopComb.SubgroupClassSpace.weylTorus_eq_self
/-- info: 'TopComb.SubgroupClassSpace.weylTorus_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SubgroupClassSpace.weylTorus_eq_self

/-! ### FiniteRetractions -/

#check TopComb.FiniteRetractions
/-- info: 'TopComb.FiniteRetractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions

#check TopComb.FiniteRetractions.limit
/-- info: 'TopComb.FiniteRetractions.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.limit

#check TopComb.FiniteRetractions.toLimit
/-- info: 'TopComb.FiniteRetractions.toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.toLimit

#check TopComb.FiniteRetractions.coe_toLimit
/-- info: 'TopComb.FiniteRetractions.coe_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.coe_toLimit

#check TopComb.FiniteRetractions.continuous_toLimit
/-- info: 'TopComb.FiniteRetractions.continuous_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.continuous_toLimit

#check TopComb.FiniteRetractions.surjective_toLimit
/-- info: 'TopComb.FiniteRetractions.surjective_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.surjective_toLimit

#check TopComb.FiniteRetractions.isHomeomorph_toLimit
/-- info: 'TopComb.FiniteRetractions.isHomeomorph_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.FiniteRetractions.isHomeomorph_toLimit

#check TopComb.exists_finiteRetractions
/-- info: 'TopComb.exists_finiteRetractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_finiteRetractions

#check TopComb.exists_finiteRetractions_subgroupClassSpace
/-- info: 'TopComb.exists_finiteRetractions_subgroupClassSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_finiteRetractions_subgroupClassSpace

#check TopComb.exists_finiteRetractions_finiteWeylClasses
/-- info: 'TopComb.exists_finiteRetractions_finiteWeylClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_finiteRetractions_finiteWeylClasses
