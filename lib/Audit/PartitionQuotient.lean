import TopComb.Morse.PartitionQuotientSimplices

/-!
# Axiom audit: the quotient of the partition lattice by the symmetric group

The statements of the results on orbits of chains, collapsible trisps, types of set partitions,
and the quotient of the order complex of the partition lattice by the symmetric group, and a check
that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check @TopComb.nerveSimplex_ext
/--
info: 'TopComb.nerveSimplex_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveSimplex_ext

#check @TopComb.posetNerveAction
/--
info: 'TopComb.posetNerveAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveAction

#check @TopComb.posetNerveAction_app_obj
/--
info: 'TopComb.posetNerveAction_app_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveAction_app_obj

#check @TopComb.nonsingular_orbitSSet_posetNerveAction
/--
info: 'TopComb.nonsingular_orbitSSet_posetNerveAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonsingular_orbitSSet_posetNerveAction

#check @TopComb.apply_eq_of_le_apply
/--
info: 'TopComb.apply_eq_of_le_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_of_le_apply

#check @TopComb.chainAct
/--
info: 'TopComb.chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainAct

#check @TopComb.mem_chainAct
/--
info: 'TopComb.mem_chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_chainAct

#check @TopComb.apply_mem_chainAct
/--
info: 'TopComb.apply_mem_chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_mem_chainAct

#check @TopComb.card_chainAct
/--
info: 'TopComb.card_chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_chainAct

#check @TopComb.chainAct_one
/--
info: 'TopComb.chainAct_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainAct_one

#check @TopComb.chainAct_mul
/--
info: 'TopComb.chainAct_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainAct_mul

#check @TopComb.chainAct_mono
/--
info: 'TopComb.chainAct_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainAct_mono

#check @TopComb.chainOrbitSetoid
/--
info: 'TopComb.chainOrbitSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitSetoid

#check @TopComb.ChainOrbit
/--
info: 'TopComb.ChainOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit

#check @TopComb.ChainOrbit.mk
/--
info: 'TopComb.ChainOrbit.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk

#check @TopComb.ChainOrbit.mk_surjective
/--
info: 'TopComb.ChainOrbit.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_surjective

#check @TopComb.ChainOrbit.mk_eq_mk_iff
/--
info: 'TopComb.ChainOrbit.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_eq_mk_iff

#check @TopComb.ChainOrbit.mk_chainAct
/--
info: 'TopComb.ChainOrbit.mk_chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_chainAct

#check @TopComb.ChainOrbit.card
/--
info: 'TopComb.ChainOrbit.card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.card

#check @TopComb.ChainOrbit.card_mk
/--
info: 'TopComb.ChainOrbit.card_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.card_mk

#check @TopComb.ChainOrbit.card_pos
/--
info: 'TopComb.ChainOrbit.card_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.card_pos

#check @TopComb.ChainOrbit.mk_le_mk_iff
/--
info: 'TopComb.ChainOrbit.mk_le_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_le_mk_iff

#check @TopComb.ChainOrbit.mk_mono
/--
info: 'TopComb.ChainOrbit.mk_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_mono

#check @TopComb.ChainOrbit.card_strictMono
/--
info: 'TopComb.ChainOrbit.card_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.card_strictMono

#check @TopComb.ChainOrbit.mk_covBy_mk
/--
info: 'TopComb.ChainOrbit.mk_covBy_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.mk_covBy_mk

#check @TopComb.simplexOrbit
/--
info: 'TopComb.simplexOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexOrbit

#check @TopComb.chainOrbitSimplex
/--
info: 'TopComb.chainOrbitSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitSimplex

#check @TopComb.dim_chainOrbitSimplex
/--
info: 'TopComb.dim_chainOrbitSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dim_chainOrbitSimplex

#check @TopComb.coe_eq_range_simplex
/--
info: 'TopComb.coe_eq_range_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_eq_range_simplex

#check @TopComb.chainOrbitSimplex_surjective
/--
info: 'TopComb.chainOrbitSimplex_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitSimplex_surjective

#check @TopComb.chainOrbitSimplex_le_iff
/--
info: 'TopComb.chainOrbitSimplex_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitSimplex_le_iff

#check @TopComb.chainOrbitIsoN
/--
info: 'TopComb.chainOrbitIsoN' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitIsoN

#check @TopComb.chainOrbitIsoN_mk
/--
info: 'TopComb.chainOrbitIsoN_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainOrbitIsoN_mk

#check @TopComb.dim_chainOrbitIsoN
/--
info: 'TopComb.dim_chainOrbitIsoN' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dim_chainOrbitIsoN

#check @TopComb.ChainOrbit.instFinite
/--
info: 'TopComb.ChainOrbit.instFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.instFinite

#check @TopComb.ChainOrbit.instLE
/--
info: 'TopComb.ChainOrbit.instLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.instLE

#check @TopComb.ChainOrbit.instPartialOrder
/--
info: 'TopComb.ChainOrbit.instPartialOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOrbit.instPartialOrder

#check @TopComb.PosetMatching.IsAcyclic.reflTransGen_elementaryCellCollapse
/--
info: 'TopComb.PosetMatching.IsAcyclic.reflTransGen_elementaryCellCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.reflTransGen_elementaryCellCollapse

#check @TopComb.reflTransGen_elementaryCellCollapse_iff
/--
info: 'TopComb.reflTransGen_elementaryCellCollapse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflTransGen_elementaryCellCollapse_iff

#check @TopComb.IsCollapsibleTrisp
/--
info: 'TopComb.IsCollapsibleTrisp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollapsibleTrisp

#check @TopComb.isCollapsibleTrisp_iff_exists_isAcyclic
/--
info: 'TopComb.isCollapsibleTrisp_iff_exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapsibleTrisp_iff_exists_isAcyclic

#check @TopComb.finite_realization_of_finite_N
/--
info: 'TopComb.finite_realization_of_finite_N' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_realization_of_finite_N

#check @TopComb.isCollapsibleTrisp_iff_isCollapsible
/--
info: 'TopComb.isCollapsibleTrisp_iff_isCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapsibleTrisp_iff_isCollapsible

#check @TopComb.CellPoset.IsCollapsible.contractibleSpace
/--
info: 'TopComb.CellPoset.IsCollapsible.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsCollapsible.contractibleSpace

#check @TopComb.IsCollapsibleTrisp.contractibleSpace
/--
info: 'TopComb.IsCollapsibleTrisp.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollapsibleTrisp.contractibleSpace

#check @TopComb.IsCollapsibleTrisp.nonempty
/--
info: 'TopComb.IsCollapsibleTrisp.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollapsibleTrisp.nonempty

#check @TopComb.setoidCongr_one
/--
info: 'TopComb.setoidCongr_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidCongr_one

#check @TopComb.setoidCongr_mul
/--
info: 'TopComb.setoidCongr_mul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidCongr_mul

#check @TopComb.setoidCongr_eq_of_le
/--
info: 'TopComb.setoidCongr_eq_of_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidCongr_eq_of_le

#check @TopComb.setoidCongr_eq_of_ge
/--
info: 'TopComb.setoidCongr_eq_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidCongr_eq_of_ge

#check @TopComb.IsPairing
/--
info: 'TopComb.IsPairing' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing

#check @TopComb.isPairing_bot
/--
info: 'TopComb.isPairing_bot' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_bot

#check @TopComb.IsPairing.mono
/--
info: 'TopComb.IsPairing.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing.mono

#check @TopComb.isPairing_blockSetoid_pair
/--
info: 'TopComb.isPairing_blockSetoid_pair' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_blockSetoid_pair

#check @TopComb.IsPairing.setoidCongr
/--
info: 'TopComb.IsPairing.setoidCongr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing.setoidCongr

#check @TopComb.isPairing_setoidCongr_iff
/--
info: 'TopComb.isPairing_setoidCongr_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_setoidCongr_iff

#check @TopComb.not_isPairing_top
/--
info: 'TopComb.not_isPairing_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPairing_top

#check @TopComb.IsMaxPairing
/--
info: 'TopComb.IsMaxPairing' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing

#check @TopComb.IsMaxPairing.isPairing
/--
info: 'TopComb.IsMaxPairing.isPairing' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.isPairing

#check @TopComb.IsMaxPairing.le
/--
info: 'TopComb.IsMaxPairing.le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.le

#check @TopComb.IsMaxPairing.eq_of_le
/--
info: 'TopComb.IsMaxPairing.eq_of_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.eq_of_le

#check @TopComb.IsPairing.exists_isMaxPairing
/--
info: 'TopComb.IsPairing.exists_isMaxPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing.exists_isMaxPairing

#check @TopComb.IsMaxPairing.of_le
/--
info: 'TopComb.IsMaxPairing.of_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.of_le

#check @TopComb.IsMaxPairing.rel_of_forall_eq
/--
info: 'TopComb.IsMaxPairing.rel_of_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.rel_of_forall_eq

#check @TopComb.IsMaxPairing.ne_bot
/--
info: 'TopComb.IsMaxPairing.ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.ne_bot

#check @TopComb.IsPairing.ne_top
/--
info: 'TopComb.IsPairing.ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing.ne_top

#check @TopComb.IsMaxPairing.setoidCongr
/--
info: 'TopComb.IsMaxPairing.setoidCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.setoidCongr

#check @TopComb.IsMaxPairing.exists_perm
/--
info: 'TopComb.IsMaxPairing.exists_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.exists_perm

#check @TopComb.IsPairing.exists_perm_of_partitionRank_eq
/--
info: 'TopComb.IsPairing.exists_perm_of_partitionRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairing.exists_perm_of_partitionRank_eq

#check @TopComb.exists_forall_le_of_isChain
/--
info: 'TopComb.exists_forall_le_of_isChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_le_of_isChain

#check @TopComb.exists_perm_of_image_partitionRank_eq
/--
info: 'TopComb.exists_perm_of_image_partitionRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perm_of_image_partitionRank_eq

#check @TopComb.blockSize
/--
info: 'TopComb.blockSize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSize

#check @TopComb.blockSize_pos
/--
info: 'TopComb.blockSize_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSize_pos

#check @TopComb.exists_perm_of_blockEquiv
/--
info: 'TopComb.exists_perm_of_blockEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perm_of_blockEquiv

#check @TopComb.blockSize_setoidCongr
/--
info: 'TopComb.blockSize_setoidCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSize_setoidCongr

#check @TopComb.setoidBlockMap
/--
info: 'TopComb.setoidBlockMap' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidBlockMap

#check @TopComb.exists_perm_iff_exists_blockEquiv
/--
info: 'TopComb.exists_perm_iff_exists_blockEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perm_iff_exists_blockEquiv

#check @TopComb.blockFintype
/--
info: 'TopComb.blockFintype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockFintype

#check @TopComb.partitionType
/--
info: 'TopComb.partitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType

#check @TopComb.partitionType_parts
/--
info: 'TopComb.partitionType_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_parts

#check @TopComb.exists_equiv_of_map_univ_eq
/--
info: 'TopComb.exists_equiv_of_map_univ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_of_map_univ_eq

#check @TopComb.partitionType_eq_iff
/--
info: 'TopComb.partitionType_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_eq_iff

#check @TopComb.partitionType_surjective
/--
info: 'TopComb.partitionType_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_surjective

#check @TopComb.isPairing_iff_blockSize_le
/--
info: 'TopComb.isPairing_iff_blockSize_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_iff_blockSize_le

#check @TopComb.pairPartition
/--
info: 'TopComb.pairPartition' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPartition

#check @TopComb.pairPartition_congr
/--
info: 'TopComb.pairPartition_congr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPartition_congr

#check @TopComb.pairPartition_injective
/--
info: 'TopComb.pairPartition_injective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPartition_injective

#check @TopComb.pairNumber
/--
info: 'TopComb.pairNumber' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairNumber

#check @TopComb.two_mul_pairNumber_le
/--
info: 'TopComb.two_mul_pairNumber_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_pairNumber_le

#check @TopComb.pairRefinement
/--
info: 'TopComb.pairRefinement' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRefinement

#check @TopComb.numBlocks_eq_card_parts
/--
info: 'TopComb.numBlocks_eq_card_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.numBlocks_eq_card_parts

#check @TopComb.exists_partitionType_parts_eq
/--
info: 'TopComb.exists_partitionType_parts_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionType_parts_eq

#check @TopComb.two_mul_partitionRank_le
/--
info: 'TopComb.two_mul_partitionRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_partitionRank_le

#check @TopComb.partitionType_eq_pairPartition
/--
info: 'TopComb.partitionType_eq_pairPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_eq_pairPartition

#check @TopComb.isPairing_of_partitionType_eq
/--
info: 'TopComb.isPairing_of_partitionType_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_of_partitionType_eq

#check @TopComb.blockSize_eq_sum
/--
info: 'TopComb.blockSize_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSize_eq_sum

#check @TopComb.partitionRank_add_sum_eq
/--
info: 'TopComb.partitionRank_add_sum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionRank_add_sum_eq

#check @TopComb.pairNumber_partitionType
/--
info: 'TopComb.pairNumber_partitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairNumber_partitionType

#check @TopComb.partitionRank_le_pairNumber
/--
info: 'TopComb.partitionRank_le_pairNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionRank_le_pairNumber

#check @TopComb.IsMaxPairing.partitionRank_eq
/--
info: 'TopComb.IsMaxPairing.partitionRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaxPairing.partitionRank_eq

#check @TopComb.isMaxPairing_iff_partitionType
/--
info: 'TopComb.isMaxPairing_iff_partitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaxPairing_iff_partitionType

#check @TopComb.permPartitionAction
/--
info: 'TopComb.permPartitionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permPartitionAction

#check @TopComb.coe_permPartitionAction
/--
info: 'TopComb.coe_permPartitionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_permPartitionAction

#check @TopComb.PartitionChain
/--
info: 'TopComb.PartitionChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionChain

#check @TopComb.PartitionChain.total
/--
info: 'TopComb.PartitionChain.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionChain.total

#check @TopComb.PartitionChain.nonempty
/--
info: 'TopComb.PartitionChain.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionChain.nonempty

#check @TopComb.pairingBound
/--
info: 'TopComb.pairingBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingBound

#check @TopComb.pairingBound_le
/--
info: 'TopComb.pairingBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingBound_le

#check @TopComb.le_pairingBound
/--
info: 'TopComb.le_pairingBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_pairingBound

#check @TopComb.pairingBound_congr
/--
info: 'TopComb.pairingBound_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingBound_congr

#check @TopComb.pairingBound_chainAct
/--
info: 'TopComb.pairingBound_chainAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingBound_chainAct

#check @TopComb.pairingBound_eq_top_or
/--
info: 'TopComb.pairingBound_eq_top_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingBound_eq_top_or

#check @TopComb.exists_pairing_ge
/--
info: 'TopComb.exists_pairing_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairing_ge

#check @TopComb.IsPairingPivot
/--
info: 'TopComb.IsPairingPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairingPivot

#check @TopComb.IsPairingPivot.map_perm
/--
info: 'TopComb.IsPairingPivot.map_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairingPivot.map_perm

#check @TopComb.IsPairingPivot.eq
/--
info: 'TopComb.IsPairingPivot.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairingPivot.eq

#check @TopComb.IsPairingPivot.le_of_isPairing
/--
info: 'TopComb.IsPairingPivot.le_of_isPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairingPivot.le_of_isPairing

#check @TopComb.exists_isPairingPivot
/--
info: 'TopComb.exists_isPairingPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPairingPivot

#check @TopComb.IsPairingPivot.exists_perm
/--
info: 'TopComb.IsPairingPivot.exists_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairingPivot.exists_perm

#check @TopComb.HasPairingPivot
/--
info: 'TopComb.HasPairingPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPairingPivot

#check @TopComb.HasPairingPivot.map_perm
/--
info: 'TopComb.HasPairingPivot.map_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPairingPivot.map_perm

#check @TopComb.IsPivotExtension
/--
info: 'TopComb.IsPivotExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension

#check @TopComb.IsPivotExtension.le
/--
info: 'TopComb.IsPivotExtension.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.le

#check @TopComb.IsPivotExtension.card_eq
/--
info: 'TopComb.IsPivotExtension.card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.card_eq

#check @TopComb.IsPivotExtension.pairingBound_eq
/--
info: 'TopComb.IsPivotExtension.pairingBound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.pairingBound_eq

#check @TopComb.IsPivotExtension.hasPairingPivot
/--
info: 'TopComb.IsPivotExtension.hasPairingPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.hasPairingPivot

#check @TopComb.IsPivotExtension.not_hasPairingPivot
/--
info: 'TopComb.IsPivotExtension.not_hasPairingPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.not_hasPairingPivot

#check @TopComb.IsPivotExtension.map_perm
/--
info: 'TopComb.IsPivotExtension.map_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.map_perm

#check @TopComb.IsPivotExtension.eq_of_eq
/--
info: 'TopComb.IsPivotExtension.eq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.eq_of_eq

#check @TopComb.IsPivotExtension.exists_chainAct_eq
/--
info: 'TopComb.IsPivotExtension.exists_chainAct_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPivotExtension.exists_chainAct_eq

#check @TopComb.exists_isPivotExtension
/--
info: 'TopComb.exists_isPivotExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPivotExtension

#check @TopComb.HasPairingPivot.exists_isPivotExtension
/--
info: 'TopComb.HasPairingPivot.exists_isPivotExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPairingPivot.exists_isPivotExtension

#check @TopComb.PartitionChainOrbit
/--
info: 'TopComb.PartitionChainOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionChainOrbit

#check @TopComb.partitionOrbitMatching
/--
info: 'TopComb.partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionOrbitMatching

#check @TopComb.mem_pairs_partitionOrbitMatching
/--
info: 'TopComb.mem_pairs_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pairs_partitionOrbitMatching

#check @TopComb.mk_mem_lower_partitionOrbitMatching
/--
info: 'TopComb.mk_mem_lower_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_lower_partitionOrbitMatching

#check @TopComb.mk_mem_upper_partitionOrbitMatching
/--
info: 'TopComb.mk_mem_upper_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_upper_partitionOrbitMatching

#check @TopComb.mk_mem_critical_partitionOrbitMatching
/--
info: 'TopComb.mk_mem_critical_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_critical_partitionOrbitMatching

#check @TopComb.critical_partitionOrbitMatching
/--
info: 'TopComb.critical_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.critical_partitionOrbitMatching

#check @TopComb.isAcyclic_partitionOrbitMatching
/--
info: 'TopComb.isAcyclic_partitionOrbitMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_partitionOrbitMatching

#check @TopComb.partitionQuotient
/--
info: 'TopComb.partitionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionQuotient

#check @TopComb.nonsingular_partitionQuotient
/--
info: 'TopComb.nonsingular_partitionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonsingular_partitionQuotient

#check @TopComb.finite_partitionQuotient_N
/--
info: 'TopComb.finite_partitionQuotient_N' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_partitionQuotient_N

#check @TopComb.isCollapsibleTrisp_partitionQuotient
/--
info: 'TopComb.isCollapsibleTrisp_partitionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapsibleTrisp_partitionQuotient

#check @TopComb.contractibleSpace_partitionQuotient
/--
info: 'TopComb.contractibleSpace_partitionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_partitionQuotient

#check @TopComb.isEmpty_partitionQuotient_N
/--
info: 'TopComb.isEmpty_partitionQuotient_N' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_partitionQuotient_N

#check @TopComb.isCollapsibleTrisp_partitionQuotient_iff
/--
info: 'TopComb.isCollapsibleTrisp_partitionQuotient_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapsibleTrisp_partitionQuotient_iff

#check @TopComb.PosetMatching.filterLower
/--
info: 'TopComb.PosetMatching.filterLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.filterLower

#check @TopComb.PosetMatching.mk_mem_pairs_filterLower
/--
info: 'TopComb.PosetMatching.mk_mem_pairs_filterLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mk_mem_pairs_filterLower

#check @TopComb.PosetMatching.IsAcyclic.filterLower
/--
info: 'TopComb.PosetMatching.IsAcyclic.filterLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.filterLower

#check @TopComb.PosetMatching.critical_filterLower
/--
info: 'TopComb.PosetMatching.critical_filterLower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.critical_filterLower

#check @TopComb.pairNumber_partitionType_top
/--
info: 'TopComb.pairNumber_partitionType_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairNumber_partitionType_top

#check @TopComb.isPairingPivot_iff_partitionType
/--
info: 'TopComb.isPairingPivot_iff_partitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairingPivot_iff_partitionType

#check @TopComb.pairingOrbits
/--
info: 'TopComb.pairingOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingOrbits

#check @TopComb.mk_mem_pairingOrbits
/--
info: 'TopComb.mk_mem_pairingOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_pairingOrbits

#check @TopComb.isLowerSet_pairingOrbits
/--
info: 'TopComb.isLowerSet_pairingOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLowerSet_pairingOrbits

#check @TopComb.isInvariant_pairingOrbits
/--
info: 'TopComb.isInvariant_pairingOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInvariant_pairingOrbits

#check @TopComb.critical_subset_pairingOrbits
/--
info: 'TopComb.critical_subset_pairingOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.critical_subset_pairingOrbits

#check @TopComb.nonpairingMatching
/--
info: 'TopComb.nonpairingMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonpairingMatching

#check @TopComb.isAcyclic_nonpairingMatching
/--
info: 'TopComb.isAcyclic_nonpairingMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_nonpairingMatching

#check @TopComb.critical_nonpairingMatching
/--
info: 'TopComb.critical_nonpairingMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.critical_nonpairingMatching

#check @TopComb.mk_mem_pairs_nonpairingMatching
/--
info: 'TopComb.mk_mem_pairs_nonpairingMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_pairs_nonpairingMatching

#check @TopComb.orbitRanks
/--
info: 'TopComb.orbitRanks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRanks

#check @TopComb.mem_orbitRanks_mk
/--
info: 'TopComb.mem_orbitRanks_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orbitRanks_mk

#check @TopComb.orbitRanks_mono
/--
info: 'TopComb.orbitRanks_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRanks_mono

#check @TopComb.le_of_orbitRanks_subset
/--
info: 'TopComb.le_of_orbitRanks_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_orbitRanks_subset

#check @TopComb.partitionRank_mem_Icc
/--
info: 'TopComb.partitionRank_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionRank_mem_Icc

#check @TopComb.exists_chain_of_ranks
/--
info: 'TopComb.exists_chain_of_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chain_of_ranks

#check @TopComb.pairingOrbitsOrderIso
/--
info: 'TopComb.pairingOrbitsOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingOrbitsOrderIso

#check @TopComb.coe_pairingOrbitsOrderIso
/--
info: 'TopComb.coe_pairingOrbitsOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_pairingOrbitsOrderIso

#check @TopComb.pivotNumber
/--
info: 'TopComb.pivotNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pivotNumber

#check @TopComb.pivotNumber_mk
/--
info: 'TopComb.pivotNumber_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pivotNumber_mk

#check @TopComb.isGreatest_pivotNumber
/--
info: 'TopComb.isGreatest_pivotNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGreatest_pivotNumber

#check @TopComb.antitone_pivotNumber
/--
info: 'TopComb.antitone_pivotNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antitone_pivotNumber

#check @TopComb.pivotNumber_up
/--
info: 'TopComb.pivotNumber_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pivotNumber_up

#check @TopComb.mk_mem_pairs_iff_pivotNumber
/--
info: 'TopComb.mk_mem_pairs_iff_pivotNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_pairs_iff_pivotNumber

#check @TopComb.mk_mem_critical_iff_partitionType
/--
info: 'TopComb.mk_mem_critical_iff_partitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_critical_iff_partitionType

#check @TopComb.orbitsπ_partition_eq_iff
/--
info: 'TopComb.orbitsπ_partition_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_partition_eq_iff

#check @TopComb.δ_orbitsπ_partition
/--
info: 'TopComb.δ_orbitsπ_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.δ_orbitsπ_partition

#check @TopComb.partitionType_top_parts
/--
info: 'TopComb.partitionType_top_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_top_parts

#check @TopComb.partitionType_bot_parts
/--
info: 'TopComb.partitionType_bot_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_bot_parts

#check @TopComb.partitionType_eq_top_iff
/--
info: 'TopComb.partitionType_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_eq_top_iff

#check @TopComb.partitionType_eq_bot_iff
/--
info: 'TopComb.partitionType_eq_bot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_eq_bot_iff

#check @TopComb.vertexPartitionType
/--
info: 'TopComb.vertexPartitionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexPartitionType

#check @TopComb.vertexPartitionType_orbitsπ
/--
info: 'TopComb.vertexPartitionType_orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexPartitionType_orbitsπ

#check @TopComb.partitionQuotientVertexEquiv
/--
info: 'TopComb.partitionQuotientVertexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionQuotientVertexEquiv

#check @TopComb.coe_partitionQuotientVertexEquiv
/--
info: 'TopComb.coe_partitionQuotientVertexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_partitionQuotientVertexEquiv

#check @TopComb.pairingCells
/--
info: 'TopComb.pairingCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairingCells

#check @TopComb.reflTransGen_collapse_pairingCells
/--
info: 'TopComb.reflTransGen_collapse_pairingCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflTransGen_collapse_pairingCells

#check @TopComb.isPairing_of_card_eq_three
/--
info: 'TopComb.isPairing_of_card_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairing_of_card_eq_three

#check @TopComb.existsUnique_partitionQuotient_N
/--
info: 'TopComb.existsUnique_partitionQuotient_N' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_partitionQuotient_N

#check @TopComb.nonempty_unique_partitionQuotient
/--
info: 'TopComb.nonempty_unique_partitionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_unique_partitionQuotient

#check @TopComb.card_partition_five
/--
info: 'TopComb.card_partition_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_partition_five

#check @TopComb.natCard_partitionQuotient_five_vertices
/--
info: 'TopComb.natCard_partitionQuotient_five_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_partitionQuotient_five_vertices

#check @TopComb.partitionType_ker_parts
/--
info: 'TopComb.partitionType_ker_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_ker_parts

#check @TopComb.fivePair
/--
info: 'TopComb.fivePair' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fivePair

#check @TopComb.fiveTriple
/--
info: 'TopComb.fiveTriple' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiveTriple

#check @TopComb.fiveTriple'
/--
info: 'TopComb.fiveTriple'' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiveTriple'

#check @TopComb.fivePair_le
/--
info: 'TopComb.fivePair_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fivePair_le

#check @TopComb.fivePair_le'
/--
info: 'TopComb.fivePair_le'' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fivePair_le'

#check @TopComb.partitionType_five
/--
info: 'TopComb.partitionType_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionType_five

#check @TopComb.partitionQuotientEdge
/--
info: 'TopComb.partitionQuotientEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionQuotientEdge

#check @TopComb.partitionQuotientEdge_eq_iff
/--
info: 'TopComb.partitionQuotientEdge_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionQuotientEdge_eq_iff

#check @TopComb.partitionQuotientEdge_mem_nonDegenerate
/--
info: 'TopComb.partitionQuotientEdge_mem_nonDegenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionQuotientEdge_mem_nonDegenerate

#check @TopComb.vertexPartitionType_δ_partitionQuotientEdge
/--
info: 'TopComb.vertexPartitionType_δ_partitionQuotientEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexPartitionType_δ_partitionQuotientEdge

#check @TopComb.exists_ne_edges_partitionQuotient_five
/--
info: 'TopComb.exists_ne_edges_partitionQuotient_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_edges_partitionQuotient_five
