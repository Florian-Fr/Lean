import TopComb.Probability.RandomGraph.DeferredForestAddress
import TopComb.Probability.RandomGraph.DeferredForestRounds
import TopComb.Probability.RandomGraph.DeferredOnlineForest
import TopComb.Probability.RandomGraph.DeferredOnlineForestCaps
import TopComb.Probability.RandomGraph.DeferredOnlineForestAgreement
import TopComb.Probability.RandomGraph.DeferredArrivalBudgetInvariant
import TopComb.Probability.RandomGraph.DeferredOnlineReferenceJoint

/-! # Verified online ridge genealogy and joint reference certificate -/

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_injective

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_eq_implies_facet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_eq_implies_facet_eq

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_unique

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_of_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_of_seed

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_created' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.followOne_created' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.followOne_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.follow_append_single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.follow_append_single

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_spec

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_injective

/-- info: 'TopComb.RandomGraph.regularAddressList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList

/-- info: 'TopComb.RandomGraph.regularAddressList_length_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_length_lt

/-- info: 'TopComb.RandomGraph.regularAddressOfList' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressOfList

/-- info: 'TopComb.RandomGraph.regularAddressList_ofList' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_ofList

/-- info: 'TopComb.RandomGraph.regularAddressOfList_list' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressOfList_list

/-- info: 'TopComb.RandomGraph.regularAddressList_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_injective

/-- info: 'TopComb.RandomGraph.regularPrefixEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPrefixEmbedding

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.seedOf_created' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.seedOf_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.letters_created' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.letters_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.address' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.address

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.subtreeEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.subtreeEmbedding

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.regular_survival_of_bush' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.regular_survival_of_bush

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.initial

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.insertArrival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.insertArrival

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.insertArrival_old' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.insertArrival_old

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.cast_extraTotal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.cast_extraTotal

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.cast_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.cast_labels

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.testList_exists_hits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.testList_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.runCliqueBreadth_exists_round_hits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.runCliqueBreadth_exists_round_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits_full

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits_full

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial_valid

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_old' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_old

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_ordinary

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_seed

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_cases

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.fresh_child' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.fresh_child

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_valid

/-- info: 'TopComb.RandomGraph.ordinaryRidgeMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryRidgeMap_injective

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot_group_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot_group_lt

/-- info: 'TopComb.RandomGraph.ordinaryNewRidges_disjoint_old' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewRidges_disjoint_old

/-- info: 'TopComb.RandomGraph.ordinaryNewRidges_subset_new' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewRidges_subset_new

/-- info: 'TopComb.RandomGraph.discoveredRidges_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_mono

/-- info: 'TopComb.RandomGraph.completeActual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual

/-- info: 'TopComb.RandomGraph.completeActual_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_valid

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial_seedComplete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial_seedComplete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_seedComplete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_seedComplete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.seed_count_le_card_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.seed_count_le_card_of_cover

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_length_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_length_bound

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_group_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_group_bound

/-- info: 'TopComb.RandomGraph.completeFromOracle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeFromOracle

/-- info: 'TopComb.RandomGraph.actual_test_arrivals_sdiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actual_test_arrivals_sdiff

/-- info: 'TopComb.RandomGraph.completeFromOracle_eq_completeActual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeFromOracle_eq_completeActual

/-- info: 'TopComb.RandomGraph.seedRidge_mem_markRidges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.seedRidge_mem_markRidges

/-- info: 'TopComb.RandomGraph.seed_count_le_marks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.seed_count_le_marks

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.initial

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeFromOracle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeFromOracle

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeActual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeActual

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeFromOracle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeFromOracle_eq

/-- info: 'TopComb.RandomGraph.parentAxisIndex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.parentAxisIndex_congr

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot_apply_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot_apply_map

/-- info: 'TopComb.RandomGraph.completeActual_old_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_old_label

/-- info: 'TopComb.RandomGraph.completeActual_child_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_child_label

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryFacet_mem_discovered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryFacet_mem_discovered

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parent_mem_discoveredRidges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parent_mem_discoveredRidges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.created_mem_discoveredRidges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.created_mem_discoveredRidges

/-- info: 'TopComb.RandomGraph.arrivalAddressAgreement_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddressAgreement_initial

/-- info: 'TopComb.RandomGraph.arrivalAddressAgreement_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddressAgreement_test

/-- info: 'TopComb.RandomGraph.ArrivalAddressAgreement.ordinary_has_address' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalAddressAgreement.ordinary_has_address

/-- info: 'TopComb.RandomGraph.ArrivalAddressAgreement.created_not_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalAddressAgreement.created_not_seed

/-- info: 'TopComb.RandomGraph.arrivalAddress_seed_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddress_seed_bound

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_sum_eq_internal_edges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_sum_eq_internal_edges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_add_prescribed_eq_edges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_add_prescribed_eq_edges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_eq

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.initial

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.prepare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.prepare

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceNext_joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceNext_joint

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_joint

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_initial_joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_initial_joint

