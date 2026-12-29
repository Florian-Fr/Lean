import TopComb.Probability.RandomGraph.SubcriticalPeeling
import TopComb.Probability.RandomGraph.CoreLocalization
import TopComb.Probability.RandomGraph.AdaptiveHitBound
import TopComb.Probability.RandomGraph.CollapseCommutation
import TopComb.Probability.RandomGraph.DeferredBundleBounds
import TopComb.Probability.RandomGraph.PoissonPeeling
import TopComb.Probability.RandomGraph.ExceptionalCliqueCount
import TopComb.Probability.RandomGraph.CollapseRestriction
import TopComb.Probability.RandomGraph.CollapseComponentTransfer
import TopComb.Probability.RandomGraph.GrowingDensityBound

/-! Exact standard-axiom guards for the verified components of the Newman first-phase argument.
This does not assert an end-to-end random flag theorem. -/

/-- info: 'TopComb.RandomGraph.peelingStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep

/-- info: 'TopComb.RandomGraph.peelingProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb

/-- info: 'TopComb.RandomGraph.peelingProb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_zero

/-- info: 'TopComb.RandomGraph.peelingProb_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_succ

/-- info: 'TopComb.RandomGraph.peelingThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingThreshold

/-- info: 'TopComb.RandomGraph.PeelingSubcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PeelingSubcritical

/-- info: 'TopComb.RandomGraph.peelingSubcritical_of_lt_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingSubcritical_of_lt_threshold

/-- info: 'TopComb.RandomGraph.peelingStep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep_nonneg

/-- info: 'TopComb.RandomGraph.peelingStep_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep_lt_one

/-- info: 'TopComb.RandomGraph.peelingStep_le_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep_le_mul_pow

/-- info: 'TopComb.RandomGraph.peelingStep_lt_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep_lt_self

/-- info: 'TopComb.RandomGraph.peelingProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_nonneg

/-- info: 'TopComb.RandomGraph.peelingProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_le_one

/-- info: 'TopComb.RandomGraph.peelingProb_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_antitone

/-- info: 'TopComb.RandomGraph.tendsto_peelingProb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_peelingProb_zero

/-- info: 'TopComb.RandomGraph.peelingProb_double_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_double_exponential

/-- info: 'TopComb.RandomGraph.peelingProb_double_exponential_of_lt_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_double_exponential_of_lt_threshold

/-- info: 'TopComb.RandomGraph.peelingProb_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingProb_exp_bound

/-- info: 'TopComb.RandomGraph.DownwardBush' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DownwardBush

/-- info: 'TopComb.RandomGraph.CoreFacetStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CoreFacetStep

/-- info: 'TopComb.RandomGraph.core_of_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.core_of_reachable

/-- info: 'TopComb.RandomGraph.reflTransGen_crosses_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.reflTransGen_crosses_level

/-- info: 'TopComb.RandomGraph.HasCoreCofaces' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HasCoreCofaces

/-- info: 'TopComb.RandomGraph.HasOrdinaryChildren' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HasOrdinaryChildren

/-- info: 'TopComb.RandomGraph.CompatibleLevels' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CompatibleLevels

/-- info: 'TopComb.RandomGraph.OrdinaryOffMarks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OrdinaryOffMarks

/-- info: 'TopComb.RandomGraph.clear_levels_force_bush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.clear_levels_force_bush

/-- info: 'TopComb.RandomGraph.core_level_near_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.core_level_near_mark

/-- info: 'TopComb.RandomGraph.markedLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedLevels

/-- info: 'TopComb.RandomGraph.card_markedLevels_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_markedLevels_le

/-- info: 'TopComb.RandomGraph.covered_levels_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.covered_levels_bound

/-- info: 'TopComb.RandomGraph.core_component_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.core_component_localized

/-- info: 'TopComb.RandomGraph.hitIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hitIntersection

/-- info: 'TopComb.RandomGraph.hitCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hitCount

/-- info: 'TopComb.RandomGraph.hitIntersection_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hitIntersection_empty

/-- info: 'TopComb.RandomGraph.hitIntersection_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hitIntersection_insert

/-- info: 'TopComb.RandomGraph.AdaptiveHitCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveHitCondition

/-- info: 'TopComb.RandomGraph.measurableSet_hitIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.measurableSet_hitIntersection

/-- info: 'TopComb.RandomGraph.adaptiveHitCondition_of_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.adaptiveHitCondition_of_history

/-- info: 'TopComb.RandomGraph.measureReal_hitIntersection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.measureReal_hitIntersection_le

/-- info: 'TopComb.RandomGraph.atLeastHits_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.atLeastHits_subset_union

/-- info: 'TopComb.RandomGraph.measureReal_atLeastHits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.measureReal_atLeastHits_le

/-- info: 'TopComb.RandomGraph.measureReal_atLeastHits_le_of_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.measureReal_atLeastHits_le_of_history

/-- info: 'TopComb.RandomGraph.FreePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair

/-- info: 'TopComb.RandomGraph.erasePair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.erasePair

/-- info: 'TopComb.RandomGraph.mem_erasePair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_erasePair

/-- info: 'TopComb.RandomGraph.erasePair_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.erasePair_subset

/-- info: 'TopComb.RandomGraph.erasePair_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.erasePair_comm

/-- info: 'TopComb.RandomGraph.erasePair_downwardClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.erasePair_downwardClosed

/-- info: 'TopComb.RandomGraph.FreePair.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair.mono

/-- info: 'TopComb.RandomGraph.HighCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapse

/-- info: 'TopComb.RandomGraph.HighCollapses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses

/-- info: 'TopComb.RandomGraph.HighCollapses.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.subset

/-- info: 'TopComb.RandomGraph.HighCollapses.downwardClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.downwardClosed

/-- info: 'TopComb.RandomGraph.HighCollapses.mem_iff_of_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.mem_iff_of_card_lt

/-- info: 'TopComb.RandomGraph.AgreeAbove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AgreeAbove

/-- info: 'TopComb.RandomGraph.ActiveAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ActiveAgree

/-- info: 'TopComb.RandomGraph.activeAgree_freePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.activeAgree_freePair

/-- info: 'TopComb.RandomGraph.ActiveAgree.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ActiveAgree.erase

/-- info: 'TopComb.RandomGraph.HighCollapses.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.transport

/-- info: 'TopComb.RandomGraph.HighCollapses.transport_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.transport_both

/-- info: 'TopComb.RandomGraph.activeAgree_same_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.activeAgree_same_upper

/-- info: 'TopComb.RandomGraph.free_ridge_disjoint_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.free_ridge_disjoint_step

/-- info: 'TopComb.RandomGraph.commute_free_ridge_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.commute_free_ridge_active

/-- info: 'TopComb.RandomGraph.commute_free_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.commute_free_ridge

/-- info: 'TopComb.RandomGraph.commute_free_ridge_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.commute_free_ridge_exact

/-- info: 'TopComb.RandomGraph.free_ridge_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.free_ridge_survives

/-- info: 'TopComb.RandomGraph.NoFreeRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NoFreeRidge

/-- info: 'TopComb.RandomGraph.commute_free_ridge_of_noFreeRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.commute_free_ridge_of_noFreeRidge

/-- info: 'TopComb.RandomGraph.crosspolytopeFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crosspolytopeFacet

/-- info: 'TopComb.RandomGraph.crosspolytopeFacet_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crosspolytopeFacet_card

/-- info: 'TopComb.RandomGraph.CrosspolytopeTopFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrosspolytopeTopFamily

/-- info: 'TopComb.RandomGraph.CrosspolytopeTopFamily.noFreeRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrosspolytopeTopFamily.noFreeRidge

/-- info: 'TopComb.RandomGraph.CrosspolytopeTopFamily.of_agreeAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrosspolytopeTopFamily.of_agreeAbove

/-- info: 'TopComb.RandomGraph.AlmostHighCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AlmostHighCollapsible

/-- info: 'TopComb.RandomGraph.AlmostHighCollapsible.erase_free_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AlmostHighCollapsible.erase_free_ridge

/-- info: 'TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily

/-- info: 'TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily.toCrosspolytopeTopFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily.toCrosspolytopeTopFamily

/-- info: 'TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily.of_agreeAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.VertexDisjointCrosspolytopeTopFamily.of_agreeAbove

/-- info: 'TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible

/-- info: 'TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible.erase_free_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible.erase_free_ridge

/-- info: 'TopComb.RandomGraph.bundleSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccess

/-- info: 'TopComb.RandomGraph.failedBundles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.failedBundles

/-- info: 'TopComb.RandomGraph.bundleSuccess_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccess_upward

/-- info: 'TopComb.RandomGraph.failedBundles_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.failedBundles_downward

/-- info: 'TopComb.RandomGraph.bundleSuccess_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccess_union

/-- info: 'TopComb.RandomGraph.bundleSuccess_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccess_lattice

/-- info: 'TopComb.RandomGraph.real_bundleSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_bundleSuccess

/-- info: 'TopComb.RandomGraph.real_inter_negative_correlation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_inter_negative_correlation

/-- info: 'TopComb.RandomGraph.real_deferred_bundle_upper_with_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_deferred_bundle_upper_with_forced

/-- info: 'TopComb.RandomGraph.real_deferred_bundle_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_deferred_bundle_upper

/-- info: 'TopComb.RandomGraph.real_deferred_bundle_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_deferred_bundle_lower

/-- info: 'TopComb.RandomGraph.integral_poisson_no_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_poisson_no_success

/-- info: 'TopComb.RandomGraph.peelingStep_eq_poisson_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.peelingStep_eq_poisson_mixture

/-- info: 'TopComb.RandomGraph.poissonPeelingProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonPeelingProb

/-- info: 'TopComb.RandomGraph.poissonPeelingProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonPeelingProb_eq

/-- info: 'TopComb.RandomGraph.poissonPeelingProb_double_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonPeelingProb_double_exponential

/-- info: 'TopComb.RandomGraph.exceptionalNeighborSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exceptionalNeighborSets

/-- info: 'TopComb.RandomGraph.card_exceptionalNeighborSets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_exceptionalNeighborSets_le

/-- info: 'TopComb.RandomGraph.exceptionalFacetRepresentatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exceptionalFacetRepresentatives

/-- info: 'TopComb.RandomGraph.card_exceptionalFacetRepresentatives_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_exceptionalFacetRepresentatives_le

/-- info: 'TopComb.RandomGraph.ActiveAgree.skip_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ActiveAgree.skip_low

/-- info: 'TopComb.RandomGraph.HighCollapses.normalize_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.normalize_transport

/-- info: 'TopComb.RandomGraph.HighCollapses.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.normalize

/-- info: 'TopComb.RandomGraph.RidgePeels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels

/-- info: 'TopComb.RandomGraph.RidgePeels.toHighCollapses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.toHighCollapses

/-- info: 'TopComb.RandomGraph.inducedFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces

/-- info: 'TopComb.RandomGraph.mem_inducedFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_inducedFaces

/-- info: 'TopComb.RandomGraph.inducedFaces_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces_subset

/-- info: 'TopComb.RandomGraph.inducedFaces_downwardClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces_downwardClosed

/-- info: 'TopComb.RandomGraph.inducedFaces_erasePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces_erasePair

/-- info: 'TopComb.RandomGraph.FreePair.inducedFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair.inducedFaces

/-- info: 'TopComb.RandomGraph.activeAgree_skip_outside_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.activeAgree_skip_outside_ridge

/-- info: 'TopComb.RandomGraph.RidgePeels.induced_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.induced_transport

/-- info: 'TopComb.RandomGraph.RidgePeels.induced_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.induced_restrict

/-- info: 'TopComb.RandomGraph.RidgePeels.induced_restrict_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.induced_restrict_exact

/-- info: 'TopComb.RandomGraph.almostVertexDisjointHighCollapsible_of_any_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostVertexDisjointHighCollapsible_of_any_sequence

/-- info: 'TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible.of_activeAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AlmostVertexDisjointHighCollapsible.of_activeAgree

/-- info: 'TopComb.RandomGraph.RidgePeels.preserve_almostVertexDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.preserve_almostVertexDisjoint

/-- info: 'TopComb.RandomGraph.RidgePeels.induced_preserve_almostVertexDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.induced_preserve_almostVertexDisjoint

/-- info: 'TopComb.RandomGraph.RidgePeels.preserve_almostHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.preserve_almostHigh

/-- info: 'TopComb.RandomGraph.RidgePeels.induced_preserve_almostHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.induced_preserve_almostHigh

/-- info: 'TopComb.RandomGraph.componentFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.componentFootprint

/-- info: 'TopComb.RandomGraph.ComponentBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock

/-- info: 'TopComb.RandomGraph.ComponentBlock.footprint_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.footprint_subset

/-- info: 'TopComb.RandomGraph.ComponentBlock.footprints_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.footprints_disjoint

/-- info: 'TopComb.RandomGraph.ComponentAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentAgree

/-- info: 'TopComb.RandomGraph.HighCollapses.transfer_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.transfer_component

/-- info: 'TopComb.RandomGraph.HighCollapses.trans_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.trans_seq

/-- info: 'TopComb.RandomGraph.ComponentBlock.update_crosspolytopeFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.update_crosspolytopeFacet

/-- info: 'TopComb.RandomGraph.ComponentBlock.whole_crosspolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.whole_crosspolytope

/-- info: 'TopComb.RandomGraph.ComponentDone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentDone

/-- info: 'TopComb.RandomGraph.ComponentDone.of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentDone.of_agree

/-- info: 'TopComb.RandomGraph.collapse_component_from_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.collapse_component_from_local

/-- info: 'TopComb.RandomGraph.collapse_finite_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.collapse_finite_components

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_component_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_component_cover

/-- info: 'TopComb.RandomGraph.HighFace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighFace

/-- info: 'TopComb.RandomGraph.strongBlockSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.strongBlockSetoid

/-- info: 'TopComb.RandomGraph.StrongBlockIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.StrongBlockIndex

/-- info: 'TopComb.RandomGraph.strongBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.strongBlock

/-- info: 'TopComb.RandomGraph.strongBlock_componentBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.strongBlock_componentBlock

/-- info: 'TopComb.RandomGraph.strongBlock_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.strongBlock_disjoint

/-- info: 'TopComb.RandomGraph.strongBlock_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.strongBlock_cover

/-- info: 'TopComb.RandomGraph.blockSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.blockSupport

/-- info: 'TopComb.RandomGraph.ComponentBlock.subset_induced_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.subset_induced_support

/-- info: 'TopComb.RandomGraph.ComponentBlock.support_eq_dFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.support_eq_dFaces

/-- info: 'TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_strong_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_strong_components

/-- info: 'TopComb.RandomGraph.real_exists_dense_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_exists_dense_support_le

/-- info: 'TopComb.RandomGraph.whp_no_dense_support_of_scalar_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_no_dense_support_of_scalar_budget
