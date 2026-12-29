module

import TopComb.Probability.RandomGraph.DeferredRegularPoissonTree

/-! # Axiom audit of the actual finite regular Poisson tree probability. -/

#check TopComb.RandomGraph.poisson_address_curry_map
/-- info: 'TopComb.RandomGraph.poisson_address_curry_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_curry_map

#check TopComb.RandomGraph.poisson_address_block_rectangle
/-- info: 'TopComb.RandomGraph.poisson_address_block_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_block_rectangle

#check TopComb.RandomGraph.poisson_address_option_map
/-- info: 'TopComb.RandomGraph.poisson_address_option_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_option_map

#check TopComb.RandomGraph.RegularPoissonAddress
/-- info: 'TopComb.RandomGraph.RegularPoissonAddress' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RegularPoissonAddress

#check TopComb.RandomGraph.regularPoissonAddressFintype
/-- info: 'TopComb.RandomGraph.regularPoissonAddressFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonAddressFintype

#check TopComb.RandomGraph.regularPoissonSurvives
/-- info: 'TopComb.RandomGraph.regularPoissonSurvives' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonSurvives

#check TopComb.RandomGraph.regularPoissonSurvives_mono
/-- info: 'TopComb.RandomGraph.regularPoissonSurvives_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonSurvives_mono

#check TopComb.RandomGraph.regularPoissonProb
/-- info: 'TopComb.RandomGraph.regularPoissonProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb

#check TopComb.RandomGraph.regularPoissonProb_nonneg
/-- info: 'TopComb.RandomGraph.regularPoissonProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_nonneg

#check TopComb.RandomGraph.regularPoissonProb_le_one
/-- info: 'TopComb.RandomGraph.regularPoissonProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_le_one

#check TopComb.RandomGraph.regularPoissonProb_zero
/-- info: 'TopComb.RandomGraph.regularPoissonProb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_zero

#check TopComb.RandomGraph.real_regular_group_success
/-- info: 'TopComb.RandomGraph.real_regular_group_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_group_success

#check TopComb.RandomGraph.regularFailureAtCount
/-- info: 'TopComb.RandomGraph.regularFailureAtCount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularFailureAtCount

#check TopComb.RandomGraph.card_eligible_groups
/-- info: 'TopComb.RandomGraph.card_eligible_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_eligible_groups

#check TopComb.RandomGraph.real_regular_failure_at_count
/-- info: 'TopComb.RandomGraph.real_regular_failure_at_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_failure_at_count

#check TopComb.RandomGraph.uncapped_failure_weight_le
/-- info: 'TopComb.RandomGraph.uncapped_failure_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.uncapped_failure_weight_le

#check TopComb.RandomGraph.regularPoissonProb_succ_le
/-- info: 'TopComb.RandomGraph.regularPoissonProb_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_succ_le

#check TopComb.RandomGraph.regularPoissonProb_le_peeling
/-- info: 'TopComb.RandomGraph.regularPoissonProb_le_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_le_peeling

#check TopComb.RandomGraph.poisson_address_restrict_map
/-- info: 'TopComb.RandomGraph.poisson_address_restrict_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_restrict_map

#check TopComb.RandomGraph.real_regular_survival_subarray
/-- info: 'TopComb.RandomGraph.real_regular_survival_subarray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_survival_subarray

#check TopComb.RandomGraph.regularChildEmbedding
/-- info: 'TopComb.RandomGraph.regularChildEmbedding' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularChildEmbedding

#check TopComb.RandomGraph.real_any_regular_survival_le
/-- info: 'TopComb.RandomGraph.real_any_regular_survival_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_any_regular_survival_le

#check TopComb.RandomGraph.real_any_regular_survival_double_exponential
/-- info: 'TopComb.RandomGraph.real_any_regular_survival_double_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_any_regular_survival_double_exponential

#check TopComb.RandomGraph.card_regularPoissonAddress_zero
/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_zero

#check TopComb.RandomGraph.card_regularPoissonAddress_succ
/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_succ

#check TopComb.RandomGraph.card_regularPoissonAddress_le
/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_le

#check TopComb.RandomGraph.regularDescendantEmbedding
/-- info: 'TopComb.RandomGraph.regularDescendantEmbedding' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularDescendantEmbedding

#check TopComb.RandomGraph.AdaptiveCountTree.real_event_le_regular_poisson_peeling
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.real_event_le_regular_poisson_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.real_event_le_regular_poisson_peeling

