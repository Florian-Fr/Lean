import TopComb.Probability.RandomGraph.DeferredGraphHistory
import TopComb.Probability.RandomGraph.DeferredCliqueBreadth
import TopComb.Probability.RandomGraph.DeferredQueryProgram
import TopComb.Probability.RandomGraph.DeferredProgramHitBound
import TopComb.Probability.RandomGraph.DeferredCliqueOracle
import TopComb.Probability.RandomGraph.DeferredBatchDomination
import TopComb.Probability.RandomGraph.DeferredOracleEvidence
import TopComb.Probability.RandomGraph.DeferredArrivalRanks
import TopComb.Probability.RandomGraph.DeferredOrdinaryChildren
import TopComb.Probability.RandomGraph.DeferredArrivalBudget
import TopComb.Probability.RandomGraph.DeferredProgramPruning
import TopComb.Probability.RandomGraph.DeferredOracleFreshness
import TopComb.Probability.RandomGraph.DeferredOracleCap
import TopComb.Probability.RandomGraph.DeferredOracleGrowth
import TopComb.Probability.RandomGraph.NewmanGraphAssembly
import TopComb.Probability.RandomGraph.DeferredBundlePaths
import TopComb.Probability.RandomGraph.NewmanOracleProbability
import TopComb.Probability.RandomGraph.DeferredBlockCoupling
import TopComb.Probability.RandomGraph.DeferredAddressedOracle
import TopComb.Probability.RandomGraph.DeferredAddressedSchedule

/-! Exact standard-axiom guards for the actual deferred graph exploration and deterministic assembly. -/

/-- info: 'TopComb.RandomGraph.DeferredEvidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event

/-- info: 'TopComb.RandomGraph.DeferredEvidence.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.record

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event_record_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event_record_true

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event_record_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event_record_false

/-- info: 'TopComb.RandomGraph.BundlePolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundlePolicy

/-- info: 'TopComb.RandomGraph.bundleTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleTrace

/-- info: 'TopComb.RandomGraph.decodeEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence

/-- info: 'TopComb.RandomGraph.length_bundleTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.length_bundleTrace

/-- info: 'TopComb.RandomGraph.mem_decodeEvidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_decodeEvidence_iff

/-- info: 'TopComb.RandomGraph.decodeEvidence_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence_event

/-- info: 'TopComb.RandomGraph.DeferredEvidence.loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.loopless

/-- info: 'TopComb.RandomGraph.DeferredEvidence.loopless_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.loopless_record

/-- info: 'TopComb.RandomGraph.decodeEvidence_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence_loopless

/-- info: 'TopComb.RandomGraph.real_next_bundle_given_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_next_bundle_given_trace_le

/-- info: 'TopComb.RandomGraph.ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle

/-- info: 'TopComb.RandomGraph.mem_bundleSuccess_ridgeBundle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_bundleSuccess_ridgeBundle_iff

/-- info: 'TopComb.RandomGraph.card_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_ridgeBundle

/-- info: 'TopComb.RandomGraph.ridgeBundle_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle_loopless

/-- info: 'TopComb.RandomGraph.ridgeArrivals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals

/-- info: 'TopComb.RandomGraph.mem_ridgeArrivals_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_ridgeArrivals_iff

/-- info: 'TopComb.RandomGraph.ridgeArrivals_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals_disjoint

/-- info: 'TopComb.RandomGraph.CliqueBreadthState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.initial

/-- info: 'TopComb.RandomGraph.discoveredFacets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredFacets

/-- info: 'TopComb.RandomGraph.mem_discoveredFacets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_discoveredFacets_iff

/-- info: 'TopComb.RandomGraph.discoveredRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges

/-- info: 'TopComb.RandomGraph.discoveredRidges_subset_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_subset_arrived

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.tested_subset_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.tested_subset_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.card_arrived_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.card_arrived_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_initial

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.clique_subset_arrived_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.clique_subset_arrived_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.tested_subset_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.tested_subset_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.mem_tested_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.mem_tested_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.pending

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.mem_tested_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.mem_tested_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_round_of_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_round_of_adjacent

/-- info: 'TopComb.RandomGraph.runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueBreadth

/-- info: 'TopComb.RandomGraph.runCliqueBreadth_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueBreadth_covered

/-- info: 'TopComb.RandomGraph.cliqueReachWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_subset_runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_subset_runCliqueBreadth

/-- info: 'TopComb.RandomGraph.DeferredRequest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredRequest

/-- info: 'TopComb.RandomGraph.BundleProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram

/-- info: 'TopComb.RandomGraph.BundleProgram.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.bind

/-- info: 'TopComb.RandomGraph.BundleProgram.query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.query

/-- info: 'TopComb.RandomGraph.BundleProgram.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval

/-- info: 'TopComb.RandomGraph.BundleProgram.hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript

/-- info: 'TopComb.RandomGraph.BundleProgram.eval_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.eval_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval_query

/-- info: 'TopComb.RandomGraph.BundleProgram.hits_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript

/-- info: 'TopComb.RandomGraph.BundleProgram.mem_recordTranscript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.mem_recordTranscript_iff

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript_eq_of_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript_eq_of_answers

/-- info: 'TopComb.RandomGraph.BundleProgram.answers_of_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.answers_of_transcript

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_event_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_event_actual

/-- info: 'TopComb.RandomGraph.BundleProgram.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.Admissible

/-- info: 'TopComb.RandomGraph.DeferredEvidence.real_record_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.real_record_add

/-- info: 'TopComb.RandomGraph.BundleProgram.real_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.real_marked_hits_le

/-- info: 'TopComb.RandomGraph.candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.candidateBatch

/-- info: 'TopComb.RandomGraph.eval_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_candidateBatch

/-- info: 'TopComb.RandomGraph.eval_candidateBatch_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_candidateBatch_outside

/-- info: 'TopComb.RandomGraph.knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal

/-- info: 'TopComb.RandomGraph.mem_knownInternal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_knownInternal_iff

/-- info: 'TopComb.RandomGraph.singletonBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.singletonBatch

/-- info: 'TopComb.RandomGraph.eval_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_singletonBatch

/-- info: 'TopComb.RandomGraph.introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.introduceCandidates

/-- info: 'TopComb.RandomGraph.knownInternal_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_insert

/-- info: 'TopComb.RandomGraph.eval_introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_introduceCandidates

/-- info: 'TopComb.RandomGraph.CliqueOracleState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState

/-- info: 'TopComb.RandomGraph.CliqueOracleState.ofActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.ofActual

/-- info: 'TopComb.RandomGraph.discoveredFacets_knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredFacets_knownInternal

/-- info: 'TopComb.RandomGraph.discoveredRidges_knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_knownInternal

/-- info: 'TopComb.RandomGraph.CliqueOracleState.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.test

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_test

/-- info: 'TopComb.RandomGraph.CliqueOracleState.testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.testList

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_testList

/-- info: 'TopComb.RandomGraph.CliqueOracleState.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.round

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_round

/-- info: 'TopComb.RandomGraph.rootEdgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet

/-- info: 'TopComb.RandomGraph.knownInternal_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_root

/-- info: 'TopComb.RandomGraph.runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueOracle

/-- info: 'TopComb.RandomGraph.eval_runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_runCliqueOracle

/-- info: 'TopComb.RandomGraph.bernoulliTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail

/-- info: 'TopComb.RandomGraph.bernoulliTail_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_nonneg

/-- info: 'TopComb.RandomGraph.bernoulliTail_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_le_one

/-- info: 'TopComb.RandomGraph.bernoulliTail_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_succ_le

/-- info: 'TopComb.RandomGraph.bundleSuccessCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccessCount

/-- info: 'TopComb.RandomGraph.real_bundleSuccessCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_bundleSuccessCount_le

/-- info: 'TopComb.RandomGraph.poissonTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail

/-- info: 'TopComb.RandomGraph.poissonTail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_zero

/-- info: 'TopComb.RandomGraph.poissonTail_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_succ_le

/-- info: 'TopComb.RandomGraph.poissonTail_add_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_add_lower

/-- info: 'TopComb.RandomGraph.bernoulliTail_le_poissonTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_le_poissonTail

/-- info: 'TopComb.RandomGraph.ridgeBundle_disjoint_of_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle_disjoint_of_outside

/-- info: 'TopComb.RandomGraph.rootEdgeSet_disjoint_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_disjoint_ridgeBundle

/-- info: 'TopComb.RandomGraph.bundleSuccessCount_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccessCount_ridgeBundle

/-- info: 'TopComb.RandomGraph.real_ridgeArrivals_le_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_ridgeArrivals_le_poisson

/-- info: 'TopComb.RandomGraph.BundleProgram.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced

/-- info: 'TopComb.RandomGraph.BundleProgram.forced_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_present

/-- info: 'TopComb.RandomGraph.BundleProgram.forced_subset_edgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced_subset_edgeSet

/-- info: 'TopComb.RandomGraph.forced_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.forced_candidateBatch

/-- info: 'TopComb.RandomGraph.forced_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.forced_singletonBatch

/-- info: 'TopComb.RandomGraph.eval_introduceCandidates_eq_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_introduceCandidates_eq_forced

/-- info: 'TopComb.RandomGraph.recordTranscript_test_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.recordTranscript_test_present

/-- info: 'TopComb.RandomGraph.ArrivalRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks

/-- info: 'TopComb.RandomGraph.ArrivalRanks.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.initial

/-- info: 'TopComb.RandomGraph.ArrivalRanks.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.insert

/-- info: 'TopComb.RandomGraph.clique_insert_of_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.clique_insert_of_candidate

/-- info: 'TopComb.RandomGraph.ArrivalRanks.test_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.test_exists

/-- info: 'TopComb.RandomGraph.discoveredRidges_card_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_card_clique

/-- info: 'TopComb.RandomGraph.ArrivalRanks.testList_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.testList_exists

/-- info: 'TopComb.RandomGraph.arrivalRanks_runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalRanks_runCliqueBreadth

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinary

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_mem

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_not_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_not_root

/-- info: 'TopComb.RandomGraph.ArrivalRanks.val_eq_insert_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.val_eq_insert_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.rank_latest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.rank_latest_pos

/-- info: 'TopComb.RandomGraph.ArrivalRanks.mem_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.mem_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.rank_le_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.rank_le_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_eq_of_rank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_eq_of_rank_eq

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_not_mem_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_not_mem_parent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parentEnum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parentEnum

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualParent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_incident

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_mem_actualCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_mem_actualCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualParent_eq_created_of_incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualParent_eq_created_of_incident

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryParent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.hasOrdinaryChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.hasOrdinaryChildren

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parent_subset_olderNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parent_subset_olderNeighbors

/-- info: 'TopComb.RandomGraph.ArrivalRanks.marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.marks

/-- info: 'TopComb.RandomGraph.ArrivalRanks.mem_marks_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.mem_marks_representative

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_marks_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_marks_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryOffMarks_of_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryOffMarks_of_arrived

/-- info: 'TopComb.RandomGraph.hits_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hits_candidateBatch

/-- info: 'TopComb.RandomGraph.hits_singletonBatch_eq_card_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hits_singletonBatch_eq_card_filter

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_cast

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_initial

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_new

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_old

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_insert

/-- info: 'TopComb.RandomGraph.ArrivalRanks.introduce_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.introduce_exists

/-- info: 'TopComb.RandomGraph.ArrivalRanks.test_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.test_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRanks.testList_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.testList_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRanks.runCliqueBreadth_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.runCliqueBreadth_exists_hits

/-- info: 'TopComb.RandomGraph.BundleProgram.RequestValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.RequestValid

/-- info: 'TopComb.RandomGraph.BundleProgram.TraceValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.TraceValid

/-- info: 'TopComb.RandomGraph.BundleProgram.markedTests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.markedTests

/-- info: 'TopComb.RandomGraph.BundleProgram.markedTests_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.markedTests_append

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_append

/-- info: 'TopComb.RandomGraph.BundleProgram.traceValid_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.traceValid_append

/-- info: 'TopComb.RandomGraph.BundleProgram.prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.prune

/-- info: 'TopComb.RandomGraph.BundleProgram.admissible_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.admissible_prune

/-- info: 'TopComb.RandomGraph.BundleProgram.hits_prune_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits_prune_eq

/-- info: 'TopComb.RandomGraph.BundleProgram.real_valid_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.real_valid_marked_hits_le

/-- info: 'TopComb.RandomGraph.BundleProgram.traceValid_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.traceValid_bind

/-- info: 'TopComb.RandomGraph.rootEdgeSet_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_mem_iff

/-- info: 'TopComb.RandomGraph.rootEdgeSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_mono

/-- info: 'TopComb.RandomGraph.knownInternal_subset_rootEdgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_subset_rootEdgeSet

/-- info: 'TopComb.RandomGraph.traceValid_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_candidateBatch

/-- info: 'TopComb.RandomGraph.traceValid_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_singletonBatch

/-- info: 'TopComb.RandomGraph.PartialPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive

/-- info: 'TopComb.RandomGraph.PartialPositive.singleton_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive.singleton_fresh

/-- info: 'TopComb.RandomGraph.PartialPositive.after_singletons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive.after_singletons

/-- info: 'TopComb.RandomGraph.traceValid_introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_introduceCandidates

/-- info: 'TopComb.RandomGraph.traceValid_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_test

/-- info: 'TopComb.RandomGraph.traceValid_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_testList

/-- info: 'TopComb.RandomGraph.traceValid_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_round

/-- info: 'TopComb.RandomGraph.rootEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEvidence

/-- info: 'TopComb.RandomGraph.rootEvidence_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEvidence_loopless

/-- info: 'TopComb.RandomGraph.mem_rootEvidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_rootEvidence_iff

/-- info: 'TopComb.RandomGraph.traceValid_runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_runCliqueOracle

/-- info: 'TopComb.RandomGraph.markedTests_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_candidateBatch

/-- info: 'TopComb.RandomGraph.markedTests_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_singletonBatch

/-- info: 'TopComb.RandomGraph.markedTests_introduceCandidates_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_introduceCandidates_le

/-- info: 'TopComb.RandomGraph.markedTests_test_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_test_le

/-- info: 'TopComb.RandomGraph.markedTests_testList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_testList_le

/-- info: 'TopComb.RandomGraph.markedTests_round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_round_le

/-- info: 'TopComb.RandomGraph.markedTests_runCliqueOracle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_runCliqueOracle_le

/-- info: 'TopComb.RandomGraph.real_root_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_root_marked_hits_le

/-- info: 'TopComb.RandomGraph.CofaceCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CofaceCap

/-- info: 'TopComb.RandomGraph.ridgeArrivals_subset_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals_subset_all

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.card_arrived_testList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.card_arrived_testList_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_discoveredFacets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_discoveredFacets_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_discoveredRidges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_discoveredRidges_le

/-- info: 'TopComb.RandomGraph.card_arrived_round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_arrived_round_le

/-- info: 'TopComb.RandomGraph.oracleGrowth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleGrowth

/-- info: 'TopComb.RandomGraph.oracleGrowth_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleGrowth_mono

/-- info: 'TopComb.RandomGraph.card_arrived_run_le_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_arrived_run_le_growth

/-- info: 'TopComb.RandomGraph.exists_first_bad_round_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_first_bad_round_bounded

/-- info: 'TopComb.RandomGraph.rootFallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootFallback

/-- info: 'TopComb.RandomGraph.NoDeepOrdinaryBush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NoDeepOrdinaryBush

/-- info: 'TopComb.RandomGraph.terminal_dualSupport_subset_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.terminal_dualSupport_subset_arrived

/-- info: 'TopComb.RandomGraph.graph_almostHighCollapsible_of_exploration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_almostHighCollapsible_of_exploration

/-- info: 'TopComb.RandomGraph.BundleProgram.Path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.Path

/-- info: 'TopComb.RandomGraph.BundleProgram.pathFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathFintype

/-- info: 'TopComb.RandomGraph.BundleProgram.actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.pathResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathResult

/-- info: 'TopComb.RandomGraph.BundleProgram.pathTranscript' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathTranscript

/-- info: 'TopComb.RandomGraph.BundleProgram.pathResult_actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathResult_actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.pathTranscript_actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathTranscript_actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_path_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_path_event

/-- info: 'TopComb.RandomGraph.BundleProgram.pathNonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathNonempty

/-- info: 'TopComb.RandomGraph.BundleProgram.pathIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathIndex

/-- info: 'TopComb.RandomGraph.BundleProgram.pathEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathEquiv

/-- info: 'TopComb.RandomGraph.BundleProgram.observePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observePath

/-- info: 'TopComb.RandomGraph.BundleProgram.observePath_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observePath_eq_iff

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_observe_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_observe_event

/-- info: 'TopComb.RandomGraph.BundleProgram.observeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeCount

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock_event

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock_event_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock_event_empty

/-- info: 'TopComb.RandomGraph.poissonTail_mono_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_mono_rate

/-- info: 'TopComb.RandomGraph.poissonTail_le_exp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_le_exp_two

/-- info: 'TopComb.RandomGraph.real_not_cofaceCap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_cofaceCap_le

/-- info: 'TopComb.RandomGraph.real_cofaceCap_bad_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_cofaceCap_bad_hits_le

/-- info: 'TopComb.RandomGraph.checkedBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock

/-- info: 'TopComb.RandomGraph.checkedBlock_poissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock_poissonBounded

/-- info: 'TopComb.RandomGraph.checkedBlock_freshAddresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock_freshAddresses

/-- info: 'TopComb.RandomGraph.AddressedRidgeRecord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeRecord

/-- info: 'TopComb.RandomGraph.AddressedRidgeState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState

/-- info: 'TopComb.RandomGraph.AddressedRidgePolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgePolicy

/-- info: 'TopComb.RandomGraph.ridgeResultCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount

/-- info: 'TopComb.RandomGraph.ridgeResultCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount_le

/-- info: 'TopComb.RandomGraph.ridgeResultCount_eval_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount_eval_test

/-- info: 'TopComb.RandomGraph.AddressedRidgeState.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState.valid

/-- info: 'TopComb.RandomGraph.AddressedRidgeState.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState.after

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree_fresh

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree_poissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree_poissonBounded

/-- info: 'TopComb.RandomGraph.runAddressedRidgeActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeActual

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.eval

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.eval_eq_pathResult' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.eval_eq_pathResult

/-- info: 'TopComb.RandomGraph.pathResult_runAddressedRidgeTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pathResult_runAddressedRidgeTree

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.evalDominated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.evalDominated

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.evalDominated_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.evalDominated_iff

/-- info: 'TopComb.RandomGraph.actual_log_count_le_of_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actual_log_count_le_of_dominated

/-- info: 'TopComb.RandomGraph.RidgeAddressScheme' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeAddressScheme

/-- info: 'TopComb.RandomGraph.AddressedBreadthData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData

/-- info: 'TopComb.RandomGraph.addressedPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedPending

/-- info: 'TopComb.RandomGraph.AddressedBreadthData.nextPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData.nextPending

/-- info: 'TopComb.RandomGraph.AddressedBreadthData.nextRemaining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData.nextRemaining

/-- info: 'TopComb.RandomGraph.addressedBreadthPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadthPolicy

/-- info: 'TopComb.RandomGraph.addressedBreadthInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadthInitial

/-- info: 'TopComb.RandomGraph.addressedPending_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedPending_actual

/-- info: 'TopComb.RandomGraph.addressedBreadth_choose_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadth_choose_cons

/-- info: 'TopComb.RandomGraph.addressedBreadth_after_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadth_after_actual

/-- info: 'TopComb.RandomGraph.addressedRidge_valid_of_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedRidge_valid_of_actual
