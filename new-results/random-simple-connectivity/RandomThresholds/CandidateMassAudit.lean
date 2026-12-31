import RandomThresholds.CandidateMass

/-! Axiom-regression guards for actual adaptive terminal selection and candidate mass. -/

/-- info: 'RandomThresholds.MergePartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.MergePartition

/-- info: 'RandomThresholds.singletonMergePartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.singletonMergePartition

/-- info: 'RandomThresholds.mergeUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeUnion

/-- info: 'RandomThresholds.mergedBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergedBlocks

/-- info: 'RandomThresholds.mergeUnion_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeUnion_nonempty

/-- info: 'RandomThresholds.mergeUnion_disjoint_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeUnion_disjoint_remaining

/-- info: 'RandomThresholds.mergePartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergePartition

/-- info: 'RandomThresholds.mergeUnion_not_mem_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeUnion_not_mem_remaining

/-- info: 'RandomThresholds.mergePartition_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergePartition_card

/-- info: 'RandomThresholds.mergePartition_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergePartition_decreases

/-- info: 'RandomThresholds.MergerCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.MergerCandidate

/-- info: 'RandomThresholds.MergerCandidate.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.MergerCandidate.nonempty

/-- info: 'RandomThresholds.PartitionCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.PartitionCertified

/-- info: 'RandomThresholds.PartitionSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.PartitionSmall

/-- info: 'RandomThresholds.PartitionTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.PartitionTerminal

/-- info: 'RandomThresholds.singletonPartition_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.singletonPartition_certified

/-- info: 'RandomThresholds.singletonPartition_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.singletonPartition_small

/-- info: 'RandomThresholds.mergePartition_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergePartition_certified

/-- info: 'RandomThresholds.mergePartition_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergePartition_small

/-- info: 'RandomThresholds.terminal_small_from_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.terminal_small_from_partition

/-- info: 'RandomThresholds.terminal_small_partition_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.terminal_small_partition_exists

/-- info: 'RandomThresholds.smallCandidateSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.smallCandidateSets

/-- info: 'RandomThresholds.partitionExceptionalLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.partitionExceptionalLabels

/-- info: 'RandomThresholds.partitionExceptionalLabels_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.partitionExceptionalLabels_subset

/-- info: 'RandomThresholds.terminal_partition_with_exceptional_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.terminal_partition_with_exceptional_budget

/-- info: 'RandomThresholds.all_small_candidates_covered_by_test_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.all_small_candidates_covered_by_test_family

/-- info: 'RandomThresholds.realizedCandidateLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.realizedCandidateLabels

/-- info: 'RandomThresholds.candidateLabelEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.candidateLabelEvent

/-- info: 'RandomThresholds.mem_realizedCandidateLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mem_realizedCandidateLabels

/-- info: 'RandomThresholds.realizedCandidateLabels_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.realizedCandidateLabels_count

/-- info: 'RandomThresholds.realized_candidate_labels_fraction_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.realized_candidate_labels_fraction_vanish

/-- info: 'RandomThresholds.terminal_merger_whp_from_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.terminal_merger_whp_from_certificates

/-- info: 'RandomThresholds.rootCandidateWeight_sum_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootCandidateWeight_sum_variable

/-- info: 'RandomThresholds.taggedCandidateFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.taggedCandidateFamily

/-- info: 'RandomThresholds.taggedCandidateFamily_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.taggedCandidateFamily_sum

/-- info: 'RandomThresholds.shifted_weighted_geometric_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.shifted_weighted_geometric_bound

/-- info: 'RandomThresholds.strict_merger_weight_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.strict_merger_weight_count

/-- info: 'RandomThresholds.strict_merger_weight_count_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.strict_merger_weight_count_dep

/-- info: 'RandomThresholds.tagged_candidate_mass_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.tagged_candidate_mass_vanish

/-- info: 'RandomThresholds.tagged_candidate_mass_vanish_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.tagged_candidate_mass_vanish_general
