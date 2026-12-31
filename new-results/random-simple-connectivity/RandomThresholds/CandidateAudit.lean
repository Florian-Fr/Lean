import RandomThresholds.SquareConcentration

/-! Axiom-regression guards for actual certificate and square-count modules. -/

/-- info: 'RandomThresholds.TestedCandidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.TestedCandidate

/-- info: 'RandomThresholds.TestedCandidate.Internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.TestedCandidate.Internal

/-- info: 'RandomThresholds.candidate_tests_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.candidate_tests_disjoint

/-- info: 'RandomThresholds.laminar_crossing_tests_pairwiseDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.laminar_crossing_tests_pairwiseDisjoint

/-- info: 'RandomThresholds.real_laminar_hierarchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.real_laminar_hierarchy

/-- info: 'RandomThresholds.mergeCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeCandidate

/-- info: 'RandomThresholds.mergeCandidate_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeCandidate_internal

/-- info: 'RandomThresholds.mergeCandidate_label_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeCandidate_label_card

/-- info: 'RandomThresholds.mergeCandidate_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeCandidate_probability

/-- info: 'RandomThresholds.weighted_valid_tuple_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.weighted_valid_tuple_sum_le

/-- info: 'RandomThresholds.actual_merged_family_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.actual_merged_family_first_moment

/-- info: 'RandomThresholds.actual_merged_family_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.actual_merged_family_union_bound

/-- info: 'RandomThresholds.rootCandidateWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootCandidateWeight

/-- info: 'RandomThresholds.rootCandidateWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootCandidateWeight_sum

/-- info: 'RandomThresholds.root_candidate_event_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.root_candidate_event_bound

/-- info: 'RandomThresholds.rootEventCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootEventCount

/-- info: 'RandomThresholds.rootEventCount_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootEventCount_nonneg

/-- info: 'RandomThresholds.rootEventCount_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.rootEventCount_markov

/-- info: 'RandomThresholds.root_candidate_fraction_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.root_candidate_fraction_vanish

/-- info: 'RandomThresholds.hierarchy_arity_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.hierarchy_arity_deficit

/-- info: 'RandomThresholds.lm_triangle_support_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_triangle_support_nonempty

/-- info: 'RandomThresholds.sym2_support_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.sym2_support_nonempty

/-- info: 'RandomThresholds.lm_laminar_hierarchy_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_laminar_hierarchy_probability

/-- info: 'RandomThresholds.flag_laminar_hierarchy_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_laminar_hierarchy_probability

/-- info: 'RandomThresholds.squarePattern' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.squarePattern

/-- info: 'RandomThresholds.squareEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareEdges

/-- info: 'RandomThresholds.squareEdges_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareEdges_card

/-- info: 'RandomThresholds.squarePattern_edge_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squarePattern_edge_card

/-- info: 'RandomThresholds.squarePattern_nonedge_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squarePattern_nonedge_card

/-- info: 'RandomThresholds.squarePattern_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squarePattern_balance

/-- info: 'RandomThresholds.squareCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCount

/-- info: 'RandomThresholds.squareCount_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCount_expectation

/-- info: 'RandomThresholds.square_overlap_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.square_overlap_probability

/-- info: 'RandomThresholds.squareCount_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCount_variance_le

/-- info: 'RandomThresholds.square_overlap_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.square_overlap_sum_le

/-- info: 'RandomThresholds.squareCount_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCount_lower_tail

/-- info: 'RandomThresholds.scaled_flag_np_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.scaled_flag_np_atTop

/-- info: 'RandomThresholds.whp_squareCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.whp_squareCount_lower
