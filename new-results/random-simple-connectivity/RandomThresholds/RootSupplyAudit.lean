import RandomThresholds.SquareRobustness
import RandomThresholds.LMRootSupply

/-! Axiom-regression guards for robust root supplies and original graph tails. -/

/-- info: 'RandomThresholds.graph_block_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.graph_block_tail

/-- info: 'RandomThresholds.binomial_term_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.binomial_term_exp_bound

/-- info: 'RandomThresholds.binomial_term_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.binomial_term_tail

/-- info: 'RandomThresholds.graph_block_upper_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.graph_block_upper_tail

/-- info: 'RandomThresholds.neighborLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.neighborLabels

/-- info: 'RandomThresholds.commonNeighborLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.commonNeighborLabels

/-- info: 'RandomThresholds.mem_neighborLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mem_neighborLabels

/-- info: 'RandomThresholds.mem_commonNeighborLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mem_commonNeighborLabels

/-- info: 'RandomThresholds.graph_degree_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.graph_degree_tail

/-- info: 'RandomThresholds.graph_codegree_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.graph_codegree_tail

/-- info: 'RandomThresholds.degreeCodegreeGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.degreeCodegreeGood

/-- info: 'RandomThresholds.degreeCodegreeGood_failure_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.degreeCodegreeGood_failure_bound

/-- info: 'RandomThresholds.scaled_flag_np_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.scaled_flag_np_sq

/-- info: 'RandomThresholds.degreeCodegreeGood_whp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.degreeCodegreeGood_whp

/-- info: 'RandomThresholds.squareCopies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopies

/-- info: 'RandomThresholds.squareCopies_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopies_card

/-- info: 'RandomThresholds.squarePattern_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squarePattern_arrangement

/-- info: 'RandomThresholds.squareCopy_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopy_arrangement

/-- info: 'RandomThresholds.incidentTriples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidentTriples

/-- info: 'RandomThresholds.squareCopies_incidence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopies_incidence_bound

/-- info: 'RandomThresholds.squareCopiesHit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopiesHit

/-- info: 'RandomThresholds.squareCopiesHit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopiesHit_bound

/-- info: 'RandomThresholds.squareCopiesHit_good_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.squareCopiesHit_good_bound

/-- info: 'RandomThresholds.robust_square_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.robust_square_exists

/-- info: 'RandomThresholds.whp_robust_square_supply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.whp_robust_square_supply

/-- info: 'RandomThresholds.robust_square_exists_avoiding_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.robust_square_exists_avoiding_bad

/-- info: 'RandomThresholds.whp_robust_square_supply_avoiding_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.whp_robust_square_supply_avoiding_bad

/-- info: 'RandomThresholds.triangleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.triangleRoots

/-- info: 'RandomThresholds.presentTriangleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.presentTriangleRoots

/-- info: 'RandomThresholds.triangleRoots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.triangleRoots_card

/-- info: 'RandomThresholds.lm_present_root_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_present_root_probability

/-- info: 'RandomThresholds.presentTriangleRoots_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.presentTriangleRoots_count_eq

/-- info: 'RandomThresholds.lm_present_count_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_present_count_expectation

/-- info: 'RandomThresholds.lm_present_count_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_present_count_tail

/-- info: 'RandomThresholds.lm_present_count_failure_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_present_count_failure_vanish

/-- info: 'RandomThresholds.triangleRootsHit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.triangleRootsHit

/-- info: 'RandomThresholds.triangleRoots_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.triangleRoots_incidence

/-- info: 'RandomThresholds.triangleRootsHit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.triangleRootsHit_bound

/-- info: 'RandomThresholds.robust_absent_triangle_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.robust_absent_triangle_exists

/-- info: 'RandomThresholds.lm_robust_absent_triangle_supply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_robust_absent_triangle_supply
