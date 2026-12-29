module

import TopComb.Probability.RandomGraph.DeferredPoissonCoupling

/-! # Axiom audit of the actual adaptive iid-address coupling and Poisson comparison. -/

#check TopComb.RandomGraph.FiniteCountCDF
/-- info: 'TopComb.RandomGraph.FiniteCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF

#check TopComb.RandomGraph.FiniteCountCDF.exists_cut
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.exists_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.exists_cut

#check TopComb.RandomGraph.FiniteCountCDF.quantile
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile

#check TopComb.RandomGraph.FiniteCountCDF.quantile_one
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_one

#check TopComb.RandomGraph.FiniteCountCDF.quantile_lt_iff
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_lt_iff

#check TopComb.RandomGraph.FiniteCountCDF.cell
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.cell

#check TopComb.RandomGraph.FiniteCountCDF.measurableSet_cell
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.measurableSet_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.measurableSet_cell

#check TopComb.RandomGraph.FiniteCountCDF.quantile_eq_iff_mem_cell
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_eq_iff_mem_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_eq_iff_mem_cell

#check TopComb.RandomGraph.FiniteCountCDF.real_volume_cell
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.real_volume_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.real_volume_cell

#check TopComb.RandomGraph.FiniteCountCDF.quantile_le_of_cdf_le
/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_le_of_cdf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_le_of_cdf_le

#check TopComb.RandomGraph.conditionalCountCDF
/-- info: 'TopComb.RandomGraph.conditionalCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.conditionalCountCDF

#check TopComb.RandomGraph.real_volume_conditional_cell_mul
/-- info: 'TopComb.RandomGraph.real_volume_conditional_cell_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_volume_conditional_cell_mul

#check TopComb.RandomGraph.AdaptiveCountTree
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree

#check TopComb.RandomGraph.AdaptiveCountTree.Path
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.Path' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.Path

#check TopComb.RandomGraph.AdaptiveCountTree.pathFintype
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.pathFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.pathFintype

#check TopComb.RandomGraph.AdaptiveCountTree.actualPath
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.actualPath' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.actualPath

#check TopComb.RandomGraph.AdaptiveCountTree.pathResult
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.pathResult' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.pathResult

#check TopComb.RandomGraph.AdaptiveCountTree.actualEvent
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.actualEvent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.actualEvent

#check TopComb.RandomGraph.AdaptiveCountTree.mem_actualEvent_iff
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.mem_actualEvent_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.mem_actualEvent_iff

#check TopComb.RandomGraph.AdaptiveCountTree.FreshAddresses
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.FreshAddresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.FreshAddresses

#check TopComb.RandomGraph.AdaptiveCountTree.sampledPath
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath

#check TopComb.RandomGraph.AdaptiveCountTree.sampledEvent
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledEvent

#check TopComb.RandomGraph.AdaptiveCountTree.mem_sampledEvent_iff
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.mem_sampledEvent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.mem_sampledEvent_iff

#check TopComb.RandomGraph.AdaptiveCountTree.addressMeasure
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure

#check TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_real_rectangle
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_real_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_real_rectangle

#check TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_insert_rectangle
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_insert_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_insert_rectangle

#check TopComb.RandomGraph.AdaptiveCountTree.sampledEvent_rectangle_and_law
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledEvent_rectangle_and_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledEvent_rectangle_and_law

#check TopComb.RandomGraph.AdaptiveCountTree.sampledPath_law
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_law

#check TopComb.RandomGraph.count_quantile_le_of_tail_bound
/-- info: 'TopComb.RandomGraph.count_quantile_le_of_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.count_quantile_le_of_tail_bound

#check TopComb.RandomGraph.cappedPoissonOutcome
/-- info: 'TopComb.RandomGraph.cappedPoissonOutcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cappedPoissonOutcome

#check TopComb.RandomGraph.poissonCountCDF
/-- info: 'TopComb.RandomGraph.poissonCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonCountCDF

#check TopComb.RandomGraph.poissonCountCDF_eq
/-- info: 'TopComb.RandomGraph.poissonCountCDF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonCountCDF_eq

#check TopComb.RandomGraph.one_sub_poissonCountCDF
/-- info: 'TopComb.RandomGraph.one_sub_poissonCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.one_sub_poissonCountCDF

#check TopComb.RandomGraph.count_quantile_le_poisson_of_tail
/-- info: 'TopComb.RandomGraph.count_quantile_le_poisson_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.count_quantile_le_poisson_of_tail

#check TopComb.RandomGraph.poisson_quantile_cell_law
/-- info: 'TopComb.RandomGraph.poisson_quantile_cell_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_quantile_cell_law

#check TopComb.RandomGraph.poisson_address_joint_law
/-- info: 'TopComb.RandomGraph.poisson_address_joint_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_joint_law

#check TopComb.RandomGraph.real_finite_fiber_sum
/-- info: 'TopComb.RandomGraph.real_finite_fiber_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_finite_fiber_sum

#check TopComb.RandomGraph.poissonAddressMeasure
/-- info: 'TopComb.RandomGraph.poissonAddressMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonAddressMeasure

#check TopComb.RandomGraph.capped_poisson_address_joint_law
/-- info: 'TopComb.RandomGraph.capped_poisson_address_joint_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.capped_poisson_address_joint_law

#check TopComb.RandomGraph.capped_poisson_address_event_law
/-- info: 'TopComb.RandomGraph.capped_poisson_address_event_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.capped_poisson_address_event_law

#check TopComb.RandomGraph.AdaptiveCountTree.PoissonBounded
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.PoissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.PoissonBounded

#check TopComb.RandomGraph.AdaptiveCountTree.PathDominated
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.PathDominated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.PathDominated

#check TopComb.RandomGraph.AdaptiveCountTree.sampledPath_dominated_of_positive_path
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_dominated_of_positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_dominated_of_positive_path

#check TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_positive
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_positive

#check TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_dominated
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_dominated

#check TopComb.RandomGraph.AdaptiveCountTree.sampledPath_event_law
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_event_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_event_law

#check TopComb.RandomGraph.AdaptiveCountTree.real_event_le_poisson_address
/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.real_event_le_poisson_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.real_event_le_poisson_address

