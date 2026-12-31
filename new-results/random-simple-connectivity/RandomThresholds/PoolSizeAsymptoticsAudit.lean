import RandomThresholds.PoolSizeAsymptotics

set_option autoImplicit false
set_option warningAsError true

/-- info: 'RandomThresholds.poleScale' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.poleScale

/-- info: 'RandomThresholds.poleRate_mul_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poleRate_mul_scale

/-- info: 'RandomThresholds.poleRate_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poleRate_upper

/-- info: 'RandomThresholds.poolTolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poolTolerance

/-- info: 'RandomThresholds.poolTolerance_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poolTolerance_tendsto

/-- info: 'RandomThresholds.poleMean_scaled_bias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poleMean_scaled_bias

/-- info: 'RandomThresholds.poleScaled_failure_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poleScaled_failure_bound

/-- info: 'RandomThresholds.goodPoleSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.goodPoleSizes

/-- info: 'RandomThresholds.poolFailureUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poolFailureUpper

/-- info: 'RandomThresholds.poolFailureUpper_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.poolFailureUpper_tendsto

/-- info: 'RandomThresholds.goodPoleSizes_failure_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.goodPoleSizes_failure_eventually

