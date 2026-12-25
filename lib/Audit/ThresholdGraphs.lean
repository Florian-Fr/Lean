import TopComb.Combinatorics.ThresholdGraph

/-!
# Threshold graphs: statement and axiom audit

Results of V. Chvátal and P. L. Hammer, *Aggregation of inequalities in integer programming* (1977),
and graphs without triangles and with small independence number.
-/

#check TopComb.IsThresholdGraph
#check TopComb.NoAlternatingCycle
#check TopComb.packingGraph
#check TopComb.HasThresholdCover
#check TopComb.thresholdDim
#check TopComb.conflictGraph
#check TopComb.mycielskian
#check TopComb.HasFractionalWeights

#check TopComb.isThresholdGraph_tfae
#check TopComb.isThresholdGraph_iff_forbidden
#check TopComb.isThresholdGraph_iff_exists_inequality
#check TopComb.exists_inequality_iff_isThresholdGraph
#check TopComb.hasThresholdCover_iff_exists_inequalities
#check TopComb.thresholdDim_le_iff
#check TopComb.thresholdDim_le_one_iff
#check TopComb.thresholdDim_add_indepNum_le
#check TopComb.thresholdDim_add_indepNum_eq
#check TopComb.exists_lt_thresholdDim
#check TopComb.HasThresholdCover.colorable_conflictGraph
#check TopComb.chromaticNumber_conflictGraph_le
#check TopComb.HasFractionalWeights.mycielskian
#check TopComb.exists_cliqueFree_three_indepNum_lt

/-- info: 'TopComb.isThresholdGraph_tfae' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isThresholdGraph_tfae

/-- info: 'TopComb.isThresholdGraph_iff_forbidden' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isThresholdGraph_iff_forbidden

/-- info: 'TopComb.isThresholdGraph_iff_exists_inequality' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isThresholdGraph_iff_exists_inequality

/-- info: 'TopComb.exists_inequality_iff_isThresholdGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_inequality_iff_isThresholdGraph

/-- info: 'TopComb.hasThresholdCover_iff_exists_inequalities' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasThresholdCover_iff_exists_inequalities

/-- info: 'TopComb.thresholdDim_le_iff' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thresholdDim_le_iff

/-- info: 'TopComb.thresholdDim_le_one_iff' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thresholdDim_le_one_iff

/-- info: 'TopComb.thresholdDim_add_indepNum_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thresholdDim_add_indepNum_le

/-- info: 'TopComb.thresholdDim_add_indepNum_eq' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thresholdDim_add_indepNum_eq

/-- info: 'TopComb.exists_lt_thresholdDim' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lt_thresholdDim

/-- info: 'TopComb.HasThresholdCover.colorable_conflictGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasThresholdCover.colorable_conflictGraph

/-- info: 'TopComb.chromaticNumber_conflictGraph_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_conflictGraph_le

/-- info: 'TopComb.HasFractionalWeights.mycielskian' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFractionalWeights.mycielskian

/-- info: 'TopComb.exists_cliqueFree_three_indepNum_lt' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cliqueFree_three_indepNum_lt
