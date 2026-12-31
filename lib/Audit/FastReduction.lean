import TopComb.FastReduction.Tower

/-! # Fast ordered column reduction from square products -/

#check TopComb.FastReduction.delta_append
/-- info: 'TopComb.FastReduction.delta_append' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.delta_append

#check TopComb.FastReduction.delta_applyAll
/-- info: 'TopComb.FastReduction.delta_applyAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.delta_applyAll

#check TopComb.FastReduction.act_join
/-- info: 'TopComb.FastReduction.act_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.act_join

#check TopComb.FastReduction.act_empty
/-- info: 'TopComb.FastReduction.act_empty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.act_empty

#check TopComb.FastReduction.act_one
/-- info: 'TopComb.FastReduction.act_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.act_one

#check TopComb.FastReduction.dot
/-- info: 'TopComb.FastReduction.dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.dot

#check TopComb.FastReduction.result
/-- info: 'TopComb.FastReduction.result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.result

#check TopComb.FastReduction.column_eq
/-- info: 'TopComb.FastReduction.column_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.column_eq

#check TopComb.FastReduction.batch_eq
/-- info: 'TopComb.FastReduction.batch_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.batch_eq

#check TopComb.FastReduction.width
/-- info: 'TopComb.FastReduction.width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.width

#check TopComb.FastReduction.concat
/-- info: 'TopComb.FastReduction.concat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.concat

#check TopComb.FastReduction.leaf
/-- info: 'TopComb.FastReduction.leaf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.leaf

#check TopComb.FastReduction.feed_batch
/-- info: 'TopComb.FastReduction.feed_batch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.feed_batch

#check TopComb.FastReduction.combine
/-- info: 'TopComb.FastReduction.combine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.combine

#check TopComb.FastReduction.solve_agrees
/-- info: 'TopComb.FastReduction.solve_agrees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.solve_agrees

#check TopComb.FastReduction.selected
/-- info: 'TopComb.FastReduction.selected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.selected

#check TopComb.FastReduction.Bill.weight_plus
/-- info: 'TopComb.FastReduction.Bill.weight_plus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.Bill.weight_plus

#check TopComb.FastReduction.Bill.weight_tile
/-- info: 'TopComb.FastReduction.Bill.weight_tile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.Bill.weight_tile

#check TopComb.FastReduction.Bill.square_le
/-- info: 'TopComb.FastReduction.Bill.square_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.Bill.square_le

#check TopComb.FastReduction.Bill.weight_node
/-- info: 'TopComb.FastReduction.Bill.weight_node' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.Bill.weight_node

#check TopComb.FastReduction.gap
/-- info: 'TopComb.FastReduction.gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.gap

#check TopComb.FastReduction.factor_ge
/-- info: 'TopComb.FastReduction.factor_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.factor_ge

#check TopComb.FastReduction.factor_step
/-- info: 'TopComb.FastReduction.factor_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.factor_step

#check TopComb.FastReduction.leaf_cost
/-- info: 'TopComb.FastReduction.leaf_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.leaf_cost

#check TopComb.FastReduction.node_bound
/-- info: 'TopComb.FastReduction.node_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.node_bound

#check TopComb.FastReduction.solve_cost
/-- info: 'TopComb.FastReduction.solve_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.solve_cost

#check TopComb.FastReduction.two_eq
/-- info: 'TopComb.FastReduction.two_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.two_eq

#check TopComb.FastReduction.two_weight
/-- info: 'TopComb.FastReduction.two_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.two_weight

#check TopComb.FastReduction.padded
/-- info: 'TopComb.FastReduction.padded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.padded

#check TopComb.FastReduction.enough_rows
/-- info: 'TopComb.FastReduction.enough_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.enough_rows

#check TopComb.FastReduction.enough_columns
/-- info: 'TopComb.FastReduction.enough_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.enough_columns

#check TopComb.FastReduction.reduce_eq
/-- info: 'TopComb.FastReduction.reduce_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.reduce_eq

#check TopComb.FastReduction.retained
/-- info: 'TopComb.FastReduction.retained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.retained

#check TopComb.FastReduction.reduce_weight
/-- info: 'TopComb.FastReduction.reduce_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.reduce_weight

#check TopComb.FastReduction.constant_nonneg
/-- info: 'TopComb.FastReduction.constant_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.constant_nonneg

#check TopComb.FastReduction.capacity_bound
/-- info: 'TopComb.FastReduction.capacity_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.capacity_bound

#check TopComb.FastReduction.per_grade
/-- info: 'TopComb.FastReduction.per_grade' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.per_grade

#check TopComb.FastReduction.total_weight
/-- info: 'TopComb.FastReduction.total_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.total_weight

#check TopComb.FastReduction.reduction
/-- info: 'TopComb.FastReduction.reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FastReduction.reduction
