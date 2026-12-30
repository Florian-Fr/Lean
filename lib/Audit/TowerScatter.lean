import TopComb.TowerScatter.Integrated

/-! # Decoding and sparse Lift computations for poset towers -/

#check TopComb.TowerScatter.value_support
/-- info: 'TopComb.TowerScatter.value_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.value_support

#check TopComb.TowerScatter.move_value
/-- info: 'TopComb.TowerScatter.move_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.move_value

#check TopComb.TowerScatter.Table.get_value
/-- info: 'TopComb.TowerScatter.Table.get_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.get_value

#check TopComb.TowerScatter.Table.support
/-- info: 'TopComb.TowerScatter.Table.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.support

#check TopComb.TowerScatter.Table.entries
/-- info: 'TopComb.TowerScatter.Table.entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.entries

#check TopComb.TowerScatter.Table.increments_value
/-- info: 'TopComb.TowerScatter.Table.increments_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.increments_value

#check TopComb.TowerScatter.Table.increments_length
/-- info: 'TopComb.TowerScatter.Table.increments_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.increments_length

#check TopComb.TowerScatter.Table.records_le
/-- info: 'TopComb.TowerScatter.Table.records_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.records_le

#check TopComb.TowerScatter.Table.product_records
/-- info: 'TopComb.TowerScatter.Table.product_records' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.product_records

#check TopComb.TowerScatter.lift_table
/-- info: 'TopComb.TowerScatter.lift_table' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.lift_table

#check TopComb.TowerScatter.edge_table
/-- info: 'TopComb.TowerScatter.edge_table' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.edge_table

#check TopComb.TowerScatter.boundary_short
/-- info: 'TopComb.TowerScatter.boundary_short' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.boundary_short

#check TopComb.TowerScatter.of_short
/-- info: 'TopComb.TowerScatter.of_short' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.of_short

#check TopComb.TowerScatter.Tables.relation_support
/-- info: 'TopComb.TowerScatter.Tables.relation_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.relation_support

#check TopComb.TowerScatter.Tables.composite_support
/-- info: 'TopComb.TowerScatter.Tables.composite_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.composite_support

#check TopComb.TowerScatter.tower_tables
/-- info: 'TopComb.TowerScatter.tower_tables' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.tower_tables

#check TopComb.TowerScatter.by_degree
/-- info: 'TopComb.TowerScatter.by_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.by_degree

#check TopComb.TowerScatter.tick_coeff
/-- info: 'TopComb.TowerScatter.tick_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.tick_coeff

#check TopComb.TowerScatter.tick_balanced
/-- info: 'TopComb.TowerScatter.tick_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.tick_balanced

#check TopComb.TowerScatter.consume_spec
/-- info: 'TopComb.TowerScatter.consume_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.consume_spec

#check TopComb.TowerScatter.consume_coord
/-- info: 'TopComb.TowerScatter.consume_coord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.consume_coord

#check TopComb.TowerScatter.Table.scatter_eq
/-- info: 'TopComb.TowerScatter.Table.scatter_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.scatter_eq

#check TopComb.TowerScatter.Table.demand_steps
/-- info: 'TopComb.TowerScatter.Table.demand_steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.demand_steps

#check TopComb.TowerScatter.Table.demand_bound
/-- info: 'TopComb.TowerScatter.Table.demand_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.demand_bound

#check TopComb.TowerScatter.Table.demand_coeff
/-- info: 'TopComb.TowerScatter.Table.demand_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.demand_coeff

#check TopComb.TowerScatter.Table.demand_balanced
/-- info: 'TopComb.TowerScatter.Table.demand_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.demand_balanced

#check TopComb.TowerScatter.Table.demand_vector
/-- info: 'TopComb.TowerScatter.Table.demand_vector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.demand_vector

#check TopComb.TowerScatter.Tables.demand_relation
/-- info: 'TopComb.TowerScatter.Tables.demand_relation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.demand_relation

#check TopComb.TowerScatter.Tables.demand_correction
/-- info: 'TopComb.TowerScatter.Tables.demand_correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.demand_correction

#check TopComb.TowerScatter.Tables.lift_relation
/-- info: 'TopComb.TowerScatter.Tables.lift_relation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.lift_relation

#check TopComb.TowerScatter.Tables.lift_correction
/-- info: 'TopComb.TowerScatter.Tables.lift_correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.lift_correction

#check TopComb.TowerScatter.Table.formation_bound
/-- info: 'TopComb.TowerScatter.Table.formation_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.formation_bound

#check TopComb.TowerScatter.Table.systems_eq
/-- info: 'TopComb.TowerScatter.Table.systems_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.systems_eq

#check TopComb.TowerScatter.Table.systems_bound
/-- info: 'TopComb.TowerScatter.Table.systems_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Table.systems_bound

#check TopComb.TowerScatter.Tables.separate
/-- info: 'TopComb.TowerScatter.Tables.separate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.separate

#check TopComb.TowerScatter.Tables.preparation_le
/-- info: 'TopComb.TowerScatter.Tables.preparation_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Tables.preparation_le

#check TopComb.TowerScatter.width_power
/-- info: 'TopComb.TowerScatter.width_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.width_power

#check TopComb.TowerScatter.width_square
/-- info: 'TopComb.TowerScatter.width_square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.width_square

#check TopComb.TowerScatter.width_size
/-- info: 'TopComb.TowerScatter.width_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.width_size

#check TopComb.TowerScatter.by_width
/-- info: 'TopComb.TowerScatter.by_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.by_width

#check TopComb.TowerScatter.bounded
/-- info: 'TopComb.TowerScatter.bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.bounded

#check TopComb.TowerScatter.quadratic
/-- info: 'TopComb.TowerScatter.quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.quadratic

#check TopComb.TowerScatter.with_preparation
/-- info: 'TopComb.TowerScatter.with_preparation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.with_preparation

#check TopComb.TowerScatter.Events.fill_cost
/-- info: 'TopComb.TowerScatter.Events.fill_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.fill_cost

#check TopComb.TowerScatter.Events.fill_value
/-- info: 'TopComb.TowerScatter.Events.fill_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.fill_value

#check TopComb.TowerScatter.Events.lookup_vertex
/-- info: 'TopComb.TowerScatter.Events.lookup_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.lookup_vertex

#check TopComb.TowerScatter.Events.lookup_face
/-- info: 'TopComb.TowerScatter.Events.lookup_face' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.lookup_face

#check TopComb.TowerScatter.Events.fresh_iff
/-- info: 'TopComb.TowerScatter.Events.fresh_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.fresh_iff

#check TopComb.TowerScatter.Events.fresh_bound
/-- info: 'TopComb.TowerScatter.Events.fresh_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.fresh_bound

#check TopComb.TowerScatter.Events.replace_live
/-- info: 'TopComb.TowerScatter.Events.replace_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.replace_live

#check TopComb.TowerScatter.Events.replace_steps
/-- info: 'TopComb.TowerScatter.Events.replace_steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.replace_steps

#check TopComb.TowerScatter.Events.replace_collapsed
/-- info: 'TopComb.TowerScatter.Events.replace_collapsed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.replace_collapsed

#check TopComb.TowerScatter.Events.update_image
/-- info: 'TopComb.TowerScatter.Events.update_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.update_image

#check TopComb.TowerScatter.Events.update_live
/-- info: 'TopComb.TowerScatter.Events.update_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.update_live

#check TopComb.TowerScatter.Events.update_zero
/-- info: 'TopComb.TowerScatter.Events.update_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.update_zero

#check TopComb.TowerScatter.Events.update_column
/-- info: 'TopComb.TowerScatter.Events.update_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.update_column

#check TopComb.TowerScatter.Events.gather_eq
/-- info: 'TopComb.TowerScatter.Events.gather_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.gather_eq

#check TopComb.TowerScatter.Events.linearize
/-- info: 'TopComb.TowerScatter.Events.linearize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.linearize

#check TopComb.TowerScatter.Events.run_spec
/-- info: 'TopComb.TowerScatter.Events.run_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.run_spec

#check TopComb.TowerScatter.Events.active_degree
/-- info: 'TopComb.TowerScatter.Events.active_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.active_degree

#check TopComb.TowerScatter.Events.degree_charge
/-- info: 'TopComb.TowerScatter.Events.degree_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.degree_charge

#check TopComb.TowerScatter.Events.active_card
/-- info: 'TopComb.TowerScatter.Events.active_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.active_card

#check TopComb.TowerScatter.Events.all_degrees
/-- info: 'TopComb.TowerScatter.Events.all_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.all_degrees

#check TopComb.TowerScatter.Events.per_grade
/-- info: 'TopComb.TowerScatter.Events.per_grade' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.per_grade

#check TopComb.TowerScatter.Events.order_exists
/-- info: 'TopComb.TowerScatter.Events.order_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.order_exists

#check TopComb.TowerScatter.Events.evaluate
/-- info: 'TopComb.TowerScatter.Events.evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.evaluate

#check TopComb.TowerScatter.Events.fixed_dimension
/-- info: 'TopComb.TowerScatter.Events.fixed_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.fixed_dimension

#check TopComb.TowerScatter.Events.all_dimensions
/-- info: 'TopComb.TowerScatter.Events.all_dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.all_dimensions

#check TopComb.TowerScatter.Events.batch_charge
/-- info: 'TopComb.TowerScatter.Events.batch_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.batch_charge

#check TopComb.TowerScatter.Events.batch_keys
/-- info: 'TopComb.TowerScatter.Events.batch_keys' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.batch_keys

#check TopComb.TowerScatter.Events.collect_eq
/-- info: 'TopComb.TowerScatter.Events.collect_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.collect_eq

#check TopComb.TowerScatter.Events.sweep_eq
/-- info: 'TopComb.TowerScatter.Events.sweep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.Events.sweep_eq

#check TopComb.TowerScatter.decode_presentation
/-- info: 'TopComb.TowerScatter.decode_presentation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.decode_presentation

#check TopComb.TowerScatter.decode_assembly
/-- info: 'TopComb.TowerScatter.decode_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerScatter.decode_assembly
