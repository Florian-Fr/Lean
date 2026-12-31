import TopComb.TowerAncestry.Main

/-! # Principal matrix selection and ordered elimination for PiRep -/

#check TopComb.TowerAncestry.send_spec
/-- info: 'TopComb.TowerAncestry.send_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.send_spec

#check TopComb.TowerAncestry.send_cost
/-- info: 'TopComb.TowerAncestry.send_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.send_cost

#check TopComb.TowerAncestry.flood_spec
/-- info: 'TopComb.TowerAncestry.flood_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.flood_spec

#check TopComb.TowerAncestry.flood_cost
/-- info: 'TopComb.TowerAncestry.flood_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.flood_cost

#check TopComb.TowerAncestry.reach_iff
/-- info: 'TopComb.TowerAncestry.reach_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.reach_iff

#check TopComb.TowerAncestry.prep_eq
/-- info: 'TopComb.TowerAncestry.prep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.prep_eq

#check TopComb.TowerAncestry.enumerated
/-- info: 'TopComb.TowerAncestry.enumerated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.enumerated

#check TopComb.TowerAncestry.mem_active
/-- info: 'TopComb.TowerAncestry.mem_active' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.mem_active

#check TopComb.TowerAncestry.row_perm
/-- info: 'TopComb.TowerAncestry.row_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.row_perm

#check TopComb.TowerAncestry.mem_block
/-- info: 'TopComb.TowerAncestry.mem_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.mem_block

#check TopComb.TowerAncestry.block_unique
/-- info: 'TopComb.TowerAncestry.block_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.block_unique

#check TopComb.TowerAncestry.mem_labels
/-- info: 'TopComb.TowerAncestry.mem_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.mem_labels

#check TopComb.TowerAncestry.labels_unique
/-- info: 'TopComb.TowerAncestry.labels_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.labels_unique

#check TopComb.TowerAncestry.labels_length
/-- info: 'TopComb.TowerAncestry.labels_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.labels_length

#check TopComb.TowerAncestry.mem_prior
/-- info: 'TopComb.TowerAncestry.mem_prior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.mem_prior

#check TopComb.TowerAncestry.col_perm
/-- info: 'TopComb.TowerAncestry.col_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.col_perm

#check TopComb.TowerAncestry.mem_columns
/-- info: 'TopComb.TowerAncestry.mem_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.mem_columns

#check TopComb.TowerAncestry.columns_split
/-- info: 'TopComb.TowerAncestry.columns_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.columns_split

#check TopComb.TowerAncestry.inherited_perm
/-- info: 'TopComb.TowerAncestry.inherited_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.inherited_perm

#check TopComb.TowerAncestry.inherited_span
/-- info: 'TopComb.TowerAncestry.inherited_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.inherited_span

#check TopComb.TowerAncestry.selected
/-- info: 'TopComb.TowerAncestry.selected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.selected

#check TopComb.TowerAncestry.expand_count
/-- info: 'TopComb.TowerAncestry.expand_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.expand_count

#check TopComb.TowerAncestry.expand_map
/-- info: 'TopComb.TowerAncestry.expand_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.expand_map

#check TopComb.TowerAncestry.expand_sparse
/-- info: 'TopComb.TowerAncestry.expand_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.expand_sparse

#check TopComb.TowerAncestry.sparse_length
/-- info: 'TopComb.TowerAncestry.sparse_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.sparse_length

#check TopComb.TowerAncestry.entry_at
/-- info: 'TopComb.TowerAncestry.entry_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.entry_at

#check TopComb.TowerAncestry.copy_eq
/-- info: 'TopComb.TowerAncestry.copy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.copy_eq

#check TopComb.TowerAncestry.copy_prior
/-- info: 'TopComb.TowerAncestry.copy_prior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.copy_prior

#check TopComb.TowerAncestry.copy_block
/-- info: 'TopComb.TowerAncestry.copy_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.copy_block

#check TopComb.TowerAncestry.matrix_eq
/-- info: 'TopComb.TowerAncestry.matrix_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.matrix_eq

#check TopComb.TowerAncestry.widths
/-- info: 'TopComb.TowerAncestry.widths' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.widths

#check TopComb.TowerAncestry.load_le
/-- info: 'TopComb.TowerAncestry.load_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.load_le

#check TopComb.TowerAncestry.setup_le
/-- info: 'TopComb.TowerAncestry.setup_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.setup_le

#check TopComb.TowerAncestry.restrict_le
/-- info: 'TopComb.TowerAncestry.restrict_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.restrict_le

#check TopComb.TowerAncestry.work_bound
/-- info: 'TopComb.TowerAncestry.work_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.work_bound

#check TopComb.TowerAncestry.eliminate_at
/-- info: 'TopComb.TowerAncestry.eliminate_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.eliminate_at

#check TopComb.TowerAncestry.eliminate_bound
/-- info: 'TopComb.TowerAncestry.eliminate_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.eliminate_bound

#check TopComb.TowerAncestry.reduce_spec
/-- info: 'TopComb.TowerAncestry.reduce_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerAncestry.reduce_spec
