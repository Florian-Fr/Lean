import TopComb.TowerStorage.Sweep

/-! # Indexed storage and operation bounds for the tower algorithms -/

#check TopComb.TowerStorage.Store.probes_le
/-- info: 'TopComb.TowerStorage.Store.probes_le' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.probes_le

#check TopComb.TowerStorage.Store.start_get
/-- info: 'TopComb.TowerStorage.Store.start_get' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.start_get

#check TopComb.TowerStorage.Store.put_get
/-- info: 'TopComb.TowerStorage.Store.put_get' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.put_get

#check TopComb.TowerStorage.Store.slot_free
/-- info: 'TopComb.TowerStorage.Store.slot_free' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.slot_free

#check TopComb.TowerStorage.Store.fill_get
/-- info: 'TopComb.TowerStorage.Store.fill_get' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.fill_get

#check TopComb.TowerStorage.Store.load_get
/-- info: 'TopComb.TowerStorage.Store.load_get' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Store.load_get

#check TopComb.TowerStorage.Dictionary.index_inj
/-- info: 'TopComb.TowerStorage.Dictionary.index_inj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.index_inj

#check TopComb.TowerStorage.Dictionary.lookup
/-- info: 'TopComb.TowerStorage.Dictionary.lookup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.lookup

#check TopComb.TowerStorage.Dictionary.execute_eq
/-- info: 'TopComb.TowerStorage.Dictionary.execute_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.execute_eq

#check TopComb.TowerStorage.Dictionary.decode_eq
/-- info: 'TopComb.TowerStorage.Dictionary.decode_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.decode_eq

#check TopComb.TowerStorage.Dictionary.decode_exact
/-- info: 'TopComb.TowerStorage.Dictionary.decode_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.decode_exact

#check TopComb.TowerStorage.Dictionary.capacity
/-- info: 'TopComb.TowerStorage.Dictionary.capacity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.capacity

#check TopComb.TowerStorage.Dictionary.extra_le
/-- info: 'TopComb.TowerStorage.Dictionary.extra_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Dictionary.extra_le

#check TopComb.TowerStorage.Key.suffix_word
/-- info: 'TopComb.TowerStorage.Key.suffix_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.suffix_word

#check TopComb.TowerStorage.Key.order_spec
/-- info: 'TopComb.TowerStorage.Key.order_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.order_spec

#check TopComb.TowerStorage.Key.pack_inj
/-- info: 'TopComb.TowerStorage.Key.pack_inj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.pack_inj

#check TopComb.TowerStorage.Key.pack_bound
/-- info: 'TopComb.TowerStorage.Key.pack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.pack_bound

#check TopComb.TowerStorage.Key.address_eq
/-- info: 'TopComb.TowerStorage.Key.address_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.address_eq

#check TopComb.TowerStorage.Key.encodeList_spec
/-- info: 'TopComb.TowerStorage.Key.encodeList_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Key.encodeList_spec

#check TopComb.TowerStorage.Cells.active_read
/-- info: 'TopComb.TowerStorage.Cells.active_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.active_read

#check TopComb.TowerStorage.Cells.active_size
/-- info: 'TopComb.TowerStorage.Cells.active_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.active_size

#check TopComb.TowerStorage.Cells.first_copy
/-- info: 'TopComb.TowerStorage.Cells.first_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.first_copy

#check TopComb.TowerStorage.Cells.fetch_cost
/-- info: 'TopComb.TowerStorage.Cells.fetch_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.fetch_cost

#check TopComb.TowerStorage.Cells.boundary_size
/-- info: 'TopComb.TowerStorage.Cells.boundary_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.boundary_size

#check TopComb.TowerStorage.Cells.boundary_value
/-- info: 'TopComb.TowerStorage.Cells.boundary_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.boundary_value

#check TopComb.TowerStorage.Cells.packed_face
/-- info: 'TopComb.TowerStorage.Cells.packed_face' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.packed_face

#check TopComb.TowerStorage.Cells.face_read
/-- info: 'TopComb.TowerStorage.Cells.face_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.face_read

#check TopComb.TowerStorage.Cells.face_charge_le
/-- info: 'TopComb.TowerStorage.Cells.face_charge_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.face_charge_le

#check TopComb.TowerStorage.Cells.image_id
/-- info: 'TopComb.TowerStorage.Cells.image_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.image_id

#check TopComb.TowerStorage.Cells.destination_live
/-- info: 'TopComb.TowerStorage.Cells.destination_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.destination_live

#check TopComb.TowerStorage.Cells.candidate_eq
/-- info: 'TopComb.TowerStorage.Cells.candidate_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.candidate_eq

#check TopComb.TowerStorage.Cells.address_bits
/-- info: 'TopComb.TowerStorage.Cells.address_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.address_bits

#check TopComb.TowerStorage.Cells.live_charge
/-- info: 'TopComb.TowerStorage.Cells.live_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Cells.live_charge

#check TopComb.TowerStorage.Buffer.zero_spec
/-- info: 'TopComb.TowerStorage.Buffer.zero_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Buffer.zero_spec

#check TopComb.TowerStorage.Buffer.inc_spec
/-- info: 'TopComb.TowerStorage.Buffer.inc_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Buffer.inc_spec

#check TopComb.TowerStorage.Buffer.run_spec
/-- info: 'TopComb.TowerStorage.Buffer.run_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Buffer.run_spec

#check TopComb.TowerStorage.Columns.read
/-- info: 'TopComb.TowerStorage.Columns.read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.read

#check TopComb.TowerStorage.Columns.words_eq
/-- info: 'TopComb.TowerStorage.Columns.words_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.words_eq

#check TopComb.TowerStorage.Columns.column_spec
/-- info: 'TopComb.TowerStorage.Columns.column_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.column_spec

#check TopComb.TowerStorage.Columns.ticks_eq
/-- info: 'TopComb.TowerStorage.Columns.ticks_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.ticks_eq

#check TopComb.TowerStorage.Columns.extra_eq
/-- info: 'TopComb.TowerStorage.Columns.extra_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.extra_eq

#check TopComb.TowerStorage.Columns.relation
/-- info: 'TopComb.TowerStorage.Columns.relation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.relation

#check TopComb.TowerStorage.Columns.correction
/-- info: 'TopComb.TowerStorage.Columns.correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.Columns.correction

#check TopComb.TowerStorage.address_fixed
/-- info: 'TopComb.TowerStorage.address_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.address_fixed

#check TopComb.TowerStorage.address_bound
/-- info: 'TopComb.TowerStorage.address_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.address_bound

#check TopComb.TowerStorage.face_bound
/-- info: 'TopComb.TowerStorage.face_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.face_bound

#check TopComb.TowerStorage.tower_storage
/-- info: 'TopComb.TowerStorage.tower_storage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.tower_storage

#check TopComb.TowerStorage.indexed_bound
/-- info: 'TopComb.TowerStorage.indexed_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerStorage.indexed_bound
