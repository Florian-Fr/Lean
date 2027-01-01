import TopComb.CupAlgorithms.Models
import TopComb.CupAlgorithms.Queries
import TopComb.CupAlgorithms.Count

/-! # Computation of cup and partition barcodes -/

#check TopComb.CupAlgorithms.Flag.reduce_space
/-- info: 'TopComb.CupAlgorithms.Flag.reduce_space' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Flag.reduce_space

#check TopComb.CupAlgorithms.Flag.cut_space
/-- info: 'TopComb.CupAlgorithms.Flag.cut_space' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Flag.cut_space

#check TopComb.CupAlgorithms.Flag.multiply_space
/-- info: 'TopComb.CupAlgorithms.Flag.multiply_space' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Flag.multiply_space

#check TopComb.CupAlgorithms.Data.compute_space
/-- info: 'TopComb.CupAlgorithms.Data.compute_space' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.compute_space

#check TopComb.CupAlgorithms.Data.decomposition
/-- info: 'TopComb.CupAlgorithms.Data.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.decomposition

#check TopComb.CupAlgorithms.Data.decomposition_basis
/-- info: 'TopComb.CupAlgorithms.Data.decomposition_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.decomposition_basis

#check TopComb.CupAlgorithms.Data.cup_barcode
/-- info: 'TopComb.CupAlgorithms.Data.cup_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.cup_barcode

#check TopComb.CupAlgorithms.Data.order_barcode
/-- info: 'TopComb.CupAlgorithms.Data.order_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.order_barcode

#check TopComb.CupAlgorithms.Data.partition_barcode
/-- info: 'TopComb.CupAlgorithms.Data.partition_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.partition_barcode

#check TopComb.CupAlgorithms.Data.rank
/-- info: 'TopComb.CupAlgorithms.Data.rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.rank

#check TopComb.CupAlgorithms.Data.survives_iff_bar
/-- info: 'TopComb.CupAlgorithms.Data.survives_iff_bar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.survives_iff_bar

#check TopComb.CupAlgorithms.Data.survives_iff_rank
/-- info: 'TopComb.CupAlgorithms.Data.survives_iff_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.survives_iff_rank

#check TopComb.CupAlgorithms.Data.readLength_spec
/-- info: 'TopComb.CupAlgorithms.Data.readLength_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.readLength_spec

#check TopComb.CupAlgorithms.Data.all_orders
/-- info: 'TopComb.CupAlgorithms.Data.all_orders' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.all_orders

#check TopComb.CupAlgorithms.Data.all_partitions
/-- info: 'TopComb.CupAlgorithms.Data.all_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.all_partitions

#check TopComb.CupAlgorithms.Data.lengthTable_spec
/-- info: 'TopComb.CupAlgorithms.Data.lengthTable_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.lengthTable_spec

#check TopComb.CupAlgorithms.partitions_le_exp
/-- info: 'TopComb.CupAlgorithms.partitions_le_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.partitions_le_exp

#check TopComb.CupAlgorithms.Data.partition_cost
/-- info: 'TopComb.CupAlgorithms.Data.partition_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Data.partition_cost

#check TopComb.CupAlgorithms.Filtration.square
/-- info: 'TopComb.CupAlgorithms.Filtration.square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.square

#check TopComb.CupAlgorithms.Filtration.leibniz
/-- info: 'TopComb.CupAlgorithms.Filtration.leibniz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.leibniz

#check TopComb.CupAlgorithms.Filtration.graded
/-- info: 'TopComb.CupAlgorithms.Filtration.graded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.graded

#check TopComb.CupAlgorithms.Filtration.image_cycles
/-- info: 'TopComb.CupAlgorithms.Filtration.image_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.image_cycles

#check TopComb.CupAlgorithms.Filtration.cup_boundaries
/-- info: 'TopComb.CupAlgorithms.Filtration.cup_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.cup_boundaries

#check TopComb.CupAlgorithms.Filtration.computes_barcodes
/-- info: 'TopComb.CupAlgorithms.Filtration.computes_barcodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.computes_barcodes

#check TopComb.CupAlgorithms.Filtration.computes_length
/-- info: 'TopComb.CupAlgorithms.Filtration.computes_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CupAlgorithms.Filtration.computes_length
