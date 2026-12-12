module

import TopComb.Loops.Basic
import TopComb.Loops.ParallelogramLimit
import TopComb.Loops.Splitting

/-! # Axiom audit of the library: loop geometry

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Loops.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1806.02484,
Theorems 2.4, 2.6, 3.1 and 3.2, Lemma 2.5, and Corollary 4.5. -/

#check TopComb.Loops.eq_or_endpoints_of_image_eq

/--
info: 'TopComb.Loops.eq_or_endpoints_of_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.eq_or_endpoints_of_image_eq

#check TopComb.Loops.injective_of_balanced

/--
info: 'TopComb.Loops.injective_of_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.injective_of_balanced

#check TopComb.Loops.converse_british_flag

/--
info: 'TopComb.Loops.converse_british_flag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.converse_british_flag

#check TopComb.Loops.IsRectangle.not_collinear

/--
info: 'TopComb.Loops.IsRectangle.not_collinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.IsRectangle.not_collinear

#check TopComb.Loops.exists_mem_Ioo_of_ramp_balance

/--
info: 'TopComb.Loops.exists_mem_Ioo_of_ramp_balance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.exists_mem_Ioo_of_ramp_balance

#check TopComb.Loops.image_subset_closure_of_intervals

/--
info: 'TopComb.Loops.image_subset_closure_of_intervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.image_subset_closure_of_intervals

#check TopComb.Loops.arcLen_eq_sub

/--
info: 'TopComb.Loops.arcLen_eq_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.arcLen_eq_sub

#check TopComb.Loops.continuousOn_cumulativeLength

/--
info: 'TopComb.Loops.continuousOn_cumulativeLength' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.continuousOn_cumulativeLength

#check TopComb.Loops.monotoneOn_cumulativeLength

/--
info: 'TopComb.Loops.monotoneOn_cumulativeLength' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.monotoneOn_cumulativeLength

#check TopComb.Loops.arcLen_pos_of_ne

/--
info: 'TopComb.Loops.arcLen_pos_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.arcLen_pos_of_ne

#check TopComb.Loops.equalLength_closed_partition_of_splits

/--
info: 'TopComb.Loops.equalLength_closed_partition_of_splits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.equalLength_closed_partition_of_splits

#check TopComb.Loops.IsParallelogram.tendsto_of_nondegenerate

/--
info: 'TopComb.Loops.IsParallelogram.tendsto_of_nondegenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.IsParallelogram.tendsto_of_nondegenerate

#check TopComb.Loops.equalLength_closed_of_classIncr

/--
info: 'TopComb.Loops.equalLength_closed_of_classIncr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.equalLength_closed_of_classIncr

#check TopComb.Loops.equalLength_closed_colored_partition_of_coloredSplits

/--
info: 'TopComb.Loops.equalLength_closed_colored_partition_of_coloredSplits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Loops.equalLength_closed_colored_partition_of_coloredSplits
