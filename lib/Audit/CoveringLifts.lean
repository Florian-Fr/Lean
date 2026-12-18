module

import TopComb.TransformationGroups.CoveringLifts

/-! # Axiom audit of the library: the group of all lifts to a regular covering

Prints the results on the group of all lifts of an action to a regular covering (Theorem I.9.3 of
Bredon's *Introduction to Compact Transformation Groups*) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CoveringLifts.lean`. -/

#check TopComb.Path.toCircle_map
/-- info: 'TopComb.Path.toCircle_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Path.toCircle_map

#check TopComb.PreservesCoveringLoops
/-- info: 'TopComb.PreservesCoveringLoops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCoveringLoops

#check TopComb.mem_range_of_regular
/-- info: 'TopComb.mem_range_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_of_regular

#check TopComb.exists_lift_of_preservesLoops
/-- info: 'TopComb.exists_lift_of_preservesLoops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_of_preservesLoops

#check TopComb.coveringLifts
/-- info: 'TopComb.coveringLifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLifts

#check TopComb.mem_coveringLifts
/-- info: 'TopComb.mem_coveringLifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_coveringLifts

#check TopComb.deck_le_coveringLifts
/-- info: 'TopComb.deck_le_coveringLifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deck_le_coveringLifts

#check TopComb.CoveringLiftGroup
/-- info: 'TopComb.CoveringLiftGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup

#check TopComb.CoveringLiftGroup.instGroup
/-- info: 'TopComb.CoveringLiftGroup.instGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instGroup

#check TopComb.CoveringLiftGroup.toHomeomorph
/-- info: 'TopComb.CoveringLiftGroup.toHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.toHomeomorph

#check TopComb.CoveringLiftGroup.toHomeomorph_mem
/-- info: 'TopComb.CoveringLiftGroup.toHomeomorph_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.toHomeomorph_mem

#check TopComb.CoveringLiftGroup.instMulAction
/-- info: 'TopComb.CoveringLiftGroup.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instMulAction

#check TopComb.CoveringLiftGroup.mk
/-- info: 'TopComb.CoveringLiftGroup.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.mk

#check TopComb.CoveringLiftGroup.mk_smul
/-- info: 'TopComb.CoveringLiftGroup.mk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.mk_smul

#check TopComb.CoveringLiftGroup.instFaithfulSMul
/-- info: 'TopComb.CoveringLiftGroup.instFaithfulSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instFaithfulSMul

#check TopComb.CoveringLiftGroup.continuous_const_smul'
/-- info: 'TopComb.CoveringLiftGroup.continuous_const_smul'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.continuous_const_smul'

#check TopComb.CoveringLiftGroup.exists_smul
/-- info: 'TopComb.CoveringLiftGroup.exists_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.exists_smul

#check TopComb.CoveringLiftGroup.exists_mk_eq_of_deck
/-- info: 'TopComb.CoveringLiftGroup.exists_mk_eq_of_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.exists_mk_eq_of_deck

#check TopComb.CoveringLiftGroup.eq_of_forall_proj_eq
/-- info: 'TopComb.CoveringLiftGroup.eq_of_forall_proj_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.eq_of_forall_proj_eq

#check TopComb.CoveringLiftGroup.proj
/-- info: 'TopComb.CoveringLiftGroup.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj

#check TopComb.CoveringLiftGroup.proj_smul
/-- info: 'TopComb.CoveringLiftGroup.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj_smul

#check TopComb.CoveringLiftGroup.proj_eq
/-- info: 'TopComb.CoveringLiftGroup.proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj_eq

#check TopComb.CoveringLiftGroup.proj_eq_one_iff
/-- info: 'TopComb.CoveringLiftGroup.proj_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj_eq_one_iff

#check TopComb.CoveringLiftGroup.exists_homeomorph_lift
/-- info: 'TopComb.CoveringLiftGroup.exists_homeomorph_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.exists_homeomorph_lift

#check TopComb.CoveringLiftGroup.surjective_proj
/-- info: 'TopComb.CoveringLiftGroup.surjective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.surjective_proj

#check TopComb.CoveringLiftGroup.ofUniversalCover
/-- info: 'TopComb.CoveringLiftGroup.ofUniversalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.ofUniversalCover

#check TopComb.CoveringLiftGroup.ofUniversalCover_smul
/-- info: 'TopComb.CoveringLiftGroup.ofUniversalCover_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.ofUniversalCover_smul

#check TopComb.CoveringLiftGroup.exists_conj
/-- info: 'TopComb.CoveringLiftGroup.exists_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.exists_conj

#check TopComb.CoveringLiftGroup.filterBasis
/-- info: 'TopComb.CoveringLiftGroup.filterBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.filterBasis

#check TopComb.CoveringLiftGroup.instTopologicalSpace
/-- info: 'TopComb.CoveringLiftGroup.instTopologicalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instTopologicalSpace

#check TopComb.CoveringLiftGroup.instIsTopologicalGroup
/-- info: 'TopComb.CoveringLiftGroup.instIsTopologicalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instIsTopologicalGroup

#check TopComb.CoveringLiftGroup.nhds_one
/-- info: 'TopComb.CoveringLiftGroup.nhds_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.nhds_one

#check TopComb.CoveringLiftGroup.nhds_eq
/-- info: 'TopComb.CoveringLiftGroup.nhds_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.nhds_eq

#check TopComb.CoveringLiftGroup.instContinuousSMul
/-- info: 'TopComb.CoveringLiftGroup.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.instContinuousSMul

#check TopComb.CoveringLiftGroup.proj_ofUniversalCover
/-- info: 'TopComb.CoveringLiftGroup.proj_ofUniversalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj_ofUniversalCover

#check TopComb.CoveringLiftGroup.proj_comp_mul
/-- info: 'TopComb.CoveringLiftGroup.proj_comp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.proj_comp_mul

#check TopComb.CoveringLiftGroup.continuous_proj
/-- info: 'TopComb.CoveringLiftGroup.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.continuous_proj

#check TopComb.CoveringLiftGroup.isOpenMap_proj
/-- info: 'TopComb.CoveringLiftGroup.isOpenMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.isOpenMap_proj

#check TopComb.CoveringLiftGroup.isCoveringMap_proj
/-- info: 'TopComb.CoveringLiftGroup.isCoveringMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.isCoveringMap_proj

#check TopComb.CoveringLiftGroup.bijective_kerToDeck_proj
/-- info: 'TopComb.CoveringLiftGroup.bijective_kerToDeck_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringLiftGroup.bijective_kerToDeck_proj

#check TopComb.preservesCoveringLoops_of_surjective
/-- info: 'TopComb.preservesCoveringLoops_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesCoveringLoops_of_surjective
