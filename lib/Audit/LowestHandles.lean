module

import TopComb.LowestHandles.Classes
import TopComb.LowestHandles.Levels
import TopComb.LowestHandles.LowIndices
import TopComb.LowestHandles.PairSequences
import TopComb.LowestHandles.Separation
import TopComb.LowestHandles.SingleHandle
import TopComb.LowestHandles.Slides
import TopComb.LowestHandles.Strips

/-! # Axiom audit of the library: a single handle for a homology class

Prints the statements of `TopComb/LowestHandles/` on Morse functions on tame strips and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/LowestHandles.lean`.

The main theorem is `TopComb.LowestHandles.exists_isHandleLevel`. The proofs use the vendored Morse
theory in `lib/Vendor/DifferentialGeometry/Topology/`. -/

#check TopComb.LowestHandles.inclPair_inclPair
/-- info: 'TopComb.LowestHandles.inclPair_inclPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclPair_inclPair

#check TopComb.LowestHandles.inclPair_self
/-- info: 'TopComb.LowestHandles.inclPair_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclPair_self

#check TopComb.LowestHandles.subspaceMap
/-- info: 'TopComb.LowestHandles.subspaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.subspaceMap

#check TopComb.LowestHandles.tripleBoundary_apply
/-- info: 'TopComb.LowestHandles.tripleBoundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.tripleBoundary_apply

#check TopComb.LowestHandles.singularHomologyMap_comp_apply
/-- info: 'TopComb.LowestHandles.singularHomologyMap_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.singularHomologyMap_comp_apply

#check TopComb.LowestHandles.relπ_inclMap
/-- info: 'TopComb.LowestHandles.relπ_inclMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.relπ_inclMap

#check TopComb.LowestHandles.inclMap_δ
/-- info: 'TopComb.LowestHandles.inclMap_δ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclMap_δ

#check TopComb.LowestHandles.inclPair_tripleBoundary_eq
/-- info: 'TopComb.LowestHandles.inclPair_tripleBoundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclPair_tripleBoundary_eq

#check TopComb.LowestHandles.tripleBoundary_inclPair
/-- info: 'TopComb.LowestHandles.tripleBoundary_inclPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.tripleBoundary_inclPair

#check TopComb.LowestHandles.inclPair_tripleBoundary
/-- info: 'TopComb.LowestHandles.inclPair_tripleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclPair_tripleBoundary

#check TopComb.LowestHandles.exists_inclPair_eq
/-- info: 'TopComb.LowestHandles.exists_inclPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_inclPair_eq

#check TopComb.LowestHandles.exists_inclPair_of_isZero
/-- info: 'TopComb.LowestHandles.exists_inclPair_of_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_inclPair_of_isZero

#check TopComb.LowestHandles.tripleBoundary_discClass
/-- info: 'TopComb.LowestHandles.tripleBoundary_discClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.tripleBoundary_discClass

#check TopComb.LowestHandles.morseStrip_extend
/-- info: 'TopComb.LowestHandles.morseStrip_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.morseStrip_extend

#check TopComb.LowestHandles.crit_iff_of_modified
/-- info: 'TopComb.LowestHandles.crit_iff_of_modified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.crit_iff_of_modified

#check TopComb.LowestHandles.exists_crit
/-- info: 'TopComb.LowestHandles.exists_crit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_crit

#check TopComb.LowestHandles.exists_scale
/-- info: 'TopComb.LowestHandles.exists_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_scale

#check TopComb.LowestHandles.exists_gradientLike
/-- info: 'TopComb.LowestHandles.exists_gradientLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_gradientLike

#check TopComb.LowestHandles.abs_sub_lt_of_mem_smallBall
/-- info: 'TopComb.LowestHandles.abs_sub_lt_of_mem_smallBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.abs_sub_lt_of_mem_smallBall

#check TopComb.LowestHandles.exists_slab
/-- info: 'TopComb.LowestHandles.exists_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_slab

#check TopComb.LowestHandles.leftDiscMap_eq_leftSphereMap
/-- info: 'TopComb.LowestHandles.leftDiscMap_eq_leftSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.leftDiscMap_eq_leftSphereMap

#check TopComb.LowestHandles.leftDisc_spec
/-- info: 'TopComb.LowestHandles.leftDisc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.leftDisc_spec

#check TopComb.LowestHandles.isRescaleOf_trans
/-- info: 'TopComb.LowestHandles.isRescaleOf_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isRescaleOf_trans

#check TopComb.LowestHandles.isZero_relativeHomologyPair_slab
/-- info: 'TopComb.LowestHandles.isZero_relativeHomologyPair_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isZero_relativeHomologyPair_slab

#check TopComb.LowestHandles.isZero_relativeHomologyPair
/-- info: 'TopComb.LowestHandles.isZero_relativeHomologyPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isZero_relativeHomologyPair

#check TopComb.LowestHandles.exists_basis_of_single
/-- info: 'TopComb.LowestHandles.exists_basis_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_basis_of_single

#check TopComb.LowestHandles.zsmul_sum_zsmul
/-- info: 'TopComb.LowestHandles.zsmul_sum_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.zsmul_sum_zsmul

#check TopComb.LowestHandles.levels
/-- info: 'TopComb.LowestHandles.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.levels

#check TopComb.LowestHandles.scale
/-- info: 'TopComb.LowestHandles.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.scale

#check TopComb.LowestHandles.exists_small_scale
/-- info: 'TopComb.LowestHandles.exists_small_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_small_scale

#check TopComb.LowestHandles.filter_lower
/-- info: 'TopComb.LowestHandles.filter_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.filter_lower

#check TopComb.LowestHandles.filter_upper
/-- info: 'TopComb.LowestHandles.filter_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.filter_upper

#check TopComb.LowestHandles.lower_basis
/-- info: 'TopComb.LowestHandles.lower_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.lower_basis

#check TopComb.LowestHandles.upper_slab
/-- info: 'TopComb.LowestHandles.upper_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.upper_slab

#check TopComb.LowestHandles.upper_basis
/-- info: 'TopComb.LowestHandles.upper_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.upper_basis

#check TopComb.LowestHandles.tripleBoundary_upper
/-- info: 'TopComb.LowestHandles.tripleBoundary_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.tripleBoundary_upper

#check TopComb.LowestHandles.count_eq_zero_of_zsmul
/-- info: 'TopComb.LowestHandles.count_eq_zero_of_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.count_eq_zero_of_zsmul

#check TopComb.LowestHandles.isZero_lower
/-- info: 'TopComb.LowestHandles.isZero_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isZero_lower

#check TopComb.LowestHandles.exists_top_level
/-- info: 'TopComb.LowestHandles.exists_top_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_top_level

#check TopComb.LowestHandles.count_eq_zero_of_ne_zero
/-- info: 'TopComb.LowestHandles.count_eq_zero_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.count_eq_zero_of_ne_zero

#check TopComb.LowestHandles.exists_zerosCard_eq_zero
/-- info: 'TopComb.LowestHandles.exists_zerosCard_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_zerosCard_eq_zero

#check TopComb.LowestHandles.disjoint_of_zerosCard_eq_zero
/-- info: 'TopComb.LowestHandles.disjoint_of_zerosCard_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.disjoint_of_zerosCard_eq_zero

#check TopComb.LowestHandles.exists_raise
/-- info: 'TopComb.LowestHandles.exists_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_raise

#check TopComb.LowestHandles.exists_lowering
/-- info: 'TopComb.LowestHandles.exists_lowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_lowering

#check TopComb.LowestHandles.exists_separation
/-- info: 'TopComb.LowestHandles.exists_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_separation

#check TopComb.LowestHandles.slide_class_change_pair
/-- info: 'TopComb.LowestHandles.slide_class_change_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.slide_class_change_pair

#check TopComb.LowestHandles.exists_slideField
/-- info: 'TopComb.LowestHandles.exists_slideField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_slideField

#check TopComb.LowestHandles.exists_slide_classes
/-- info: 'TopComb.LowestHandles.exists_slide_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_slide_classes

#check TopComb.LowestHandles.sum_slide
/-- info: 'TopComb.LowestHandles.sum_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.sum_slide

#check TopComb.LowestHandles.sum_natAbs_slide_lt
/-- info: 'TopComb.LowestHandles.sum_natAbs_slide_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.sum_natAbs_slide_lt

#check TopComb.LowestHandles.exists_multiple
/-- info: 'TopComb.LowestHandles.exists_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_multiple

#check TopComb.LowestHandles.exists_lowering_class
/-- info: 'TopComb.LowestHandles.exists_lowering_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_lowering_class

#check TopComb.LowestHandles.exists_single_handle
/-- info: 'TopComb.LowestHandles.exists_single_handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_single_handle

#check TopComb.LowestHandles.sum_sub_sum_zsmul
/-- info: 'TopComb.LowestHandles.sum_sub_sum_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.sum_sub_sum_zsmul

#check TopComb.LowestHandles.exists_count_eq
/-- info: 'TopComb.LowestHandles.exists_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_count_eq

#check TopComb.LowestHandles.exists_cancellation
/-- info: 'TopComb.LowestHandles.exists_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_cancellation

#check TopComb.LowestHandles.exists_index_ge
/-- info: 'TopComb.LowestHandles.exists_index_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_index_ge

#check TopComb.LowestHandles.nonempty_linearEquiv_int
/-- info: 'TopComb.LowestHandles.nonempty_linearEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.nonempty_linearEquiv_int

#check TopComb.LowestHandles.isIso_relπ_empty
/-- info: 'TopComb.LowestHandles.isIso_relπ_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isIso_relπ_empty

#check TopComb.LowestHandles.relπ_empty_bijective
/-- info: 'TopComb.LowestHandles.relπ_empty_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.relπ_empty_bijective

#check TopComb.LowestHandles.inclPair_relπ_empty
/-- info: 'TopComb.LowestHandles.inclPair_relπ_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclPair_relπ_empty

#check TopComb.LowestHandles.homology_single
/-- info: 'TopComb.LowestHandles.homology_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.homology_single

#check TopComb.LowestHandles.homology_single_top
/-- info: 'TopComb.LowestHandles.homology_single_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.homology_single_top

#check TopComb.LowestHandles.exists_simplyConnected_level
/-- info: 'TopComb.LowestHandles.exists_simplyConnected_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_simplyConnected_level

#check TopComb.LowestHandles.exists_handle_level
/-- info: 'TopComb.LowestHandles.exists_handle_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_handle_level

#check TopComb.LowestHandles.mfderiv_apply_id
/-- info: 'TopComb.LowestHandles.mfderiv_apply_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.mfderiv_apply_id

#check TopComb.LowestHandles.isCriticalPointAt_of_id
/-- info: 'TopComb.LowestHandles.isCriticalPointAt_of_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.isCriticalPointAt_of_id

#check TopComb.LowestHandles.tameStrip_of_id
/-- info: 'TopComb.LowestHandles.tameStrip_of_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.tameStrip_of_id

#check TopComb.LowestHandles.inclusionMap
/-- info: 'TopComb.LowestHandles.inclusionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.inclusionMap

#check TopComb.LowestHandles.IsHandleLevel
/-- info: 'TopComb.LowestHandles.IsHandleLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.IsHandleLevel

#check TopComb.LowestHandles.exists_isHandleLevel
/-- info: 'TopComb.LowestHandles.exists_isHandleLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowestHandles.exists_isHandleLevel
