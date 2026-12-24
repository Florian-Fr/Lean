module

import TopComb.CechBorel.ClassifyingCohomology
import TopComb.CechBorel.Cofinality
import TopComb.CechBorel.Cohomology
import TopComb.CechBorel.Coinduced
import TopComb.CechBorel.ConnectingLinear
import TopComb.CechBorel.ConnectingNaturality
import TopComb.CechBorel.Cup
import TopComb.CechBorel.CupCommutative
import TopComb.CechBorel.Excision
import TopComb.CechBorel.FibreAction
import TopComb.CechBorel.FixedSequence
import TopComb.CechBorel.FreeNerve
import TopComb.CechBorel.Gysin
import TopComb.CechBorel.GysinCoefficients
import TopComb.CechBorel.GysinSequence
import TopComb.CechBorel.InvariantSubspace
import TopComb.CechBorel.Lifts
import TopComb.CechBorel.Localization
import TopComb.CechBorel.Module
import TopComb.CechBorel.OrbitSpace
import TopComb.CechBorel.OrderedComparison
import TopComb.CechBorel.Ranks
import TopComb.CechBorel.Sequence
import TopComb.CechBorel.TrivialGroup
import TopComb.CechBorel.TupleCochains
import TopComb.CechBorel.TupleCup
import TopComb.CechBorel.TupleOperators
import TopComb.CechBorel.TupleSequence

/-! # Axiom audit of the library: Čech–Borel cohomology

Prints the statements on the Čech–Borel cohomology of `G`-pairs, the cohomology of the nerves of
invariant coverings with equivariant cochains on tuples, used for Chapter VII of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechBorelCohomology.lean`. -/

#check TopComb.CechBorel.Spans
/-- info: 'TopComb.CechBorel.Spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Spans

#check TopComb.CechBorel.Spans.comp
/-- info: 'TopComb.CechBorel.Spans.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Spans.comp

#check TopComb.CechBorel.Spans.mono
/-- info: 'TopComb.CechBorel.Spans.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Spans.mono

#check TopComb.CechBorel.spans_iff_image_mem
/-- info: 'TopComb.CechBorel.spans_iff_image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_iff_image_mem

#check TopComb.CechBorel.Carries
/-- info: 'TopComb.CechBorel.Carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Carries

#check TopComb.CechBorel.Carries.spans
/-- info: 'TopComb.CechBorel.Carries.spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Carries.spans

#check TopComb.CechBorel.Carries.comp
/-- info: 'TopComb.CechBorel.Carries.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Carries.comp

#check TopComb.CechBorel.Carries.id_of_le
/-- info: 'TopComb.CechBorel.Carries.id_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Carries.id_of_le

#check TopComb.CechBorel.Tuple
/-- info: 'TopComb.CechBorel.Tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Tuple

#check TopComb.CechBorel.Tuple.comp
/-- info: 'TopComb.CechBorel.Tuple.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Tuple.comp

#check TopComb.CechBorel.tupleSet
/-- info: 'TopComb.CechBorel.tupleSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSet

#check TopComb.CechBorel.tupleSetMap
/-- info: 'TopComb.CechBorel.tupleSetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSetMap

#check TopComb.CechBorel.cochains
/-- info: 'TopComb.CechBorel.cochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochains

#check TopComb.CechBorel.cochains_smul
/-- info: 'TopComb.CechBorel.cochains_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochains_smul

#check TopComb.CechBorel.cochains_eq_zero
/-- info: 'TopComb.CechBorel.cochains_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochains_eq_zero

#check TopComb.CechBorel.coboundary
/-- info: 'TopComb.CechBorel.coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary

#check TopComb.CechBorel.coboundary_apply
/-- info: 'TopComb.CechBorel.coboundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_apply

#check TopComb.CechBorel.value
/-- info: 'TopComb.CechBorel.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.value

#check TopComb.CechBorel.value_of_spans
/-- info: 'TopComb.CechBorel.value_of_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.value_of_spans

#check TopComb.CechBorel.value_eq_zero
/-- info: 'TopComb.CechBorel.value_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.value_eq_zero

#check TopComb.CechBorel.evalChain
/-- info: 'TopComb.CechBorel.evalChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain

#check TopComb.CechBorel.evalChain_single
/-- info: 'TopComb.CechBorel.evalChain_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_single

#check TopComb.CechBorel.evalChain_tupleBoundary_single
/-- info: 'TopComb.CechBorel.evalChain_tupleBoundary_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_tupleBoundary_single

#check TopComb.CechBorel.coboundary_coboundary
/-- info: 'TopComb.CechBorel.coboundary_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_coboundary

#check TopComb.CechBorel.cochainComplex
/-- info: 'TopComb.CechBorel.cochainComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainComplex

#check TopComb.CechBorel.cochainComplex_d
/-- info: 'TopComb.CechBorel.cochainComplex_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainComplex_d

#check TopComb.CechBorel.tupleCohomology
/-- info: 'TopComb.CechBorel.tupleCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomology

#check TopComb.CechBorel.cocycles
/-- info: 'TopComb.CechBorel.cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycles

#check TopComb.CechBorel.mem_cocycles
/-- info: 'TopComb.CechBorel.mem_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_cocycles

#check TopComb.CechBorel.cochainComplex_d_apply
/-- info: 'TopComb.CechBorel.cochainComplex_d_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainComplex_d_apply

#check TopComb.CechBorel.next_nat
/-- info: 'TopComb.CechBorel.next_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.next_nat

#check TopComb.CechBorel.cocyclesToKer
/-- info: 'TopComb.CechBorel.cocyclesToKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocyclesToKer

#check TopComb.CechBorel.cocycleClass
/-- info: 'TopComb.CechBorel.cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass

#check TopComb.CechBorel.cocycleClass_apply
/-- info: 'TopComb.CechBorel.cocycleClass_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_apply

#check TopComb.CechBorel.homologyπ_moduleCatCyclesMk
/-- info: 'TopComb.CechBorel.homologyπ_moduleCatCyclesMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.homologyπ_moduleCatCyclesMk

#check TopComb.CechBorel.exists_cocycleClass
/-- info: 'TopComb.CechBorel.exists_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_cocycleClass

#check TopComb.CechBorel.cocycleClass_surjective
/-- info: 'TopComb.CechBorel.cocycleClass_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_surjective

#check TopComb.CechBorel.cocycleClass_succ_eq_zero_iff
/-- info: 'TopComb.CechBorel.cocycleClass_succ_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_succ_eq_zero_iff

#check TopComb.CechBorel.cocycleClass_zero_injective
/-- info: 'TopComb.CechBorel.cocycleClass_zero_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_zero_injective

#check TopComb.CechBorel.cocycleClass_eq_of_sub
/-- info: 'TopComb.CechBorel.cocycleClass_eq_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_eq_of_sub

#check TopComb.CechBorel.cochainsMap
/-- info: 'TopComb.CechBorel.cochainsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainsMap

#check TopComb.CechBorel.coboundary_cochainsMap
/-- info: 'TopComb.CechBorel.coboundary_cochainsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_cochainsMap

#check TopComb.CechBorel.cochainMap
/-- info: 'TopComb.CechBorel.cochainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainMap

#check TopComb.CechBorel.cochainMap_f_apply
/-- info: 'TopComb.CechBorel.cochainMap_f_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainMap_f_apply

#check TopComb.CechBorel.tupleCohomologyMap
/-- info: 'TopComb.CechBorel.tupleCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap

#check TopComb.CechBorel.cocyclesMap
/-- info: 'TopComb.CechBorel.cocyclesMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocyclesMap

#check TopComb.CechBorel.tupleCohomologyMap_cocycleClass
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_cocycleClass

#check TopComb.CechBorel.cochainMap_comp
/-- info: 'TopComb.CechBorel.cochainMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainMap_comp

#check TopComb.CechBorel.cochainMap_id
/-- info: 'TopComb.CechBorel.cochainMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainMap_id

#check TopComb.CechBorel.tupleCohomologyMap_comp
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_comp

#check TopComb.CechBorel.tupleCohomologyMap_id
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_id

#check TopComb.CechBorel.chainMap
/-- info: 'TopComb.CechBorel.chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap

#check TopComb.CechBorel.chainMap_single
/-- info: 'TopComb.CechBorel.chainMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap_single

#check TopComb.CechBorel.chainMap_chainMap
/-- info: 'TopComb.CechBorel.chainMap_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap_chainMap

#check TopComb.CechBorel.tupleBoundary_chainMap
/-- info: 'TopComb.CechBorel.tupleBoundary_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_chainMap

#check TopComb.CechBorel.chainMap_tupleCone
/-- info: 'TopComb.CechBorel.chainMap_tupleCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap_tupleCone

#check TopComb.CechBorel.augmentation
/-- info: 'TopComb.CechBorel.augmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.augmentation

#check TopComb.CechBorel.augmentation_single
/-- info: 'TopComb.CechBorel.augmentation_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.augmentation_single

#check TopComb.CechBorel.tupleBoundary_tupleCone_zero
/-- info: 'TopComb.CechBorel.tupleBoundary_tupleCone_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_tupleCone_zero

#check TopComb.CechBorel.chainsOn
/-- info: 'TopComb.CechBorel.chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainsOn

#check TopComb.CechBorel.single_mem_chainsOn
/-- info: 'TopComb.CechBorel.single_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.single_mem_chainsOn

#check TopComb.CechBorel.mem_of_mem_chainsOn
/-- info: 'TopComb.CechBorel.mem_of_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_of_mem_chainsOn

#check TopComb.CechBorel.map_mem_chainsOn
/-- info: 'TopComb.CechBorel.map_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.map_mem_chainsOn

#check TopComb.CechBorel.eq_on_chainsOn
/-- info: 'TopComb.CechBorel.eq_on_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_on_chainsOn

#check TopComb.CechBorel.tupleBoundary_mem_chainsOn
/-- info: 'TopComb.CechBorel.tupleBoundary_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_mem_chainsOn

#check TopComb.CechBorel.tupleCone_mem_chainsOn
/-- info: 'TopComb.CechBorel.tupleCone_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCone_mem_chainsOn

#check TopComb.CechBorel.chainMap_mem_chainsOn
/-- info: 'TopComb.CechBorel.chainMap_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap_mem_chainsOn

#check TopComb.CechBorel.evalChain_tupleBoundary
/-- info: 'TopComb.CechBorel.evalChain_tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_tupleBoundary

#check TopComb.CechBorel.evalChain_eq_zero
/-- info: 'TopComb.CechBorel.evalChain_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_eq_zero

#check TopComb.CechBorel.evalChain_smul
/-- info: 'TopComb.CechBorel.evalChain_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_smul

#check TopComb.CechBorel.TupleOperator
/-- info: 'TopComb.CechBorel.TupleOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleOperator

#check TopComb.CechBorel.exists_mem_chainsOn
/-- info: 'TopComb.CechBorel.exists_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_mem_chainsOn

#check TopComb.CechBorel.TupleOperator.pull
/-- info: 'TopComb.CechBorel.TupleOperator.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleOperator.pull

#check TopComb.CechBorel.TupleOperator.pull_apply
/-- info: 'TopComb.CechBorel.TupleOperator.pull_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleOperator.pull_apply

#check TopComb.CechBorel.TupleOperator.ofMap
/-- info: 'TopComb.CechBorel.TupleOperator.ofMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleOperator.ofMap

#check TopComb.CechBorel.TupleOperator.pull_ofMap
/-- info: 'TopComb.CechBorel.TupleOperator.pull_ofMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleOperator.pull_ofMap

#check TopComb.CechBorel.carrierHomotopy
/-- info: 'TopComb.CechBorel.carrierHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopy

#check TopComb.CechBorel.carrierHomotopy_zero_single
/-- info: 'TopComb.CechBorel.carrierHomotopy_zero_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopy_zero_single

#check TopComb.CechBorel.carrierHomotopy_succ_single
/-- info: 'TopComb.CechBorel.carrierHomotopy_succ_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopy_succ_single

#check TopComb.CechBorel.carrierHomotopy_mem
/-- info: 'TopComb.CechBorel.carrierHomotopy_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopy_mem

#check TopComb.CechBorel.carrierHomotopy_chainMap
/-- info: 'TopComb.CechBorel.carrierHomotopy_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopy_chainMap

#check TopComb.CechBorel.carrierHomotopyLower
/-- info: 'TopComb.CechBorel.carrierHomotopyLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopyLower

#check TopComb.CechBorel.carrierHomotopyLower_tupleBoundary
/-- info: 'TopComb.CechBorel.carrierHomotopyLower_tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carrierHomotopyLower_tupleBoundary

#check TopComb.CechBorel.tupleBoundary_carrierHomotopy
/-- info: 'TopComb.CechBorel.tupleBoundary_carrierHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_carrierHomotopy

#check TopComb.CechBorel.homotopyOperator
/-- info: 'TopComb.CechBorel.homotopyOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.homotopyOperator

#check TopComb.CechBorel.evalChain_tupleBoundary_eq_zero
/-- info: 'TopComb.CechBorel.evalChain_tupleBoundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_tupleBoundary_eq_zero

#check TopComb.CechBorel.evalChain_carrierHomotopyLower
/-- info: 'TopComb.CechBorel.evalChain_carrierHomotopyLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_carrierHomotopyLower

#check TopComb.CechBorel.cocycleClass_pull_eq
/-- info: 'TopComb.CechBorel.cocycleClass_pull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_pull_eq

#check TopComb.CechBorel.Contiguous
/-- info: 'TopComb.CechBorel.Contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Contiguous

#check TopComb.CechBorel.tupleCohomologyMap_eq_of_contiguous
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_eq_of_contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_eq_of_contiguous

#check TopComb.CechBorel.δ_cocycleClass
/-- info: 'TopComb.CechBorel.δ_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.δ_cocycleClass

#check TopComb.CechBorel.shortExact_of_forall
/-- info: 'TopComb.CechBorel.shortExact_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shortExact_of_forall

#check TopComb.CechBorel.restrictMap
/-- info: 'TopComb.CechBorel.restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrictMap

#check TopComb.CechBorel.restrictMap_apply
/-- info: 'TopComb.CechBorel.restrictMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrictMap_apply

#check TopComb.CechBorel.tripleShortComplex
/-- info: 'TopComb.CechBorel.tripleShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleShortComplex

#check TopComb.CechBorel.tripleShortExact
/-- info: 'TopComb.CechBorel.tripleShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleShortExact

#check TopComb.CechBorel.tripleConnecting
/-- info: 'TopComb.CechBorel.tripleConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleConnecting

#check TopComb.CechBorel.tripleConnecting_cocycleClass
/-- info: 'TopComb.CechBorel.tripleConnecting_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleConnecting_cocycleClass

#check TopComb.CechBorel.restrictCohomology
/-- info: 'TopComb.CechBorel.restrictCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrictCohomology

#check TopComb.CechBorel.exact_triple₂
/-- info: 'TopComb.CechBorel.exact_triple₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_triple₂

#check TopComb.CechBorel.exact_triple₃
/-- info: 'TopComb.CechBorel.exact_triple₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_triple₃

#check TopComb.CechBorel.exact_triple₁
/-- info: 'TopComb.CechBorel.exact_triple₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_triple₁

#check TopComb.CechBorel.restrictCohomology_naturality
/-- info: 'TopComb.CechBorel.restrictCohomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrictCohomology_naturality

#check TopComb.CechBorel.tripleConnecting_naturality
/-- info: 'TopComb.CechBorel.tripleConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleConnecting_naturality

#check TopComb.CechBorel.coeffMap
/-- info: 'TopComb.CechBorel.coeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffMap

#check TopComb.CechBorel.coeffMap_apply
/-- info: 'TopComb.CechBorel.coeffMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffMap_apply

#check TopComb.CechBorel.coeffTupleMap
/-- info: 'TopComb.CechBorel.coeffTupleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffTupleMap

#check TopComb.CechBorel.coeffTupleMap_naturality
/-- info: 'TopComb.CechBorel.coeffTupleMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffTupleMap_naturality

#check TopComb.CechBorel.coeffShortComplex
/-- info: 'TopComb.CechBorel.coeffShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffShortComplex

#check TopComb.CechBorel.coeffShortExact
/-- info: 'TopComb.CechBorel.coeffShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffShortExact

#check TopComb.CechBorel.coeffConnecting
/-- info: 'TopComb.CechBorel.coeffConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting

#check TopComb.CechBorel.coeffConnecting_cocycleClass
/-- info: 'TopComb.CechBorel.coeffConnecting_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting_cocycleClass

#check TopComb.CechBorel.exact_coeff₂
/-- info: 'TopComb.CechBorel.exact_coeff₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_coeff₂

#check TopComb.CechBorel.exact_coeff₃
/-- info: 'TopComb.CechBorel.exact_coeff₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_coeff₃

#check TopComb.CechBorel.exact_coeff₁
/-- info: 'TopComb.CechBorel.exact_coeff₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_coeff₁

#check TopComb.CechBorel.coeffConnecting_naturality
/-- info: 'TopComb.CechBorel.coeffConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting_naturality

#check TopComb.CechBorel.pairing_eq_of_eq
/-- info: 'TopComb.CechBorel.pairing_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairing_eq_of_eq

#check TopComb.CechBorel.liftPairing
/-- info: 'TopComb.CechBorel.liftPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftPairing

#check TopComb.CechBorel.liftPairing_apply
/-- info: 'TopComb.CechBorel.liftPairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftPairing_apply

#check TopComb.CechBorel.seqProd
/-- info: 'TopComb.CechBorel.seqProd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.seqProd

#check TopComb.CechBorel.seqCob
/-- info: 'TopComb.CechBorel.seqCob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.seqCob

#check TopComb.CechBorel.seqProd_leibniz
/-- info: 'TopComb.CechBorel.seqProd_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.seqProd_leibniz

#check TopComb.CechBorel.CoeffPairing
/-- info: 'TopComb.CechBorel.CoeffPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffPairing

#check TopComb.CechBorel.CupSpans
/-- info: 'TopComb.CechBorel.CupSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CupSpans

#check TopComb.CechBorel.frontPos
/-- info: 'TopComb.CechBorel.frontPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.frontPos

#check TopComb.CechBorel.backPos
/-- info: 'TopComb.CechBorel.backPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.backPos

#check TopComb.CechBorel.cupCochain
/-- info: 'TopComb.CechBorel.cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupCochain

#check TopComb.CechBorel.cupCochain_apply
/-- info: 'TopComb.CechBorel.cupCochain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupCochain_apply

#check TopComb.CechBorel.cupCochain_eq_seqProd
/-- info: 'TopComb.CechBorel.cupCochain_eq_seqProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupCochain_eq_seqProd

#check TopComb.CechBorel.coboundary_eq_seqCob
/-- info: 'TopComb.CechBorel.coboundary_eq_seqCob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_eq_seqCob

#check TopComb.CechBorel.coboundary_cupCochain
/-- info: 'TopComb.CechBorel.coboundary_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_cupCochain

#check TopComb.CechBorel.cupCocycle
/-- info: 'TopComb.CechBorel.cupCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupCocycle

#check TopComb.CechBorel.coe_cupCocycle
/-- info: 'TopComb.CechBorel.coe_cupCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coe_cupCocycle

#check TopComb.CechBorel.cocycleClass_cupCocycle_left
/-- info: 'TopComb.CechBorel.cocycleClass_cupCocycle_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_cupCocycle_left

#check TopComb.CechBorel.cocycleClass_cupCocycle_right
/-- info: 'TopComb.CechBorel.cocycleClass_cupCocycle_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_cupCocycle_right

#check TopComb.CechBorel.cupClass
/-- info: 'TopComb.CechBorel.cupClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupClass

#check TopComb.CechBorel.cupClass_apply
/-- info: 'TopComb.CechBorel.cupClass_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupClass_apply

#check TopComb.CechBorel.cupClass_eq_zero_left
/-- info: 'TopComb.CechBorel.cupClass_eq_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupClass_eq_zero_left

#check TopComb.CechBorel.cupClass_eq_zero_right
/-- info: 'TopComb.CechBorel.cupClass_eq_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupClass_eq_zero_right

#check TopComb.CechBorel.tupleCohomologyCup
/-- info: 'TopComb.CechBorel.tupleCohomologyCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup

#check TopComb.CechBorel.tupleCohomologyCup_cocycleClass
/-- info: 'TopComb.CechBorel.tupleCohomologyCup_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup_cocycleClass

#check TopComb.CechBorel.tupleCohomologyCup_naturality
/-- info: 'TopComb.CechBorel.tupleCohomologyCup_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup_naturality

#check TopComb.CechBorel.tupleCohomologyCup_assoc
/-- info: 'TopComb.CechBorel.tupleCohomologyCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup_assoc

#check TopComb.CechBorel.constCocycle
/-- info: 'TopComb.CechBorel.constCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constCocycle

#check TopComb.CechBorel.one_tupleCohomologyCup
/-- info: 'TopComb.CechBorel.one_tupleCohomologyCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.one_tupleCohomologyCup

#check TopComb.CechBorel.tupleCohomologyCup_one
/-- info: 'TopComb.CechBorel.tupleCohomologyCup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup_one

#check TopComb.CechBorel.CoeffHom
/-- info: 'TopComb.CechBorel.CoeffHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom

#check TopComb.CechBorel.CoeffHom.id
/-- info: 'TopComb.CechBorel.CoeffHom.id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom.id

#check TopComb.CechBorel.CoeffHom.comp
/-- info: 'TopComb.CechBorel.CoeffHom.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom.comp

#check TopComb.CechBorel.trivialCoeff
/-- info: 'TopComb.CechBorel.trivialCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialCoeff

#check TopComb.CechBorel.CoeffHom.ofTrivial
/-- info: 'TopComb.CechBorel.CoeffHom.ofTrivial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom.ofTrivial

#check TopComb.CechBorel.borelNerve
/-- info: 'TopComb.CechBorel.borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelNerve

#check TopComb.CechBorel.mem_borelNerve
/-- info: 'TopComb.CechBorel.mem_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_borelNerve

#check TopComb.CechBorel.spans_borelNerve
/-- info: 'TopComb.CechBorel.spans_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_borelNerve

#check TopComb.CechBorel.borelNerve_mono
/-- info: 'TopComb.CechBorel.borelNerve_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelNerve_mono

#check TopComb.CechBorel.spans_borelNerve_smul
/-- info: 'TopComb.CechBorel.spans_borelNerve_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_borelNerve_smul

#check TopComb.CechBorel.borelVertex_smul_eq_iff
/-- info: 'TopComb.CechBorel.borelVertex_smul_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelVertex_smul_eq_iff

#check TopComb.CechBorel.nerveCohomology
/-- info: 'TopComb.CechBorel.nerveCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveCohomology

#check TopComb.CechBorel.IsBorelProjection
/-- info: 'TopComb.CechBorel.IsBorelProjection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection

#check TopComb.CechBorel.isBorelProjection_id
/-- info: 'TopComb.CechBorel.isBorelProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isBorelProjection_id

#check TopComb.CechBorel.IsBorelProjection.comp
/-- info: 'TopComb.CechBorel.IsBorelProjection.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection.comp

#check TopComb.CechBorel.exists_isBorelProjection
/-- info: 'TopComb.CechBorel.exists_isBorelProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isBorelProjection

#check TopComb.CechBorel.IsBorelProjection.map_borelVertex_smul
/-- info: 'TopComb.CechBorel.IsBorelProjection.map_borelVertex_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection.map_borelVertex_smul

#check TopComb.CechBorel.IsBorelProjection.contiguous
/-- info: 'TopComb.CechBorel.IsBorelProjection.contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection.contiguous

#check TopComb.CechBorel.IsBorelProjection.carries
/-- info: 'TopComb.CechBorel.IsBorelProjection.carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection.carries

#check TopComb.CechBorel.nerveMap
/-- info: 'TopComb.CechBorel.nerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap

#check TopComb.CechBorel.nerveMap_eq
/-- info: 'TopComb.CechBorel.nerveMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_eq

#check TopComb.CechBorel.nerveMap_comp
/-- info: 'TopComb.CechBorel.nerveMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_comp

#check TopComb.CechBorel.nerveMap_id
/-- info: 'TopComb.CechBorel.nerveMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_id

#check TopComb.CechBorel.smul_preimage_along
/-- info: 'TopComb.CechBorel.smul_preimage_along' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_preimage_along

#check TopComb.CechBorel.isBorelProjection_projection
/-- info: 'TopComb.CechBorel.isBorelProjection_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isBorelProjection_projection

#check TopComb.CechBorel.cohomologyInDiagram
/-- info: 'TopComb.CechBorel.cohomologyInDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInDiagram

#check TopComb.CechBorel.cohomologyIn
/-- info: 'TopComb.CechBorel.cohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyIn

#check TopComb.CechBorel.cohomology
/-- info: 'TopComb.CechBorel.cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomology

#check TopComb.CechBorel.toCohomologyIn
/-- info: 'TopComb.CechBorel.toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn

#check TopComb.CechBorel.cohomologyInDiagram_map
/-- info: 'TopComb.CechBorel.cohomologyInDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInDiagram_map

#check TopComb.CechBorel.nerveMap_toCohomologyIn
/-- info: 'TopComb.CechBorel.nerveMap_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_toCohomologyIn

#check TopComb.CechBorel.cohomologyIn_hom_ext
/-- info: 'TopComb.CechBorel.cohomologyIn_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyIn_hom_ext

#check TopComb.CechBorel.exists_toCohomologyIn_eq
/-- info: 'TopComb.CechBorel.exists_toCohomologyIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCohomologyIn_eq

#check TopComb.CechBorel.comapAlong
/-- info: 'TopComb.CechBorel.comapAlong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.comapAlong

#check TopComb.CechBorel.exists_isBorelProjection_comapAlong
/-- info: 'TopComb.CechBorel.exists_isBorelProjection_comapAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isBorelProjection_comapAlong

#check TopComb.CechBorel.nerveMap_toCohomologyIn_eq
/-- info: 'TopComb.CechBorel.nerveMap_toCohomologyIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_toCohomologyIn_eq

#check TopComb.CechBorel.cohomologyInMap
/-- info: 'TopComb.CechBorel.cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap

#check TopComb.CechBorel.toCohomologyIn_cohomologyInMap
/-- info: 'TopComb.CechBorel.toCohomologyIn_cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_cohomologyInMap

#check TopComb.CechBorel.cohomologyInMap_id
/-- info: 'TopComb.CechBorel.cohomologyInMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_id

#check TopComb.CechBorel.cohomologyInMap_comp
/-- info: 'TopComb.CechBorel.cohomologyInMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_comp

#check TopComb.CechBorel.nerveMap_restrict
/-- info: 'TopComb.CechBorel.nerveMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_restrict

#check TopComb.CechBorel.nerveConnecting
/-- info: 'TopComb.CechBorel.nerveConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveConnecting

#check TopComb.CechBorel.nerveMap_connecting
/-- info: 'TopComb.CechBorel.nerveMap_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_connecting

#check TopComb.CechBorel.nerveCoeffMap
/-- info: 'TopComb.CechBorel.nerveCoeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveCoeffMap

#check TopComb.CechBorel.nerveMap_coeffMap
/-- info: 'TopComb.CechBorel.nerveMap_coeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_coeffMap

#check TopComb.CechBorel.CoeffExact
/-- info: 'TopComb.CechBorel.CoeffExact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffExact

#check TopComb.CechBorel.nerveCoeffConnecting
/-- info: 'TopComb.CechBorel.nerveCoeffConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveCoeffConnecting

#check TopComb.CechBorel.nerveMap_coeffConnecting
/-- info: 'TopComb.CechBorel.nerveMap_coeffConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_coeffConnecting

#check TopComb.CechBorel.cohomologyInDiagramRestrict
/-- info: 'TopComb.CechBorel.cohomologyInDiagramRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInDiagramRestrict

#check TopComb.CechBorel.cohomologyInRestrict
/-- info: 'TopComb.CechBorel.cohomologyInRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInRestrict

#check TopComb.CechBorel.toCohomologyIn_restrict
/-- info: 'TopComb.CechBorel.toCohomologyIn_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_restrict

#check TopComb.CechBorel.cohomologyInMap_eq_restrict
/-- info: 'TopComb.CechBorel.cohomologyInMap_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_eq_restrict

#check TopComb.CechBorel.cohomologyInDiagramConnecting
/-- info: 'TopComb.CechBorel.cohomologyInDiagramConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInDiagramConnecting

#check TopComb.CechBorel.cohomologyInConnecting
/-- info: 'TopComb.CechBorel.cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInConnecting

#check TopComb.CechBorel.toCohomologyIn_connecting
/-- info: 'TopComb.CechBorel.toCohomologyIn_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_connecting

#check TopComb.CechBorel.exact_restrict_restrict
/-- info: 'TopComb.CechBorel.exact_restrict_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_restrict_restrict

#check TopComb.CechBorel.exact_restrict_connecting
/-- info: 'TopComb.CechBorel.exact_restrict_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_restrict_connecting

#check TopComb.CechBorel.exact_connecting_restrict
/-- info: 'TopComb.CechBorel.exact_connecting_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_connecting_restrict

#check TopComb.CechBorel.cohomologyInConnecting_naturality
/-- info: 'TopComb.CechBorel.cohomologyInConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInConnecting_naturality

#check TopComb.CechBorel.cohomologyInRestrict_naturality
/-- info: 'TopComb.CechBorel.cohomologyInRestrict_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInRestrict_naturality

#check TopComb.CechBorel.exact_pair₂
/-- info: 'TopComb.CechBorel.exact_pair₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_pair₂

#check TopComb.CechBorel.exact_pair₃
/-- info: 'TopComb.CechBorel.exact_pair₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_pair₃

#check TopComb.CechBorel.exact_pair₁
/-- info: 'TopComb.CechBorel.exact_pair₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_pair₁

#check TopComb.CechBorel.coeffDiagramMap
/-- info: 'TopComb.CechBorel.coeffDiagramMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffDiagramMap

#check TopComb.CechBorel.coeffCohomologyMap
/-- info: 'TopComb.CechBorel.coeffCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap

#check TopComb.CechBorel.toCohomologyIn_coeffCohomologyMap
/-- info: 'TopComb.CechBorel.toCohomologyIn_coeffCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_coeffCohomologyMap

#check TopComb.CechBorel.cohomologyInMap_eq_coeffCohomologyMap
/-- info: 'TopComb.CechBorel.cohomologyInMap_eq_coeffCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_eq_coeffCohomologyMap

#check TopComb.CechBorel.coeffDiagramConnecting
/-- info: 'TopComb.CechBorel.coeffDiagramConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffDiagramConnecting

#check TopComb.CechBorel.coeffCohomologyConnecting
/-- info: 'TopComb.CechBorel.coeffCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyConnecting

#check TopComb.CechBorel.toCohomologyIn_coeffConnecting
/-- info: 'TopComb.CechBorel.toCohomologyIn_coeffConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_coeffConnecting

#check TopComb.CechBorel.exact_coeff_coeff
/-- info: 'TopComb.CechBorel.exact_coeff_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_coeff_coeff

#check TopComb.CechBorel.exact_coeff_connecting
/-- info: 'TopComb.CechBorel.exact_coeff_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_coeff_connecting

#check TopComb.CechBorel.exact_connecting_coeff
/-- info: 'TopComb.CechBorel.exact_connecting_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_connecting_coeff

#check TopComb.CechBorel.cupSpans_borelNerve
/-- info: 'TopComb.CechBorel.cupSpans_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupSpans_borelNerve

#check TopComb.CechBorel.nerveCup
/-- info: 'TopComb.CechBorel.nerveCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveCup

#check TopComb.CechBorel.nerveMap_nerveCup
/-- info: 'TopComb.CechBorel.nerveMap_nerveCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_nerveCup

#check TopComb.CechBorel.cohomologyInDiagram_map_nerveCup
/-- info: 'TopComb.CechBorel.cohomologyInDiagram_map_nerveCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInDiagram_map_nerveCup

#check TopComb.CechBorel.cup
/-- info: 'TopComb.CechBorel.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup

#check TopComb.CechBorel.cup_toCohomologyIn
/-- info: 'TopComb.CechBorel.cup_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_toCohomologyIn

#check TopComb.CechBorel.exists_toCohomologyIn_eq_of_refines
/-- info: 'TopComb.CechBorel.exists_toCohomologyIn_eq_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCohomologyIn_eq_of_refines

#check TopComb.CechBorel.exists_toCohomologyIn_eq₂
/-- info: 'TopComb.CechBorel.exists_toCohomologyIn_eq₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCohomologyIn_eq₂

#check TopComb.CechBorel.cohomologyInMap_cup
/-- info: 'TopComb.CechBorel.cohomologyInMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_cup

#check TopComb.CechBorel.cup_assoc
/-- info: 'TopComb.CechBorel.cup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_assoc

#check TopComb.CechBorel.not_spans_borelNerve_empty
/-- info: 'TopComb.CechBorel.not_spans_borelNerve_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.not_spans_borelNerve_empty

#check TopComb.CechBorel.constClass
/-- info: 'TopComb.CechBorel.constClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constClass

#check TopComb.CechBorel.topCovering
/-- info: 'TopComb.CechBorel.topCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.topCovering

#check TopComb.CechBorel.unitClass
/-- info: 'TopComb.CechBorel.unitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitClass

#check TopComb.CechBorel.nerveMap_constClass
/-- info: 'TopComb.CechBorel.nerveMap_constClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_constClass

#check TopComb.CechBorel.toCohomologyIn_constClass
/-- info: 'TopComb.CechBorel.toCohomologyIn_constClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_constClass

#check TopComb.CechBorel.one_cup
/-- info: 'TopComb.CechBorel.one_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.one_cup

#check TopComb.CechBorel.cup_one
/-- info: 'TopComb.CechBorel.cup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_one

#check TopComb.CechBorel.scalarPairing
/-- info: 'TopComb.CechBorel.scalarPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.scalarPairing

#check TopComb.CechBorel.scalarPairing_apply
/-- info: 'TopComb.CechBorel.scalarPairing_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.scalarPairing_apply

#check TopComb.CechBorel.CoeffPairing.restrict
/-- info: 'TopComb.CechBorel.CoeffPairing.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffPairing.restrict

#check TopComb.CechBorel.CoeffHom.restrict
/-- info: 'TopComb.CechBorel.CoeffHom.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom.restrict

#check TopComb.CechBorel.classifyingCohomology
/-- info: 'TopComb.CechBorel.classifyingCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCohomology

#check TopComb.CechBorel.classifyingCup
/-- info: 'TopComb.CechBorel.classifyingCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCup

#check TopComb.CechBorel.classifyingOne
/-- info: 'TopComb.CechBorel.classifyingOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingOne

#check TopComb.CechBorel.fromPoint
/-- info: 'TopComb.CechBorel.fromPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromPoint

#check TopComb.CechBorel.fromPoint_one
/-- info: 'TopComb.CechBorel.fromPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromPoint_one

#check TopComb.CechBorel.fromPoint_cup
/-- info: 'TopComb.CechBorel.fromPoint_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromPoint_cup

#check TopComb.CechBorel.act
/-- info: 'TopComb.CechBorel.act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act

#check TopComb.CechBorel.act_apply
/-- info: 'TopComb.CechBorel.act_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_apply

#check TopComb.CechBorel.one_act
/-- info: 'TopComb.CechBorel.one_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.one_act

#check TopComb.CechBorel.act_act
/-- info: 'TopComb.CechBorel.act_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_act

#check TopComb.CechBorel.act_cup
/-- info: 'TopComb.CechBorel.act_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_cup

#check TopComb.CechBorel.cohomologyInMap_act
/-- info: 'TopComb.CechBorel.cohomologyInMap_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_act

#check TopComb.CechBorel.fibreMap
/-- info: 'TopComb.CechBorel.fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreMap

#check TopComb.CechBorel.fibreMap_cup
/-- info: 'TopComb.CechBorel.fibreMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreMap_cup

#check TopComb.CechBorel.VertexEquiv
/-- info: 'TopComb.CechBorel.VertexEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.VertexEquiv

#check TopComb.CechBorel.smul_eq_of_subsingleton
/-- info: 'TopComb.CechBorel.smul_eq_of_subsingleton' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_eq_of_subsingleton

#check TopComb.CechBorel.orderedToTupleHom
/-- info: 'TopComb.CechBorel.orderedToTupleHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTupleHom

#check TopComb.CechBorel.orderedToTupleHom_apply
/-- info: 'TopComb.CechBorel.orderedToTupleHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTupleHom_apply

#check TopComb.CechBorel.coboundary_orderedToTupleHom
/-- info: 'TopComb.CechBorel.coboundary_orderedToTupleHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_orderedToTupleHom

#check TopComb.CechBorel.tupleToOrderedAbs
/-- info: 'TopComb.CechBorel.tupleToOrderedAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedAbs

#check TopComb.CechBorel.tupleToOrderedAbs_single
/-- info: 'TopComb.CechBorel.tupleToOrderedAbs_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedAbs_single

#check TopComb.CechBorel.spans_symm
/-- info: 'TopComb.CechBorel.spans_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_symm

#check TopComb.CechBorel.spans_symm_rel
/-- info: 'TopComb.CechBorel.spans_symm_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_symm_rel

#check TopComb.CechBorel.tupleToOrderedAbs_comp_incl_proj
/-- info: 'TopComb.CechBorel.tupleToOrderedAbs_comp_incl_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedAbs_comp_incl_proj

#check TopComb.CechBorel.tupleToOrderedCochain
/-- info: 'TopComb.CechBorel.tupleToOrderedCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedCochain

#check TopComb.CechBorel.cochainHom_tupleToOrderedCochain
/-- info: 'TopComb.CechBorel.cochainHom_tupleToOrderedCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainHom_tupleToOrderedCochain

#check TopComb.CechBorel.tupleToOrderedCochain_single
/-- info: 'TopComb.CechBorel.tupleToOrderedCochain_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedCochain_single

#check TopComb.CechBorel.value_add_trivialCoeff
/-- info: 'TopComb.CechBorel.value_add_trivialCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.value_add_trivialCoeff

#check TopComb.CechBorel.value_smul_trivialCoeff
/-- info: 'TopComb.CechBorel.value_smul_trivialCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.value_smul_trivialCoeff

#check TopComb.CechBorel.tupleToOrderedHom
/-- info: 'TopComb.CechBorel.tupleToOrderedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedHom

#check TopComb.CechBorel.cochainHom_tupleToOrderedHom
/-- info: 'TopComb.CechBorel.cochainHom_tupleToOrderedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainHom_tupleToOrderedHom

#check TopComb.CechBorel.tupleToOrderedHom_single
/-- info: 'TopComb.CechBorel.tupleToOrderedHom_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedHom_single

#check TopComb.CechBorel.d_comp_tupleToOrderedHom
/-- info: 'TopComb.CechBorel.d_comp_tupleToOrderedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.d_comp_tupleToOrderedHom

#check TopComb.CechBorel.tupleToOrderedHom_orderedToTupleHom
/-- info: 'TopComb.CechBorel.tupleToOrderedHom_orderedToTupleHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedHom_orderedToTupleHom

#check TopComb.CechBorel.orderedToTuple
/-- info: 'TopComb.CechBorel.orderedToTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTuple

#check TopComb.CechBorel.tupleToOrdered
/-- info: 'TopComb.CechBorel.tupleToOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrdered

#check TopComb.CechBorel.orderedToTuple_tupleToOrdered
/-- info: 'TopComb.CechBorel.orderedToTuple_tupleToOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTuple_tupleToOrdered

#check TopComb.CechBorel.sortLinear
/-- info: 'TopComb.CechBorel.sortLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortLinear

#check TopComb.CechBorel.sortLinear_single
/-- info: 'TopComb.CechBorel.sortLinear_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortLinear_single

#check TopComb.CechBorel.chainMap_symm_mem_chainsOn
/-- info: 'TopComb.CechBorel.chainMap_symm_mem_chainsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.chainMap_symm_mem_chainsOn

#check TopComb.CechBorel.sortLinear_mem
/-- info: 'TopComb.CechBorel.sortLinear_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortLinear_mem

#check TopComb.CechBorel.image_mem_of_spans
/-- info: 'TopComb.CechBorel.image_mem_of_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.image_mem_of_spans

#check TopComb.CechBorel.tupleBoundary_sortLinear
/-- info: 'TopComb.CechBorel.tupleBoundary_sortLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_sortLinear

#check TopComb.CechBorel.sortLinear_zero
/-- info: 'TopComb.CechBorel.sortLinear_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortLinear_zero

#check TopComb.CechBorel.sortOperator
/-- info: 'TopComb.CechBorel.sortOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortOperator

#check TopComb.CechBorel.evalChain_sortLinear
/-- info: 'TopComb.CechBorel.evalChain_sortLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_sortLinear

#check TopComb.CechBorel.orderedToTupleHom_tupleToOrderedHom
/-- info: 'TopComb.CechBorel.orderedToTupleHom_tupleToOrderedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTupleHom_tupleToOrderedHom

#check TopComb.CechBorel.sortCocycle
/-- info: 'TopComb.CechBorel.sortCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sortCocycle

#check TopComb.CechBorel.tupleToOrdered_orderedToTuple_cocycleClass
/-- info: 'TopComb.CechBorel.tupleToOrdered_orderedToTuple_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrdered_orderedToTuple_cocycleClass

#check TopComb.CechBorel.orderedTupleIso
/-- info: 'TopComb.CechBorel.orderedTupleIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedTupleIso

#check TopComb.CechBorel.orderedTupleIso_hom_cocycleClass
/-- info: 'TopComb.CechBorel.orderedTupleIso_hom_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedTupleIso_hom_cocycleClass

#check TopComb.CechBorel.d_tupleToOrderedHom_eq_zero
/-- info: 'TopComb.CechBorel.d_tupleToOrderedHom_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.d_tupleToOrderedHom_eq_zero

#check TopComb.CechBorel.orderedTupleIso_naturality
/-- info: 'TopComb.CechBorel.orderedTupleIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedTupleIso_naturality

#check TopComb.CechBorel.tupleEval_tupleToOrderedHom
/-- info: 'TopComb.CechBorel.tupleEval_tupleToOrderedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleEval_tupleToOrderedHom

#check TopComb.CechBorel.tupleToOrderedHom_cupCochain
/-- info: 'TopComb.CechBorel.tupleToOrderedHom_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleToOrderedHom_cupCochain

#check TopComb.CechBorel.orderedTupleIso_cup
/-- info: 'TopComb.CechBorel.orderedTupleIso_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedTupleIso_cup

#check TopComb.CechBorel.trivialVertexEquiv
/-- info: 'TopComb.CechBorel.trivialVertexEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialVertexEquiv

#check TopComb.CechBorel.vertexEquiv_borelNerve
/-- info: 'TopComb.CechBorel.vertexEquiv_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.vertexEquiv_borelNerve

#check TopComb.CechBorel.trivialNerveIso
/-- info: 'TopComb.CechBorel.trivialNerveIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialNerveIso

#check TopComb.CechBorel.trivialNerveIso_naturality
/-- info: 'TopComb.CechBorel.trivialNerveIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialNerveIso_naturality

#check TopComb.CechBorel.subsingletonIso
/-- info: 'TopComb.CechBorel.subsingletonIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingletonIso

#check TopComb.CechBorel.toCohomologyIn_subsingletonIso
/-- info: 'TopComb.CechBorel.toCohomologyIn_subsingletonIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_subsingletonIso

#check TopComb.CechBorel.subsingletonIso_naturality
/-- info: 'TopComb.CechBorel.subsingletonIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingletonIso_naturality

#check TopComb.CechBorel.subsingletonIso_cup
/-- info: 'TopComb.CechBorel.subsingletonIso_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingletonIso_cup

#check TopComb.CechBorel.trivialGroupIso
/-- info: 'TopComb.CechBorel.trivialGroupIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso

#check TopComb.CechBorel.trivialGroupIso_naturality
/-- info: 'TopComb.CechBorel.trivialGroupIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_naturality

#check TopComb.CechBorel.trivialGroupIso_cup
/-- info: 'TopComb.CechBorel.trivialGroupIso_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_cup

#check TopComb.CechBorel.toCech
/-- info: 'TopComb.CechBorel.toCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech

#check TopComb.CechBorel.evalChain_carrierHomotopyLower_of_mem
/-- info: 'TopComb.CechBorel.evalChain_carrierHomotopyLower_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalChain_carrierHomotopyLower_of_mem

#check TopComb.CechBorel.cocycleClass_pull_eq_of_carried
/-- info: 'TopComb.CechBorel.cocycleClass_pull_eq_of_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_pull_eq_of_carried

#check TopComb.CechBorel.vertexComap
/-- info: 'TopComb.CechBorel.vertexComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.vertexComap

#check TopComb.CechBorel.spans_vertexComap
/-- info: 'TopComb.CechBorel.spans_vertexComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_vertexComap

#check TopComb.CechBorel.carries_vertexComap
/-- info: 'TopComb.CechBorel.carries_vertexComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carries_vertexComap

#check TopComb.CechBorel.isIso_tupleCohomologyMap_vertexComap
/-- info: 'TopComb.CechBorel.isIso_tupleCohomologyMap_vertexComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_tupleCohomologyMap_vertexComap

#check TopComb.CechBorel.tupleCohomologyMap_comp_eq
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_comp_eq

#check TopComb.CechBorel.isIso_tupleCohomologyMap_of_retraction
/-- info: 'TopComb.CechBorel.isIso_tupleCohomologyMap_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_tupleCohomologyMap_of_retraction

#check TopComb.CechBorel.meetVertices
/-- info: 'TopComb.CechBorel.meetVertices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.meetVertices

#check TopComb.CechBorel.subspaceCovering
/-- info: 'TopComb.CechBorel.subspaceCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subspaceCovering

#check TopComb.CechBorel.exists_isBorelProjection_subspaceCovering
/-- info: 'TopComb.CechBorel.exists_isBorelProjection_subspaceCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isBorelProjection_subspaceCovering

#check TopComb.CechBorel.meetTraceVertex
/-- info: 'TopComb.CechBorel.meetTraceVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.meetTraceVertex

#check TopComb.CechBorel.meetTraceVertex_smul
/-- info: 'TopComb.CechBorel.meetTraceVertex_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.meetTraceVertex_smul

#check TopComb.CechBorel.contiguous_borelNerve
/-- info: 'TopComb.CechBorel.contiguous_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.contiguous_borelNerve

#check TopComb.CechBorel.Contiguous.carries_left
/-- info: 'TopComb.CechBorel.Contiguous.carries_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Contiguous.carries_left

#check TopComb.CechBorel.isIso_nerveMap_subspaceCovering
/-- info: 'TopComb.CechBorel.isIso_nerveMap_subspaceCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_nerveMap_subspaceCovering

#check TopComb.CechBorel.nerveMap_nerveMap_apply
/-- info: 'TopComb.CechBorel.nerveMap_nerveMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_nerveMap_apply

#check TopComb.CechBorel.exists_refines_nerveMap_eq_zero
/-- info: 'TopComb.CechBorel.exists_refines_nerveMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_refines_nerveMap_eq_zero

#check TopComb.CechBorel.toCohomologyIn_eq_zero_of_subspace
/-- info: 'TopComb.CechBorel.toCohomologyIn_eq_zero_of_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_eq_zero_of_subspace

#check TopComb.CechBorel.isIso_restrictSubspace
/-- info: 'TopComb.CechBorel.isIso_restrictSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_restrictSubspace

#check TopComb.CechBorel.exists_triple_lift
/-- info: 'TopComb.CechBorel.exists_triple_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_triple_lift

#check TopComb.CechBorel.tripleConnecting_cup
/-- info: 'TopComb.CechBorel.tripleConnecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleConnecting_cup

#check TopComb.CechBorel.exists_coeff_lift
/-- info: 'TopComb.CechBorel.exists_coeff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_coeff_lift

#check TopComb.CechBorel.coeffConnecting_cup
/-- info: 'TopComb.CechBorel.coeffConnecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting_cup

#check TopComb.CechBorel.exists_toCohomologyIn_eq_pair
/-- info: 'TopComb.CechBorel.exists_toCohomologyIn_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCohomologyIn_eq_pair

#check TopComb.CechBorel.connecting_cup
/-- info: 'TopComb.CechBorel.connecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.connecting_cup

#check TopComb.CechBorel.coeffCohomologyConnecting_cup
/-- info: 'TopComb.CechBorel.coeffCohomologyConnecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyConnecting_cup

#check TopComb.CechBorel.restrict_fromPoint
/-- info: 'TopComb.CechBorel.restrict_fromPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_fromPoint

#check TopComb.CechBorel.connecting_act
/-- info: 'TopComb.CechBorel.connecting_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.connecting_act

#check TopComb.CechBorel.coeffConnecting_act
/-- info: 'TopComb.CechBorel.coeffConnecting_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting_act

#check TopComb.CechBorel.revSign
/-- info: 'TopComb.CechBorel.revSign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revSign

#check TopComb.CechBorel.revSign_mul_self
/-- info: 'TopComb.CechBorel.revSign_mul_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revSign_mul_self

#check TopComb.CechBorel.revSign_add
/-- info: 'TopComb.CechBorel.revSign_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revSign_add

#check TopComb.CechBorel.revLinear
/-- info: 'TopComb.CechBorel.revLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revLinear

#check TopComb.CechBorel.revLinear_single
/-- info: 'TopComb.CechBorel.revLinear_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revLinear_single

#check TopComb.CechBorel.revLinear_mem
/-- info: 'TopComb.CechBorel.revLinear_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revLinear_mem

#check TopComb.CechBorel.tupleBoundary_revLinear
/-- info: 'TopComb.CechBorel.tupleBoundary_revLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleBoundary_revLinear

#check TopComb.CechBorel.revOperator
/-- info: 'TopComb.CechBorel.revOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revOperator

#check TopComb.CechBorel.Tuple.rev
/-- info: 'TopComb.CechBorel.Tuple.rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Tuple.rev

#check TopComb.CechBorel.revCochain
/-- info: 'TopComb.CechBorel.revCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revCochain

#check TopComb.CechBorel.revCochain_apply
/-- info: 'TopComb.CechBorel.revCochain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revCochain_apply

#check TopComb.CechBorel.coboundary_revCochain
/-- info: 'TopComb.CechBorel.coboundary_revCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_revCochain

#check TopComb.CechBorel.revCocycle
/-- info: 'TopComb.CechBorel.revCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.revCocycle

#check TopComb.CechBorel.cocycleClass_revCocycle
/-- info: 'TopComb.CechBorel.cocycleClass_revCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_revCocycle

#check TopComb.CechBorel.tupleCohomologyCup_comm
/-- info: 'TopComb.CechBorel.tupleCohomologyCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyCup_comm

#check TopComb.CechBorel.cup_comm
/-- info: 'TopComb.CechBorel.cup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_comm

#check TopComb.CechBorel.injective_coeffCohomologyMap_zero
/-- info: 'TopComb.CechBorel.injective_coeffCohomologyMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_coeffCohomologyMap_zero

#check TopComb.CechBorel.unitClass_ne_zero
/-- info: 'TopComb.CechBorel.unitClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitClass_ne_zero

#check TopComb.CechBorel.cohomologyInMap_unitClass
/-- info: 'TopComb.CechBorel.cohomologyInMap_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_unitClass

#check TopComb.CechBorel.injective_toCech_zero
/-- info: 'TopComb.CechBorel.injective_toCech_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_toCech_zero

#check TopComb.CechBorel.injective_kernelToCech_zero
/-- info: 'TopComb.CechBorel.injective_kernelToCech_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_kernelToCech_zero

#check TopComb.CechBorel.act_point
/-- info: 'TopComb.CechBorel.act_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_point

#check TopComb.CechBorel.classifyingCup_assoc
/-- info: 'TopComb.CechBorel.classifyingCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCup_assoc

#check TopComb.CechBorel.classifyingCup_comm
/-- info: 'TopComb.CechBorel.classifyingCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCup_comm

#check TopComb.CechBorel.finrank_cohomology_point_zero
/-- info: 'TopComb.CechBorel.finrank_cohomology_point_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_cohomology_point_zero

#check TopComb.CechBorel.surjective_toCech_point
/-- info: 'TopComb.CechBorel.surjective_toCech_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.surjective_toCech_point

#check TopComb.CechBorel.subsingleton_cohomology_point_succ
/-- info: 'TopComb.CechBorel.subsingleton_cohomology_point_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_cohomology_point_succ

#check TopComb.CechBorel.bijective_toKernelConnecting_point
/-- info: 'TopComb.CechBorel.bijective_toKernelConnecting_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toKernelConnecting_point

#check TopComb.CechBorel.bijective_fromKernelConnecting_point
/-- info: 'TopComb.CechBorel.bijective_fromKernelConnecting_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_fromKernelConnecting_point

#check TopComb.CechBorel.finrank_HBG_and
/-- info: 'TopComb.CechBorel.finrank_HBG_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HBG_and

#check TopComb.CechBorel.finrank_HBG
/-- info: 'TopComb.CechBorel.finrank_HBG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HBG

#check TopComb.CechBorel.bijective_tTwo
/-- info: 'TopComb.CechBorel.bijective_tTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_tTwo

#check TopComb.CechBorel.classifyingCup_one
/-- info: 'TopComb.CechBorel.classifyingCup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCup_one

#check TopComb.CechBorel.classifyingOne_ne_zero
/-- info: 'TopComb.CechBorel.classifyingOne_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingOne_ne_zero

#check TopComb.CechBorel.sOne_ne_zero
/-- info: 'TopComb.CechBorel.sOne_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sOne_ne_zero

#check TopComb.CechBorel.bijective_of_apply_ne_zero
/-- info: 'TopComb.CechBorel.bijective_of_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_apply_ne_zero

#check TopComb.CechBorel.bijective_sOne
/-- info: 'TopComb.CechBorel.bijective_sOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_sOne

#check TopComb.CechBorel.sOne_sq_odd
/-- info: 'TopComb.CechBorel.sOne_sq_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sOne_sq_odd

#check TopComb.CechBorel.bijective_sOne_two
/-- info: 'TopComb.CechBorel.bijective_sOne_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_sOne_two

#check TopComb.CechBorel.sOne_sq_two
/-- info: 'TopComb.CechBorel.sOne_sq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sOne_sq_two

#check TopComb.CechBorel.nerveMap_nerveMap_coeff
/-- info: 'TopComb.CechBorel.nerveMap_nerveMap_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_nerveMap_coeff

#check TopComb.CechBorel.cohomologyInMap_toCohomologyIn
/-- info: 'TopComb.CechBorel.cohomologyInMap_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_toCohomologyIn

#check TopComb.CechBorel.toCohomologyIn_nerveMap
/-- info: 'TopComb.CechBorel.toCohomologyIn_nerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_nerveMap

#check TopComb.CechBorel.isIso_cohomologyInMap_of_cofinal
/-- info: 'TopComb.CechBorel.isIso_cohomologyInMap_of_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_cohomologyInMap_of_cofinal

#check TopComb.CechBorel.coinduced
/-- info: 'TopComb.CechBorel.coinduced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coinduced

#check TopComb.CechBorel.coinduced_apply
/-- info: 'TopComb.CechBorel.coinduced_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coinduced_apply

#check TopComb.CechBorel.evalOne
/-- info: 'TopComb.CechBorel.evalOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalOne

#check TopComb.CechBorel.constCoeff
/-- info: 'TopComb.CechBorel.constCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constCoeff

#check TopComb.CechBorel.isIso_tupleCohomologyMap_evalOne
/-- info: 'TopComb.CechBorel.isIso_tupleCohomologyMap_evalOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_tupleCohomologyMap_evalOne

#check TopComb.CechBorel.smul_eq_one_smul
/-- info: 'TopComb.CechBorel.smul_eq_one_smul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_eq_one_smul

#check TopComb.CechBorel.isIso_nerveMap_evalOne
/-- info: 'TopComb.CechBorel.isIso_nerveMap_evalOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_nerveMap_evalOne

#check TopComb.CechBorel.isIso_shapiro
/-- info: 'TopComb.CechBorel.isIso_shapiro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_shapiro

#check TopComb.CechBorel.shapiroIso
/-- info: 'TopComb.CechBorel.shapiroIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shapiroIso

#check TopComb.CechBorel.const_shapiroIso
/-- info: 'TopComb.CechBorel.const_shapiroIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.const_shapiroIso

#check TopComb.CechBorel.coeffConnecting_cup_right
/-- info: 'TopComb.CechBorel.coeffConnecting_cup_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffConnecting_cup_right

#check TopComb.CechBorel.coeffCohomologyConnecting_naturality
/-- info: 'TopComb.CechBorel.coeffCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyConnecting_naturality

#check TopComb.CechBorel.coeffCohomologyConnecting_cup_right
/-- info: 'TopComb.CechBorel.coeffCohomologyConnecting_cup_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyConnecting_cup_right

#check TopComb.CechBorel.Fp
/-- info: 'TopComb.CechBorel.Fp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.Fp

#check TopComb.CechBorel.finite_of_card
/-- info: 'TopComb.CechBorel.finite_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finite_of_card

#check TopComb.CechBorel.sumCoeff
/-- info: 'TopComb.CechBorel.sumCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sumCoeff

#check TopComb.CechBorel.sumCoeff_apply
/-- info: 'TopComb.CechBorel.sumCoeff_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sumCoeff_apply

#check TopComb.CechBorel.sumKernel
/-- info: 'TopComb.CechBorel.sumKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sumKernel

#check TopComb.CechBorel.kernelIncl
/-- info: 'TopComb.CechBorel.kernelIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelIncl

#check TopComb.CechBorel.coeffExact_sum
/-- info: 'TopComb.CechBorel.coeffExact_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_sum

#check TopComb.CechBorel.sumCoeff_const
/-- info: 'TopComb.CechBorel.sumCoeff_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sumCoeff_const

#check TopComb.CechBorel.constKernel
/-- info: 'TopComb.CechBorel.constKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constKernel

#check TopComb.CechBorel.mul_comm_of_generator
/-- info: 'TopComb.CechBorel.mul_comm_of_generator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mul_comm_of_generator

#check TopComb.CechBorel.diffCoeff
/-- info: 'TopComb.CechBorel.diffCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffCoeff

#check TopComb.CechBorel.coeffExact_const
/-- info: 'TopComb.CechBorel.coeffExact_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_const

#check TopComb.CechBorel.bijective_constKernel_two
/-- info: 'TopComb.CechBorel.bijective_constKernel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_constKernel_two

#check TopComb.CechBorel.pullPoint
/-- info: 'TopComb.CechBorel.pullPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullPoint

#check TopComb.CechBorel.rightPairing
/-- info: 'TopComb.CechBorel.rightPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rightPairing

#check TopComb.CechBorel.scalarPairing_eq_rightPairing
/-- info: 'TopComb.CechBorel.scalarPairing_eq_rightPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.scalarPairing_eq_rightPairing

#check TopComb.CechBorel.smul_empty_subset
/-- info: 'TopComb.CechBorel.smul_empty_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_empty_subset

#check TopComb.CechBorel.cup_pullPoint_connecting
/-- info: 'TopComb.CechBorel.cup_pullPoint_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_pullPoint_connecting

#check TopComb.CechBorel.cup_pullPoint_coeffMap
/-- info: 'TopComb.CechBorel.cup_pullPoint_coeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_pullPoint_coeffMap

#check TopComb.CechBorel.HG
/-- info: 'TopComb.CechBorel.HG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HG

#check TopComb.CechBorel.HBG
/-- info: 'TopComb.CechBorel.HBG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HBG

#check TopComb.CechBorel.HK
/-- info: 'TopComb.CechBorel.HK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HK

#check TopComb.CechBorel.toKernelConnecting
/-- info: 'TopComb.CechBorel.toKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toKernelConnecting

#check TopComb.CechBorel.fromKernelConnecting
/-- info: 'TopComb.CechBorel.fromKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromKernelConnecting

#check TopComb.CechBorel.kernelToCech
/-- info: 'TopComb.CechBorel.kernelToCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech

#check TopComb.CechBorel.diffToKernel
/-- info: 'TopComb.CechBorel.diffToKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffToKernel

#check TopComb.CechBorel.finiteTransfer
/-- info: 'TopComb.CechBorel.finiteTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteTransfer

#check TopComb.CechBorel.transfer
/-- info: 'TopComb.CechBorel.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.transfer

#check TopComb.CechBorel.exact_iso_middle
/-- info: 'TopComb.CechBorel.exact_iso_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_iso_middle

#check TopComb.CechBorel.exact_iso_left
/-- info: 'TopComb.CechBorel.exact_iso_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_iso_left

#check TopComb.CechBorel.exact_iso_right
/-- info: 'TopComb.CechBorel.exact_iso_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_iso_right

#check TopComb.CechBorel.coeffCohomologyMap_comp_apply
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_comp_apply

#check TopComb.CechBorel.bijective_coeffCohomologyMap
/-- info: 'TopComb.CechBorel.bijective_coeffCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_coeffCohomologyMap

#check TopComb.CechBorel.exact_toCech_diff
/-- info: 'TopComb.CechBorel.exact_toCech_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_toCech_diff

#check TopComb.CechBorel.exact_diff_fromKernel
/-- info: 'TopComb.CechBorel.exact_diff_fromKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_diff_fromKernel

#check TopComb.CechBorel.exact_fromKernel_toCech
/-- info: 'TopComb.CechBorel.exact_fromKernel_toCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_fromKernel_toCech

#check TopComb.CechBorel.exact_kernelToCech_transfer
/-- info: 'TopComb.CechBorel.exact_kernelToCech_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_kernelToCech_transfer

#check TopComb.CechBorel.exact_transfer_toKernel
/-- info: 'TopComb.CechBorel.exact_transfer_toKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_transfer_toKernel

#check TopComb.CechBorel.exact_toKernel_kernelToCech
/-- info: 'TopComb.CechBorel.exact_toKernel_kernelToCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_toKernel_kernelToCech

#check TopComb.CechBorel.kernelToCech_constKernel
/-- info: 'TopComb.CechBorel.kernelToCech_constKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech_constKernel

#check TopComb.CechBorel.transfer_toCech
/-- info: 'TopComb.CechBorel.transfer_toCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.transfer_toCech

#check TopComb.CechBorel.bijective_toKernelConnecting
/-- info: 'TopComb.CechBorel.bijective_toKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toKernelConnecting

#check TopComb.CechBorel.bijective_fromKernelConnecting
/-- info: 'TopComb.CechBorel.bijective_fromKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_fromKernelConnecting

#check TopComb.CechBorel.sOne
/-- info: 'TopComb.CechBorel.sOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sOne

#check TopComb.CechBorel.tTwo
/-- info: 'TopComb.CechBorel.tTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tTwo

#check TopComb.CechBorel.sOne_act
/-- info: 'TopComb.CechBorel.sOne_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sOne_act

#check TopComb.CechBorel.tTwo_act
/-- info: 'TopComb.CechBorel.tTwo_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tTwo_act

#check TopComb.CechBorel.diffCoeff_eq_of_two
/-- info: 'TopComb.CechBorel.diffCoeff_eq_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffCoeff_eq_of_two

#check TopComb.CechBorel.exact_gysin_two
/-- info: 'TopComb.CechBorel.exact_gysin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_gysin_two

#check TopComb.CechBorel.exact_gysin_two_transfer
/-- info: 'TopComb.CechBorel.exact_gysin_two_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_gysin_two_transfer

#check TopComb.CechBorel.bijective_t_of_large
/-- info: 'TopComb.CechBorel.bijective_t_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_t_of_large

#check TopComb.CechBorel.cylinder
/-- info: 'TopComb.CechBorel.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylinder

#check TopComb.CechBorel.spans_cylinder
/-- info: 'TopComb.CechBorel.spans_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_cylinder

#check TopComb.CechBorel.carries_fst
/-- info: 'TopComb.CechBorel.carries_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carries_fst

#check TopComb.CechBorel.cylinder_mono
/-- info: 'TopComb.CechBorel.cylinder_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylinder_mono

#check TopComb.CechBorel.carries_cylinder
/-- info: 'TopComb.CechBorel.carries_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carries_cylinder

#check TopComb.CechBorel.cylinderMap
/-- info: 'TopComb.CechBorel.cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylinderMap

#check TopComb.CechBorel.isIso_cylinder_of_subsingleton
/-- info: 'TopComb.CechBorel.isIso_cylinder_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_cylinder_of_subsingleton

#check TopComb.CechBorel.bijective_cylinderMap_coinduced
/-- info: 'TopComb.CechBorel.bijective_cylinderMap_coinduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_cylinderMap_coinduced

#check TopComb.CechBorel.orbitCoeff
/-- info: 'TopComb.CechBorel.orbitCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitCoeff

#check TopComb.CechBorel.orbitCokernel
/-- info: 'TopComb.CechBorel.orbitCokernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitCokernel

#check TopComb.CechBorel.orbitCokernelMap
/-- info: 'TopComb.CechBorel.orbitCokernelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitCokernelMap

#check TopComb.CechBorel.coeffExact_orbitCoeff
/-- info: 'TopComb.CechBorel.coeffExact_orbitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_orbitCoeff

#check TopComb.CechBorel.injective_coeffTupleMap_zero
/-- info: 'TopComb.CechBorel.injective_coeffTupleMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_coeffTupleMap_zero

#check TopComb.CechBorel.bijective_cylinderMap
/-- info: 'TopComb.CechBorel.bijective_cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_cylinderMap

#check TopComb.CechBorel.trivialMap
/-- info: 'TopComb.CechBorel.trivialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialMap

#check TopComb.CechBorel.trivialMap_trivialMap
/-- info: 'TopComb.CechBorel.trivialMap_trivialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialMap_trivialMap

#check TopComb.CechBorel.contiguous_of_eq
/-- info: 'TopComb.CechBorel.contiguous_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.contiguous_of_eq

#check TopComb.CechBorel.trivialMap_comp
/-- info: 'TopComb.CechBorel.trivialMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialMap_comp

#check TopComb.CechBorel.bijective_orbitMap
/-- info: 'TopComb.CechBorel.bijective_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_orbitMap

#check TopComb.CechBorel.freeCovering
/-- info: 'TopComb.CechBorel.freeCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.freeCovering

#check TopComb.CechBorel.isotropyNerve
/-- info: 'TopComb.CechBorel.isotropyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isotropyNerve

#check TopComb.CechBorel.nerveRel_le_isotropyNerve
/-- info: 'TopComb.CechBorel.nerveRel_le_isotropyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveRel_le_isotropyNerve

#check TopComb.CechBorel.spans_nerve_smul
/-- info: 'TopComb.CechBorel.spans_nerve_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_nerve_smul

#check TopComb.CechBorel.spans_isotropyNerve_smul
/-- info: 'TopComb.CechBorel.spans_isotropyNerve_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.spans_isotropyNerve_smul

#check TopComb.CechBorel.eq_one_of_not_spans_isotropyNerve
/-- info: 'TopComb.CechBorel.eq_one_of_not_spans_isotropyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_one_of_not_spans_isotropyNerve

#check TopComb.CechBorel.exists_isBorelProjection_isotropyNerve
/-- info: 'TopComb.CechBorel.exists_isBorelProjection_isotropyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isBorelProjection_isotropyNerve

#check TopComb.CechBorel.IsBorelProjection.carries_nerveRel
/-- info: 'TopComb.CechBorel.IsBorelProjection.carries_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsBorelProjection.carries_nerveRel

#check TopComb.CechBorel.cylinder_nerveRel
/-- info: 'TopComb.CechBorel.cylinder_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylinder_nerveRel

#check TopComb.CechBorel.nerveRel_univ
/-- info: 'TopComb.CechBorel.nerveRel_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveRel_univ

#check TopComb.CechBorel.cylinder_nerve
/-- info: 'TopComb.CechBorel.cylinder_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cylinder_nerve

#check TopComb.CechBorel.exists_spans_of_preQuotient
/-- info: 'TopComb.CechBorel.exists_spans_of_preQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_spans_of_preQuotient

#check TopComb.CechBorel.carries_mk_preQuotient
/-- info: 'TopComb.CechBorel.carries_mk_preQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.carries_mk_preQuotient

#check TopComb.CechBorel.bijective_nerveOrbitMap
/-- info: 'TopComb.CechBorel.bijective_nerveOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_nerveOrbitMap

#check TopComb.CechBorel.isBorelProjection_orbitVertex
/-- info: 'TopComb.CechBorel.isBorelProjection_orbitVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isBorelProjection_orbitVertex

#check TopComb.CechBorel.bijective_orbitCoveringMap
/-- info: 'TopComb.CechBorel.bijective_orbitCoveringMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_orbitCoveringMap

#check TopComb.CechBorel.fromOrbits
/-- info: 'TopComb.CechBorel.fromOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromOrbits

#check TopComb.CechBorel.contiguous_nerveRel
/-- info: 'TopComb.CechBorel.contiguous_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.contiguous_nerveRel

#check TopComb.CechBorel.bijective_isotropyMap
/-- info: 'TopComb.CechBorel.bijective_isotropyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_isotropyMap

#check TopComb.CechBorel.isIso_fromOrbits
/-- info: 'TopComb.CechBorel.isIso_fromOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_fromOrbits

#check TopComb.CechBorel.isIso_fromOrbits_fixedPoints
/-- info: 'TopComb.CechBorel.isIso_fromOrbits_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_fromOrbits_fixedPoints

#check TopComb.CechBorel.exists_forall_subsingleton_of_free
/-- info: 'TopComb.CechBorel.exists_forall_subsingleton_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_forall_subsingleton_of_free

#check TopComb.CechBorel.rightAct
/-- info: 'TopComb.CechBorel.rightAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rightAct

#check TopComb.CechBorel.rightAct_trivialCoeff
/-- info: 'TopComb.CechBorel.rightAct_trivialCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rightAct_trivialCoeff

#check TopComb.CechBorel.liftSum
/-- info: 'TopComb.CechBorel.liftSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftSum

#check TopComb.CechBorel.liftSum_apply
/-- info: 'TopComb.CechBorel.liftSum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftSum_apply

#check TopComb.CechBorel.bijective_liftSum_succ
/-- info: 'TopComb.CechBorel.bijective_liftSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_liftSum_succ

#check TopComb.CechBorel.TotallyNonhomologous
/-- info: 'TopComb.CechBorel.TotallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TotallyNonhomologous

#check TopComb.CechBorel.exists_toCech_rightAct_zero
/-- info: 'TopComb.CechBorel.exists_toCech_rightAct_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCech_rightAct_zero

#check TopComb.CechBorel.exists_kernelToCech_rightAct_zero
/-- info: 'TopComb.CechBorel.exists_kernelToCech_rightAct_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_kernelToCech_rightAct_zero

#check TopComb.CechBorel.bijective_liftSum
/-- info: 'TopComb.CechBorel.bijective_liftSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_liftSum

#check TopComb.CechBorel.bijective_of_lifts
/-- info: 'TopComb.CechBorel.bijective_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_lifts

#check TopComb.CechBorel.fromBase
/-- info: 'TopComb.CechBorel.fromBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase

#check TopComb.CechBorel.toCech_fromBase
/-- info: 'TopComb.CechBorel.toCech_fromBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_fromBase

#check TopComb.CechBorel.bijective_trivialAction
/-- info: 'TopComb.CechBorel.bijective_trivialAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_trivialAction

#check TopComb.CechBorel.bijective_restrictCohomology_excision
/-- info: 'TopComb.CechBorel.bijective_restrictCohomology_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_restrictCohomology_excision

#check TopComb.CechBorel.tupleCohomologyMap_apply_apply
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_apply_apply

#check TopComb.CechBorel.smul_eq_of_forall_smul_subset
/-- info: 'TopComb.CechBorel.smul_eq_of_forall_smul_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_eq_of_forall_smul_subset

#check TopComb.CechBorel.cutCovering
/-- info: 'TopComb.CechBorel.cutCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cutCovering

#check TopComb.CechBorel.exists_isBorelProjection_inter
/-- info: 'TopComb.CechBorel.exists_isBorelProjection_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isBorelProjection_inter

#check TopComb.CechBorel.bijective_restrict_excision
/-- info: 'TopComb.CechBorel.bijective_restrict_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_restrict_excision

#check TopComb.CechBorel.injective_toKernelConnecting
/-- info: 'TopComb.CechBorel.injective_toKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_toKernelConnecting

#check TopComb.CechBorel.injective_fromKernelConnecting
/-- info: 'TopComb.CechBorel.injective_fromKernelConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_fromKernelConnecting

#check TopComb.CechBorel.injective_t_of_totallyNonhomologous
/-- info: 'TopComb.CechBorel.injective_t_of_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_t_of_totallyNonhomologous

#check TopComb.CechBorel.cohomologyInRestrict_restrict
/-- info: 'TopComb.CechBorel.cohomologyInRestrict_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInRestrict_restrict

#check TopComb.CechBorel.cohomologyInRestrict_act
/-- info: 'TopComb.CechBorel.cohomologyInRestrict_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInRestrict_act

#check TopComb.CechBorel.tPow
/-- info: 'TopComb.CechBorel.tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tPow

#check TopComb.CechBorel.act_tPow_induction
/-- info: 'TopComb.CechBorel.act_tPow_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_tPow_induction

#check TopComb.CechBorel.toFixed
/-- info: 'TopComb.CechBorel.toFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixed

#check TopComb.CechBorel.fixedSub
/-- info: 'TopComb.CechBorel.fixedSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedSub

#check TopComb.CechBorel.fixedSub_smul
/-- info: 'TopComb.CechBorel.fixedSub_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedSub_smul

#check TopComb.CechBorel.fixedIso
/-- info: 'TopComb.CechBorel.fixedIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedIso

#check TopComb.CechBorel.injective_t_fixed
/-- info: 'TopComb.CechBorel.injective_t_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_t_fixed

#check TopComb.CechBorel.exists_tPow_act_eq_zero
/-- info: 'TopComb.CechBorel.exists_tPow_act_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_tPow_act_eq_zero

#check TopComb.CechBorel.injective_toFixed_of_injective
/-- info: 'TopComb.CechBorel.injective_toFixed_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_toFixed_of_injective

#check TopComb.CechBorel.injective_toFixed
/-- info: 'TopComb.CechBorel.injective_toFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_toFixed

#check TopComb.CechBorel.bijective_toFixed
/-- info: 'TopComb.CechBorel.bijective_toFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toFixed

#check TopComb.CechBorel.smul_union_fixedPoints_subset
/-- info: 'TopComb.CechBorel.smul_union_fixedPoints_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_union_fixedPoints_subset

#check TopComb.CechBorel.eq_one_of_notMem_fixedPoints
/-- info: 'TopComb.CechBorel.eq_one_of_notMem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_one_of_notMem_fixedPoints

#check TopComb.CechBorel.cohomologyInMap_smul_eq
/-- info: 'TopComb.CechBorel.cohomologyInMap_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_smul_eq

#check TopComb.CechBorel.smulCohomologyMap_toCech
/-- info: 'TopComb.CechBorel.smulCohomologyMap_toCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_toCech

#check TopComb.CechBorel.smulCohomologyMap_eq_id
/-- info: 'TopComb.CechBorel.smulCohomologyMap_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_eq_id

#check TopComb.CechBorel.finrank_le_of_exact
/-- info: 'TopComb.CechBorel.finrank_le_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_le_of_exact

#check TopComb.CechBorel.fibreRank
/-- info: 'TopComb.CechBorel.fibreRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRank

#check TopComb.CechBorel.finrank_HG_HK
/-- info: 'TopComb.CechBorel.finrank_HG_HK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_HK

#check TopComb.CechBorel.finrank_HG_le
/-- info: 'TopComb.CechBorel.finrank_HG_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_le

#check TopComb.CechBorel.nonempty_equiv_of_totallyNonhomologous
/-- info: 'TopComb.CechBorel.nonempty_equiv_of_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nonempty_equiv_of_totallyNonhomologous

#check TopComb.CechBorel.finrank_HG_of_totallyNonhomologous
/-- info: 'TopComb.CechBorel.finrank_HG_of_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_of_totallyNonhomologous

#check TopComb.CechBorel.subsingleton_fixed_of_large
/-- info: 'TopComb.CechBorel.subsingleton_fixed_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_fixed_of_large

#check TopComb.CechBorel.finrank_HG_eq_sum_fixed
/-- info: 'TopComb.CechBorel.finrank_HG_eq_sum_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_eq_sum_fixed

#check TopComb.CechBorel.sum_finrank_fixed_eq_iff
/-- info: 'TopComb.CechBorel.sum_finrank_fixed_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_finrank_fixed_eq_iff

#check TopComb.CechBorel.injective_restrict_zero
/-- info: 'TopComb.CechBorel.injective_restrict_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_restrict_zero

#check TopComb.CechBorel.exact_of_factor
/-- info: 'TopComb.CechBorel.exact_of_factor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_of_factor

#check TopComb.CechBorel.toFixedSpace
/-- info: 'TopComb.CechBorel.toFixedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSpace

#check TopComb.CechBorel.fixedRestriction
/-- info: 'TopComb.CechBorel.fixedRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRestriction

#check TopComb.CechBorel.toFixedSpace_restrict
/-- info: 'TopComb.CechBorel.toFixedSpace_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSpace_restrict

#check TopComb.CechBorel.toFixedSpace_act
/-- info: 'TopComb.CechBorel.toFixedSpace_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSpace_act

#check TopComb.CechBorel.bijective_toFixedSpace
/-- info: 'TopComb.CechBorel.bijective_toFixedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toFixedSpace

#check TopComb.CechBorel.bijective_toFixedSpace_union
/-- info: 'TopComb.CechBorel.bijective_toFixedSpace_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toFixedSpace_union

#check TopComb.CechBorel.bijective_fromOrbits
/-- info: 'TopComb.CechBorel.bijective_fromOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_fromOrbits

#check TopComb.CechBorel.orbitsEquiv
/-- info: 'TopComb.CechBorel.orbitsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitsEquiv

#check TopComb.CechBorel.excisionEquiv
/-- info: 'TopComb.CechBorel.excisionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.excisionEquiv

#check TopComb.CechBorel.orbitProjection
/-- info: 'TopComb.CechBorel.orbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitProjection

#check TopComb.CechBorel.fixedConnecting
/-- info: 'TopComb.CechBorel.fixedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedConnecting

#check TopComb.CechBorel.orbitAct
/-- info: 'TopComb.CechBorel.orbitAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitAct

#check TopComb.CechBorel.orbitsEquiv_orbitAct
/-- info: 'TopComb.CechBorel.orbitsEquiv_orbitAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitsEquiv_orbitAct

#check TopComb.CechBorel.orbitAct_module
/-- info: 'TopComb.CechBorel.orbitAct_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitAct_module

#check TopComb.CechBorel.exact_fixedSequence
/-- info: 'TopComb.CechBorel.exact_fixedSequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_fixedSequence

#check TopComb.CechBorel.fixedSequence_act
/-- info: 'TopComb.CechBorel.fixedSequence_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedSequence_act

#check TopComb.CechBorel.fixedRestriction_localization
/-- info: 'TopComb.CechBorel.fixedRestriction_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRestriction_localization

#check TopComb.CechBorel.tsum_rankENat_fixed_eq_iff
/-- info: 'TopComb.CechBorel.tsum_rankENat_fixed_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rankENat_fixed_eq_iff
