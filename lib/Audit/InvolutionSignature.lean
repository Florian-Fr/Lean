module

import TopComb.InvolutionSignature.RelativeKronecker
import TopComb.InvolutionSignature.LocalDuality
import TopComb.InvolutionSignature.RelativeCup
import TopComb.InvolutionSignature.LocalFunctional
import TopComb.InvolutionSignature.Gluing
import TopComb.InvolutionSignature.CutIndex
import TopComb.InvolutionSignature.FundamentalFunctional
import TopComb.InvolutionSignature.OpenCovers
import TopComb.InvolutionSignature.PieceForm
import TopComb.InvolutionSignature.LocalThom
import TopComb.InvolutionSignature.TubeForm
import TopComb.InvolutionSignature.IdempotentThom
import TopComb.InvolutionSignature.TubeSpaces
import TopComb.InvolutionSignature.UnionCochains
import TopComb.InvolutionSignature.ConnectingCochains
import TopComb.InvolutionSignature.LocalCochains
import TopComb.InvolutionSignature.EndCochains
import TopComb.InvolutionSignature.EndLift
import TopComb.InvolutionSignature.EndForm
import TopComb.InvolutionSignature.FinitePieces
import TopComb.InvolutionSignature.SheetClasses
import TopComb.InvolutionSignature.RelativeThom
import TopComb.InvolutionSignature.DoubleThom
import TopComb.InvolutionSignature.TubeDuality
import TopComb.InvolutionSignature.CoverTube
import TopComb.InvolutionSignature.TwistedIndex
import TopComb.InvolutionSignature.OrientationCoverIndex
import TopComb.InvolutionSignature.FiniteSums

/-! # Axiom audit of the library: the form of an involution

Prints the main statements of `TopComb.InvolutionSignature` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionSignature.lean`. -/

#check TopComb.InvolutionSignature.isIso_lowerChain
/-- info: 'TopComb.InvolutionSignature.isIso_lowerChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isIso_lowerChain

#check TopComb.InvolutionSignature.bijective_chainValue
/-- info: 'TopComb.InvolutionSignature.bijective_chainValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_chainValue

#check TopComb.InvolutionSignature.exists_relRepresentsInt
/-- info: 'TopComb.InvolutionSignature.exists_relRepresentsInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_relRepresentsInt

#check TopComb.InvolutionSignature.RelRepresentsInt.isCocycle
/-- info: 'TopComb.InvolutionSignature.RelRepresentsInt.isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.RelRepresentsInt.isCocycle

#check TopComb.InvolutionSignature.RelRepresentsInt.vanishesOn
/-- info: 'TopComb.InvolutionSignature.RelRepresentsInt.vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.RelRepresentsInt.vanishesOn

#check TopComb.InvolutionSignature.RelRepresentsInt.kronecker_eq
/-- info: 'TopComb.InvolutionSignature.RelRepresentsInt.kronecker_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.RelRepresentsInt.kronecker_eq

#check TopComb.InvolutionSignature.pairEval_eq_kronecker
/-- info: 'TopComb.InvolutionSignature.pairEval_eq_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairEval_eq_kronecker

#check TopComb.InvolutionSignature.singularChainComplexπ_f_cupCochain
/-- info: 'TopComb.InvolutionSignature.singularChainComplexπ_f_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.singularChainComplexπ_f_cupCochain

#check TopComb.InvolutionSignature.RelRepresents.leftCup_pairing
/-- info: 'TopComb.InvolutionSignature.RelRepresents.leftCup_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.RelRepresents.leftCup_pairing

#check TopComb.InvolutionSignature.relRepresents_leftCup
/-- info: 'TopComb.InvolutionSignature.relRepresents_leftCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relRepresents_leftCup

#check TopComb.InvolutionSignature.ι_chainValue
/-- info: 'TopComb.InvolutionSignature.ι_chainValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.ι_chainValue

#check TopComb.InvolutionSignature.cupCochain_chainValue
/-- info: 'TopComb.InvolutionSignature.cupCochain_chainValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cupCochain_chainValue

#check TopComb.InvolutionSignature.relRepresentsInt_leftCupInt
/-- info: 'TopComb.InvolutionSignature.relRepresentsInt_leftCupInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relRepresentsInt_leftCupInt

#check TopComb.InvolutionSignature.eq_zero_of_kronecker_eq_zero
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_kronecker_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_kronecker_eq_zero

#check TopComb.InvolutionSignature.eq_zero_of_evalExtend_eq_zero
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_evalExtend_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_evalExtend_eq_zero

#check TopComb.InvolutionSignature.relative_cap_evalExtend
/-- info: 'TopComb.InvolutionSignature.relative_cap_evalExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relative_cap_evalExtend

#check TopComb.InvolutionSignature.eq_zero_of_forall_compact
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_forall_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_forall_compact

#check TopComb.InvolutionSignature.isExcisiveFamily_union
/-- info: 'TopComb.InvolutionSignature.isExcisiveFamily_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isExcisiveFamily_union

#check TopComb.InvolutionSignature.res_res
/-- info: 'TopComb.InvolutionSignature.res_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_res

#check TopComb.InvolutionSignature.res_self
/-- info: 'TopComb.InvolutionSignature.res_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_self

#check TopComb.InvolutionSignature.res_pairPull
/-- info: 'TopComb.InvolutionSignature.res_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_pairPull

#check TopComb.InvolutionSignature.pairPull_res
/-- info: 'TopComb.InvolutionSignature.pairPull_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_res

#check TopComb.InvolutionSignature.toAbs_res
/-- info: 'TopComb.InvolutionSignature.toAbs_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.toAbs_res

#check TopComb.InvolutionSignature.pairPull_unionCup
/-- info: 'TopComb.InvolutionSignature.pairPull_unionCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_unionCup

#check TopComb.InvolutionSignature.res_unionCup
/-- info: 'TopComb.InvolutionSignature.res_unionCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_unionCup

#check TopComb.InvolutionSignature.unionCup_comm
/-- info: 'TopComb.InvolutionSignature.unionCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_comm

#check TopComb.InvolutionSignature.relCup_apply
/-- info: 'TopComb.InvolutionSignature.relCup_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relCup_apply

#check TopComb.InvolutionSignature.pairPull_relCup
/-- info: 'TopComb.InvolutionSignature.pairPull_relCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_relCup

#check TopComb.InvolutionSignature.res_relCup
/-- info: 'TopComb.InvolutionSignature.res_relCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_relCup

#check TopComb.InvolutionSignature.res_relCup_self
/-- info: 'TopComb.InvolutionSignature.res_relCup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_relCup_self

#check TopComb.InvolutionSignature.res_cupPull
/-- info: 'TopComb.InvolutionSignature.res_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_cupPull

#check TopComb.InvolutionSignature.relCup_eq_cupPull
/-- info: 'TopComb.InvolutionSignature.relCup_eq_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relCup_eq_cupPull

#check TopComb.InvolutionSignature.relCup_self
/-- info: 'TopComb.InvolutionSignature.relCup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relCup_self

#check TopComb.InvolutionSignature.relCup_comm
/-- info: 'TopComb.InvolutionSignature.relCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relCup_comm

#check TopComb.InvolutionSignature.mapsTo_inclMap
/-- info: 'TopComb.InvolutionSignature.mapsTo_inclMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_inclMap

#check TopComb.InvolutionSignature.mapsTo_inclOf
/-- info: 'TopComb.InvolutionSignature.mapsTo_inclOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_inclOf

#check TopComb.InvolutionSignature.shrink_toOpen
/-- info: 'TopComb.InvolutionSignature.shrink_toOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.shrink_toOpen

#check TopComb.InvolutionSignature.toOpen_res
/-- info: 'TopComb.InvolutionSignature.toOpen_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.toOpen_res

#check TopComb.InvolutionSignature.shrink_res
/-- info: 'TopComb.InvolutionSignature.shrink_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.shrink_res

#check TopComb.InvolutionSignature.bijective_toOpen
/-- info: 'TopComb.InvolutionSignature.bijective_toOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_toOpen

#check TopComb.InvolutionSignature.bijective_shrink
/-- info: 'TopComb.InvolutionSignature.bijective_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_shrink

#check TopComb.InvolutionSignature.localValue_toOpen
/-- info: 'TopComb.InvolutionSignature.localValue_toOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.localValue_toOpen

#check TopComb.InvolutionSignature.localValue_res
/-- info: 'TopComb.InvolutionSignature.localValue_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.localValue_res

#check TopComb.InvolutionSignature.localValue_shrink
/-- info: 'TopComb.InvolutionSignature.localValue_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.localValue_shrink

#check TopComb.InvolutionSignature.toOpen_cupPull
/-- info: 'TopComb.InvolutionSignature.toOpen_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.toOpen_cupPull

#check TopComb.InvolutionSignature.shrink_cupPull
/-- info: 'TopComb.InvolutionSignature.shrink_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.shrink_cupPull

#check TopComb.InvolutionSignature.push_push'
/-- info: 'TopComb.InvolutionSignature.push_push'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.push_push'

#check TopComb.InvolutionSignature.push_injective
/-- info: 'TopComb.InvolutionSignature.push_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.push_injective

#check TopComb.InvolutionSignature.extendZero_push
/-- info: 'TopComb.InvolutionSignature.extendZero_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.extendZero_push

#check TopComb.InvolutionSignature.relRepresents_unique
/-- info: 'TopComb.InvolutionSignature.relRepresents_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relRepresents_unique

#check TopComb.InvolutionSignature.exists_glue
/-- info: 'TopComb.InvolutionSignature.exists_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_glue

#check TopComb.InvolutionSignature.quadIndex_eq_zero_of_isotropic_sup_radical
/-- info: 'TopComb.InvolutionSignature.quadIndex_eq_zero_of_isotropic_sup_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_eq_zero_of_isotropic_sup_radical

#check TopComb.InvolutionSignature.Cut.isOpen_lowFin
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_lowFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_lowFin

#check TopComb.InvolutionSignature.Cut.isOpen_upFin
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_upFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_upFin

#check TopComb.InvolutionSignature.Cut.both_subset
/-- info: 'TopComb.InvolutionSignature.Cut.both_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.both_subset

#check TopComb.InvolutionSignature.Cut.trace_both_subset
/-- info: 'TopComb.InvolutionSignature.Cut.trace_both_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.trace_both_subset

#check TopComb.InvolutionSignature.Cut.isOpen_both
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_both

#check TopComb.InvolutionSignature.Cut.fin_subset_both
/-- info: 'TopComb.InvolutionSignature.Cut.fin_subset_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.fin_subset_both

#check TopComb.InvolutionSignature.Cut.isOpen_side
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_side

#check TopComb.InvolutionSignature.Cut.detects_of_homotopy
/-- info: 'TopComb.InvolutionSignature.Cut.detects_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.detects_of_homotopy

#check TopComb.InvolutionSignature.Cut.mapsTo_partMap
/-- info: 'TopComb.InvolutionSignature.Cut.mapsTo_partMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.mapsTo_partMap

#check TopComb.InvolutionSignature.Cut.isOpen_trace_lowFin
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_trace_lowFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_trace_lowFin

#check TopComb.InvolutionSignature.Cut.isOpen_trace_upFin
/-- info: 'TopComb.InvolutionSignature.Cut.isOpen_trace_upFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isOpen_trace_upFin

#check TopComb.InvolutionSignature.Cut.totalForm_apply
/-- info: 'TopComb.InvolutionSignature.Cut.totalForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.totalForm_apply

#check TopComb.InvolutionSignature.Cut.partForm_apply
/-- info: 'TopComb.InvolutionSignature.Cut.partForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.partForm_apply

#check TopComb.InvolutionSignature.Cut.pairPull_partMap_toOpen
/-- info: 'TopComb.InvolutionSignature.Cut.pairPull_partMap_toOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.pairPull_partMap_toOpen

#check TopComb.InvolutionSignature.Cut.partForm_toOpen
/-- info: 'TopComb.InvolutionSignature.Cut.partForm_toOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.partForm_toOpen

#check TopComb.InvolutionSignature.Cut.pairPull_T_T
/-- info: 'TopComb.InvolutionSignature.Cut.pairPull_T_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.pairPull_T_T

#check TopComb.InvolutionSignature.Cut.totalForm_comm
/-- info: 'TopComb.InvolutionSignature.Cut.totalForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.totalForm_comm

#check TopComb.InvolutionSignature.Cut.pairPull_partMap_partMap
/-- info: 'TopComb.InvolutionSignature.Cut.pairPull_partMap_partMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.pairPull_partMap_partMap

#check TopComb.InvolutionSignature.Cut.localValue_partMap
/-- info: 'TopComb.InvolutionSignature.Cut.localValue_partMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.localValue_partMap

#check TopComb.InvolutionSignature.Cut.partForm_comm
/-- info: 'TopComb.InvolutionSignature.Cut.partForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.partForm_comm

#check TopComb.InvolutionSignature.Cut.localValue_core
/-- info: 'TopComb.InvolutionSignature.Cut.localValue_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.localValue_core

#check TopComb.InvolutionSignature.Cut.exists_of_orthogonal
/-- info: 'TopComb.InvolutionSignature.Cut.exists_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.exists_of_orthogonal

#check TopComb.InvolutionSignature.Cut.quadIndex_totalForm_eq
/-- info: 'TopComb.InvolutionSignature.Cut.quadIndex_totalForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.quadIndex_totalForm_eq

#check TopComb.InvolutionSignature.isChainOf_push
/-- info: 'TopComb.InvolutionSignature.isChainOf_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isChainOf_push

#check TopComb.InvolutionSignature.pairEval_pairPull
/-- info: 'TopComb.InvolutionSignature.pairEval_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairEval_pairPull

#check TopComb.InvolutionSignature.leftCup_eq_cupPull
/-- info: 'TopComb.InvolutionSignature.leftCup_eq_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.leftCup_eq_cupPull

#check TopComb.InvolutionSignature.endFunctional_res
/-- info: 'TopComb.InvolutionSignature.endFunctional_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_res

#check TopComb.InvolutionSignature.pairPush_fundamentalClassOn
/-- info: 'TopComb.InvolutionSignature.pairPush_fundamentalClassOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPush_fundamentalClassOn

#check TopComb.InvolutionSignature.eq_zero_of_forall_endFunctional
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_forall_endFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_forall_endFunctional

#check TopComb.InvolutionSignature.endFunctional_pairPull
/-- info: 'TopComb.InvolutionSignature.endFunctional_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_pairPull

#check TopComb.InvolutionSignature.Cut.quadIndex_eq
/-- info: 'TopComb.InvolutionSignature.Cut.quadIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.quadIndex_eq

#check TopComb.InvolutionSignature.simplexMap_push
/-- info: 'TopComb.InvolutionSignature.simplexMap_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.simplexMap_push

#check TopComb.InvolutionSignature.exists_push_of_mem
/-- info: 'TopComb.InvolutionSignature.exists_push_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_push_of_mem

#check TopComb.InvolutionSignature.vanishesOn_iff
/-- info: 'TopComb.InvolutionSignature.vanishesOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.vanishesOn_iff

#check TopComb.InvolutionSignature.exists_push_or
/-- info: 'TopComb.InvolutionSignature.exists_push_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_push_or

#check TopComb.InvolutionSignature.push_ne_push
/-- info: 'TopComb.InvolutionSignature.push_ne_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.push_ne_push

#check TopComb.InvolutionSignature.extendZero_of_ne
/-- info: 'TopComb.InvolutionSignature.extendZero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.extendZero_of_ne

#check TopComb.InvolutionSignature.eq_zero_of_pairPull_eq_zero
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_pairPull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_pairPull_eq_zero

#check TopComb.InvolutionSignature.exists_extension
/-- info: 'TopComb.InvolutionSignature.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_extension

#check TopComb.InvolutionSignature.endFunctional_res_of_subset
/-- info: 'TopComb.InvolutionSignature.endFunctional_res_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_res_of_subset

#check TopComb.InvolutionSignature.endFunctional_comap
/-- info: 'TopComb.InvolutionSignature.endFunctional_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_comap

#check TopComb.InvolutionSignature.endFunctional_add
/-- info: 'TopComb.InvolutionSignature.endFunctional_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_add

#check TopComb.InvolutionSignature.Piece.form_apply
/-- info: 'TopComb.InvolutionSignature.Piece.form_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.form_apply

#check TopComb.InvolutionSignature.Piece.pairPull_relCup_comap
/-- info: 'TopComb.InvolutionSignature.Piece.pairPull_relCup_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.pairPull_relCup_comap

#check TopComb.InvolutionSignature.Piece.form_comap
/-- info: 'TopComb.InvolutionSignature.Piece.form_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.form_comap

#check TopComb.InvolutionSignature.Piece.form_add
/-- info: 'TopComb.InvolutionSignature.Piece.form_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.form_add

#check TopComb.InvolutionSignature.Piece.bijective_prod
/-- info: 'TopComb.InvolutionSignature.Piece.bijective_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.bijective_prod

#check TopComb.InvolutionSignature.Piece.quadIndex_form_add
/-- info: 'TopComb.InvolutionSignature.Piece.quadIndex_form_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.quadIndex_form_add

#check TopComb.InvolutionSignature.Cut.isCompact_preimage
/-- info: 'TopComb.InvolutionSignature.Cut.isCompact_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.isCompact_preimage

#check TopComb.InvolutionSignature.Cut.partForm_eq_form
/-- info: 'TopComb.InvolutionSignature.Cut.partForm_eq_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.partForm_eq_form

#check TopComb.InvolutionSignature.Cut.quadIndex_eq_add
/-- info: 'TopComb.InvolutionSignature.Cut.quadIndex_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.quadIndex_eq_add

#check TopComb.InvolutionSignature.IsLocalProduct.isIso_overHom
/-- info: 'TopComb.InvolutionSignature.IsLocalProduct.isIso_overHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLocalProduct.isIso_overHom

#check TopComb.InvolutionSignature.IsLocalProduct.mapsTo_fiberMap
/-- info: 'TopComb.InvolutionSignature.IsLocalProduct.mapsTo_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLocalProduct.mapsTo_fiberMap

#check TopComb.InvolutionSignature.IsLocalProduct.bijective_pullbackCupRestrict
/-- info: 'TopComb.InvolutionSignature.IsLocalProduct.bijective_pullbackCupRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLocalProduct.bijective_pullbackCupRestrict

#check TopComb.InvolutionSignature.IsLocalProduct.isZero_overPair
/-- info: 'TopComb.InvolutionSignature.IsLocalProduct.isZero_overPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLocalProduct.isZero_overPair

#check TopComb.InvolutionSignature.isZero_overPair_empty
/-- info: 'TopComb.InvolutionSignature.isZero_overPair_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isZero_overPair_empty

#check TopComb.InvolutionSignature.bijective_cupPull_of_isThomOver
/-- info: 'TopComb.InvolutionSignature.bijective_cupPull_of_isThomOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_cupPull_of_isThomOver

#check TopComb.InvolutionSignature.unionCup_cupPull_left
/-- info: 'TopComb.InvolutionSignature.unionCup_cupPull_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_cupPull_left

#check TopComb.InvolutionSignature.unionCup_cupPull_right
/-- info: 'TopComb.InvolutionSignature.unionCup_cupPull_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_cupPull_right

#check TopComb.InvolutionSignature.unionCup_res
/-- info: 'TopComb.InvolutionSignature.unionCup_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_res

#check TopComb.InvolutionSignature.cupPull_cupPull
/-- info: 'TopComb.InvolutionSignature.cupPull_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cupPull_cupPull

#check TopComb.InvolutionSignature.unionCup_cupPull_cupPull
/-- info: 'TopComb.InvolutionSignature.unionCup_cupPull_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_cupPull_cupPull

#check TopComb.InvolutionSignature.Piece.baseForm_apply
/-- info: 'TopComb.InvolutionSignature.Piece.baseForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.baseForm_apply

#check TopComb.InvolutionSignature.Piece.form_cupPull
/-- info: 'TopComb.InvolutionSignature.Piece.form_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.form_cupPull

#check TopComb.InvolutionSignature.Piece.quadIndex_form_eq_base
/-- info: 'TopComb.InvolutionSignature.Piece.quadIndex_form_eq_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.quadIndex_form_eq_base

#check TopComb.InvolutionSignature.intertwiner_self
/-- info: 'TopComb.InvolutionSignature.intertwiner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.intertwiner_self

#check TopComb.InvolutionSignature.mul_intertwiner
/-- info: 'TopComb.InvolutionSignature.mul_intertwiner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mul_intertwiner

#check TopComb.InvolutionSignature.mapsTo_imageBundleFrame
/-- info: 'TopComb.InvolutionSignature.mapsTo_imageBundleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_imageBundleFrame

#check TopComb.InvolutionSignature.span_eq_top_of_ne_zero
/-- info: 'TopComb.InvolutionSignature.span_eq_top_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.span_eq_top_of_ne_zero

#check TopComb.InvolutionSignature.exists_isLocalProduct_imageBundle
/-- info: 'TopComb.InvolutionSignature.exists_isLocalProduct_imageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_isLocalProduct_imageBundle

#check TopComb.InvolutionSignature.bijective_cupPull_imageBundle
/-- info: 'TopComb.InvolutionSignature.bijective_cupPull_imageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_cupPull_imageBundle

#check TopComb.InvolutionSignature.smul_mem_doubleTube
/-- info: 'TopComb.InvolutionSignature.smul_mem_doubleTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smul_mem_doubleTube

#check TopComb.InvolutionSignature.bijective_absPull_tubeFst
/-- info: 'TopComb.InvolutionSignature.bijective_absPull_tubeFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_absPull_tubeFst

#check TopComb.InvolutionSignature.IsLowerSet.mapsTo_tubeFst
/-- info: 'TopComb.InvolutionSignature.IsLowerSet.mapsTo_tubeFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLowerSet.mapsTo_tubeFst

#check TopComb.InvolutionSignature.mk_mem_doubleTube
/-- info: 'TopComb.InvolutionSignature.mk_mem_doubleTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mk_mem_doubleTube

#check TopComb.InvolutionSignature.norm_lt_of_mem_doubleTube
/-- info: 'TopComb.InvolutionSignature.norm_lt_of_mem_doubleTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.norm_lt_of_mem_doubleTube

#check TopComb.InvolutionSignature.map_smul_eq
/-- info: 'TopComb.InvolutionSignature.map_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.map_smul_eq

#check TopComb.InvolutionSignature.radialFactor_pos
/-- info: 'TopComb.InvolutionSignature.radialFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.radialFactor_pos

#check TopComb.InvolutionSignature.radialFactor_mul
/-- info: 'TopComb.InvolutionSignature.radialFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.radialFactor_mul

#check TopComb.InvolutionSignature.IsLowerSet.exists_homotopyEquiv
/-- info: 'TopComb.InvolutionSignature.IsLowerSet.exists_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLowerSet.exists_homotopyEquiv

#check TopComb.InvolutionSignature.IsLowerSet.bijective_pairPull
/-- info: 'TopComb.InvolutionSignature.IsLowerSet.bijective_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLowerSet.bijective_pairPull

#check TopComb.InvolutionSignature.isOpen_imageBundleCompl
/-- info: 'TopComb.InvolutionSignature.isOpen_imageBundleCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isOpen_imageBundleCompl

#check TopComb.InvolutionSignature.isOpen_tubeCompl
/-- info: 'TopComb.InvolutionSignature.isOpen_tubeCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isOpen_tubeCompl

#check TopComb.InvolutionSignature.isCompact_compl_tubeCompl
/-- info: 'TopComb.InvolutionSignature.isCompact_compl_tubeCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isCompact_compl_tubeCompl

#check TopComb.InvolutionSignature.baseFunctional_eq_tubeFunctional
/-- info: 'TopComb.InvolutionSignature.baseFunctional_eq_tubeFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.baseFunctional_eq_tubeFunctional

#check TopComb.InvolutionSignature.quadIndex_form_doubleTube
/-- info: 'TopComb.InvolutionSignature.quadIndex_form_doubleTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_form_doubleTube

#check TopComb.InvolutionSignature.smallValues_injective
/-- info: 'TopComb.InvolutionSignature.smallValues_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smallValues_injective

#check TopComb.InvolutionSignature.smallValues_sub
/-- info: 'TopComb.InvolutionSignature.smallValues_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smallValues_sub

#check TopComb.InvolutionSignature.smallValues_d
/-- info: 'TopComb.InvolutionSignature.smallValues_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smallValues_d

#check TopComb.InvolutionSignature.exists_smallValues
/-- info: 'TopComb.InvolutionSignature.exists_smallValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_smallValues

#check TopComb.InvolutionSignature.smallValues_toSmall
/-- info: 'TopComb.InvolutionSignature.smallValues_toSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smallValues_toSmall

#check TopComb.InvolutionSignature.smallValues_cup
/-- info: 'TopComb.InvolutionSignature.smallValues_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.smallValues_cup

#check TopComb.InvolutionSignature.homologyπ_eq_of_d
/-- info: 'TopComb.InvolutionSignature.homologyπ_eq_of_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.homologyπ_eq_of_d

#check TopComb.InvolutionSignature.toSmall_represents
/-- info: 'TopComb.InvolutionSignature.toSmall_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.toSmall_represents

#check TopComb.InvolutionSignature.excisiveCup_represents
/-- info: 'TopComb.InvolutionSignature.excisiveCup_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.excisiveCup_represents

#check TopComb.InvolutionSignature.excisiveCup_eq_of_coboundary
/-- info: 'TopComb.InvolutionSignature.excisiveCup_eq_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.excisiveCup_eq_of_coboundary

#check TopComb.InvolutionSignature.unionCup_eq_of_coboundary
/-- info: 'TopComb.InvolutionSignature.unionCup_eq_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_eq_of_coboundary

#check TopComb.InvolutionSignature.biprod_desc_apply
/-- info: 'TopComb.InvolutionSignature.biprod_desc_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.biprod_desc_apply

#check TopComb.InvolutionSignature.biprod_lift_apply
/-- info: 'TopComb.InvolutionSignature.biprod_lift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.biprod_lift_apply

#check TopComb.InvolutionSignature.values_small
/-- info: 'TopComb.InvolutionSignature.values_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.values_small

#check TopComb.InvolutionSignature.exists_represents_mayerVietorisδ
/-- info: 'TopComb.InvolutionSignature.exists_represents_mayerVietorisδ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_represents_mayerVietorisδ

#check TopComb.InvolutionSignature.Inside.map
/-- info: 'TopComb.InvolutionSignature.Inside.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.map

#check TopComb.InvolutionSignature.Inside.δ
/-- info: 'TopComb.InvolutionSignature.Inside.δ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.δ

#check TopComb.InvolutionSignature.Inside.face
/-- info: 'TopComb.InvolutionSignature.Inside.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.face

#check TopComb.InvolutionSignature.Inside.exists_push
/-- info: 'TopComb.InvolutionSignature.Inside.exists_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.exists_push

#check TopComb.InvolutionSignature.inside_push
/-- info: 'TopComb.InvolutionSignature.inside_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.inside_push

#check TopComb.InvolutionSignature.coboundary_congr
/-- info: 'TopComb.InvolutionSignature.coboundary_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_congr

#check TopComb.InvolutionSignature.coboundary_eq_zero
/-- info: 'TopComb.InvolutionSignature.coboundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_eq_zero

#check TopComb.InvolutionSignature.prod_mul_apply
/-- info: 'TopComb.InvolutionSignature.prod_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.prod_mul_apply

#check TopComb.InvolutionSignature.extendZero_inclusionOf
/-- info: 'TopComb.InvolutionSignature.extendZero_inclusionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.extendZero_inclusionOf

#check TopComb.InvolutionSignature.coboundary_extendZero
/-- info: 'TopComb.InvolutionSignature.coboundary_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_extendZero

#check TopComb.InvolutionSignature.coboundary_prod_of_cocycle
/-- info: 'TopComb.InvolutionSignature.coboundary_prod_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_prod_of_cocycle

#check TopComb.InvolutionSignature.exists_prod_coboundary_sub
/-- info: 'TopComb.InvolutionSignature.exists_prod_coboundary_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_prod_coboundary_sub

#check TopComb.InvolutionSignature.isOpen_endLow
/-- info: 'TopComb.InvolutionSignature.isOpen_endLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isOpen_endLow

#check TopComb.InvolutionSignature.endLow_union
/-- info: 'TopComb.InvolutionSignature.endLow_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endLow_union

#check TopComb.InvolutionSignature.cutOff_below
/-- info: 'TopComb.InvolutionSignature.cutOff_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cutOff_below

#check TopComb.InvolutionSignature.cutOff_above
/-- info: 'TopComb.InvolutionSignature.cutOff_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cutOff_above

#check TopComb.InvolutionSignature.cutOff_add
/-- info: 'TopComb.InvolutionSignature.cutOff_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cutOff_add

#check TopComb.InvolutionSignature.cutOff_smul
/-- info: 'TopComb.InvolutionSignature.cutOff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cutOff_smul

#check TopComb.InvolutionSignature.Inside.push_endProj
/-- info: 'TopComb.InvolutionSignature.Inside.push_endProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.push_endProj

#check TopComb.InvolutionSignature.coboundary_cutOff_below
/-- info: 'TopComb.InvolutionSignature.coboundary_cutOff_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_cutOff_below

#check TopComb.InvolutionSignature.coboundary_cutOff_above
/-- info: 'TopComb.InvolutionSignature.coboundary_cutOff_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_cutOff_above

#check TopComb.InvolutionSignature.Inside.endLow_cases
/-- info: 'TopComb.InvolutionSignature.Inside.endLow_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Inside.endLow_cases

#check TopComb.InvolutionSignature.vanishesOn_endLow
/-- info: 'TopComb.InvolutionSignature.vanishesOn_endLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.vanishesOn_endLow

#check TopComb.InvolutionSignature.vanishesOn_coboundary_cutOff
/-- info: 'TopComb.InvolutionSignature.vanishesOn_coboundary_cutOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.vanishesOn_coboundary_cutOff

#check TopComb.InvolutionSignature.coboundary_sub
/-- info: 'TopComb.InvolutionSignature.coboundary_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_sub

#check TopComb.InvolutionSignature.exists_slide
/-- info: 'TopComb.InvolutionSignature.exists_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_slide

#check TopComb.InvolutionSignature.cocycle_of_represents
/-- info: 'TopComb.InvolutionSignature.cocycle_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cocycle_of_represents

#check TopComb.InvolutionSignature.exists_isEndLift
/-- info: 'TopComb.InvolutionSignature.exists_isEndLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_isEndLift

#check TopComb.InvolutionSignature.IsEndLift.add
/-- info: 'TopComb.InvolutionSignature.IsEndLift.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.add

#check TopComb.InvolutionSignature.coboundary_smul'
/-- info: 'TopComb.InvolutionSignature.coboundary_smul'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_smul'

#check TopComb.InvolutionSignature.IsEndLift.smul
/-- info: 'TopComb.InvolutionSignature.IsEndLift.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.smul

#check TopComb.InvolutionSignature.not_inside_of_above
/-- info: 'TopComb.InvolutionSignature.not_inside_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.not_inside_of_above

#check TopComb.InvolutionSignature.IsEndLift.eq_zero
/-- info: 'TopComb.InvolutionSignature.IsEndLift.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.eq_zero

#check TopComb.InvolutionSignature.exists_coboundary_of_above
/-- info: 'TopComb.InvolutionSignature.exists_coboundary_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_coboundary_of_above

#check TopComb.InvolutionSignature.IsEndLift.eq_zero_of_lift
/-- info: 'TopComb.InvolutionSignature.IsEndLift.eq_zero_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.eq_zero_of_lift

#check TopComb.InvolutionSignature.exists_isEndLift_of_lift
/-- info: 'TopComb.InvolutionSignature.exists_isEndLift_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_isEndLift_of_lift

#check TopComb.InvolutionSignature.IsEndLift.unique
/-- info: 'TopComb.InvolutionSignature.IsEndLift.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.unique

#check TopComb.InvolutionSignature.isEndLift_endLift
/-- info: 'TopComb.InvolutionSignature.isEndLift_endLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isEndLift_endLift

#check TopComb.InvolutionSignature.IsEndLift.eq_endLift
/-- info: 'TopComb.InvolutionSignature.IsEndLift.eq_endLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.eq_endLift

#check TopComb.InvolutionSignature.relRepresents_res
/-- info: 'TopComb.InvolutionSignature.relRepresents_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relRepresents_res

#check TopComb.InvolutionSignature.represents_interCup
/-- info: 'TopComb.InvolutionSignature.represents_interCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.represents_interCup

#check TopComb.InvolutionSignature.unionCup_eq_of_isEndLift
/-- info: 'TopComb.InvolutionSignature.unionCup_eq_of_isEndLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_eq_of_isEndLift

#check TopComb.InvolutionSignature.mapsTo_endMap
/-- info: 'TopComb.InvolutionSignature.mapsTo_endMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_endMap

#check TopComb.InvolutionSignature.IsEndLift.pull
/-- info: 'TopComb.InvolutionSignature.IsEndLift.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsEndLift.pull

#check TopComb.InvolutionSignature.isCompact_compl_endLow
/-- info: 'TopComb.InvolutionSignature.isCompact_compl_endLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isCompact_compl_endLow

#check TopComb.InvolutionSignature.endEval_eq_of_le
/-- info: 'TopComb.InvolutionSignature.endEval_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endEval_eq_of_le

#check TopComb.InvolutionSignature.endEval_eq
/-- info: 'TopComb.InvolutionSignature.endEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endEval_eq

#check TopComb.InvolutionSignature.form_endPiece_endLift
/-- info: 'TopComb.InvolutionSignature.form_endPiece_endLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.form_endPiece_endLift

#check TopComb.InvolutionSignature.quadIndex_form_endPiece
/-- info: 'TopComb.InvolutionSignature.quadIndex_form_endPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_form_endPiece

#check TopComb.InvolutionSignature.Piece.quadIndex_form_eq_connectingForm
/-- info: 'TopComb.InvolutionSignature.Piece.quadIndex_form_eq_connectingForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.quadIndex_form_eq_connectingForm

#check TopComb.InvolutionSignature.exists_ne_zero_absH
/-- info: 'TopComb.InvolutionSignature.exists_ne_zero_absH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_ne_zero_absH

#check TopComb.InvolutionSignature.endFunctional_ne_zero
/-- info: 'TopComb.InvolutionSignature.endFunctional_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endFunctional_ne_zero

#check TopComb.InvolutionSignature.endEval_ne_zero
/-- info: 'TopComb.InvolutionSignature.endEval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.endEval_ne_zero

#check TopComb.InvolutionSignature.finiteDimensional_pairH_doubleTube
/-- info: 'TopComb.InvolutionSignature.finiteDimensional_pairH_doubleTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.finiteDimensional_pairH_doubleTube

#check TopComb.InvolutionSignature.finiteDimensional_pairH_endLow
/-- info: 'TopComb.InvolutionSignature.finiteDimensional_pairH_endLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.finiteDimensional_pairH_endLow

#check TopComb.InvolutionSignature.Cut.finiteDimensional_part
/-- info: 'TopComb.InvolutionSignature.Cut.finiteDimensional_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Cut.finiteDimensional_part

#check TopComb.InvolutionSignature.quadIndex_involution
/-- info: 'TopComb.InvolutionSignature.quadIndex_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_involution

#check TopComb.InvolutionSignature.IsDoubleCover.apply_eq
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.apply_eq

#check TopComb.InvolutionSignature.IsDoubleCover.mapsTo
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.mapsTo

#check TopComb.InvolutionSignature.IsDoubleCover.push_push
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.push_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.push_push

#check TopComb.InvolutionSignature.IsDoubleCover.push_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.push_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.push_deck

#check TopComb.InvolutionSignature.IsDoubleCover.exists_sum
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.exists_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.exists_sum

#check TopComb.InvolutionSignature.IsDoubleCover.cochain_ext
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.cochain_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.cochain_ext

#check TopComb.InvolutionSignature.IsDoubleCover.vanishesOn_iff_preimage
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.vanishesOn_iff_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.vanishesOn_iff_preimage

#check TopComb.InvolutionSignature.IsDoubleCover.injective_pairPull
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.injective_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.injective_pairPull

#check TopComb.InvolutionSignature.IsDoubleCover.exists_descend
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.exists_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.exists_descend

#check TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend

#check TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck

#check TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.pairPull_deck_deck

#check TopComb.InvolutionSignature.IsDoubleCover.descend_pairPull
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.descend_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.descend_pairPull

#check TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend_of_invariant
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.pairPull_descend_of_invariant

#check TopComb.InvolutionSignature.IsDoubleCover.descend_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.descend_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.descend_deck

#check TopComb.InvolutionSignature.IsDoubleCover.of_isCoveringMap
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.of_isCoveringMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.of_isCoveringMap

#check TopComb.InvolutionSignature.thomCochain_apply
/-- info: 'TopComb.InvolutionSignature.thomCochain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.thomCochain_apply

#check TopComb.InvolutionSignature.thomCochain_add
/-- info: 'TopComb.InvolutionSignature.thomCochain_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.thomCochain_add

#check TopComb.InvolutionSignature.thomCochain_sub
/-- info: 'TopComb.InvolutionSignature.thomCochain_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.thomCochain_sub

#check TopComb.InvolutionSignature.coboundary_thomCochain
/-- info: 'TopComb.InvolutionSignature.coboundary_thomCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_thomCochain

#check TopComb.InvolutionSignature.thomCochain_eq_zero
/-- info: 'TopComb.InvolutionSignature.thomCochain_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.thomCochain_eq_zero

#check TopComb.InvolutionSignature.relRepresents_cupPull
/-- info: 'TopComb.InvolutionSignature.relRepresents_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.relRepresents_cupPull

#check TopComb.InvolutionSignature.exists_thomCochain_sub
/-- info: 'TopComb.InvolutionSignature.exists_thomCochain_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_thomCochain_sub

#check TopComb.InvolutionSignature.isCoboundary_of_thomCochain
/-- info: 'TopComb.InvolutionSignature.isCoboundary_of_thomCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isCoboundary_of_thomCochain

#check TopComb.InvolutionSignature.coboundary_extendZero_push
/-- info: 'TopComb.InvolutionSignature.coboundary_extendZero_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coboundary_extendZero_push

#check TopComb.InvolutionSignature.vanishesOn_smallValues
/-- info: 'TopComb.InvolutionSignature.vanishesOn_smallValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.vanishesOn_smallValues

#check TopComb.InvolutionSignature.exists_d_eq_iCycles
/-- info: 'TopComb.InvolutionSignature.exists_d_eq_iCycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_d_eq_iCycles

#check TopComb.InvolutionSignature.exists_coboundary_smallValues
/-- info: 'TopComb.InvolutionSignature.exists_coboundary_smallValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_coboundary_smallValues

#check TopComb.InvolutionSignature.exists_coboundary_of_unionCup_eq_zero
/-- info: 'TopComb.InvolutionSignature.exists_coboundary_of_unionCup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_coboundary_of_unionCup_eq_zero

#check TopComb.InvolutionSignature.thomCochain_push
/-- info: 'TopComb.InvolutionSignature.thomCochain_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.thomCochain_push

#check TopComb.InvolutionSignature.bijective_unionCup_of_bijective
/-- info: 'TopComb.InvolutionSignature.bijective_unionCup_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_unionCup_of_bijective

#check TopComb.InvolutionSignature.unionCup_pairPull_cupPull
/-- info: 'TopComb.InvolutionSignature.unionCup_pairPull_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_pairPull_cupPull

#check TopComb.InvolutionSignature.mapsTo_bundleMap
/-- info: 'TopComb.InvolutionSignature.mapsTo_bundleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_bundleMap

#check TopComb.InvolutionSignature.IsNonzeroOnFibres.bundleMap
/-- info: 'TopComb.InvolutionSignature.IsNonzeroOnFibres.bundleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsNonzeroOnFibres.bundleMap

#check TopComb.InvolutionSignature.mapsTo_tubeMap
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeMap

#check TopComb.InvolutionSignature.tubeFst_comp_tubeMap
/-- info: 'TopComb.InvolutionSignature.tubeFst_comp_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.tubeFst_comp_tubeMap

#check TopComb.InvolutionSignature.tubeSnd_comp_tubeMap
/-- info: 'TopComb.InvolutionSignature.tubeSnd_comp_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.tubeSnd_comp_tubeMap

#check TopComb.InvolutionSignature.pairPull_square
/-- info: 'TopComb.InvolutionSignature.pairPull_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_square

#check TopComb.InvolutionSignature.mapsTo_tubeMap_fst
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeMap_fst

#check TopComb.InvolutionSignature.mapsTo_tubeMap_snd
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeMap_snd

#check TopComb.InvolutionSignature.pairPull_tubeClass
/-- info: 'TopComb.InvolutionSignature.pairPull_tubeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_tubeClass

#check TopComb.InvolutionSignature.isOpen_tubeFar
/-- info: 'TopComb.InvolutionSignature.isOpen_tubeFar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isOpen_tubeFar

#check TopComb.InvolutionSignature.tubeFar_subset
/-- info: 'TopComb.InvolutionSignature.tubeFar_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.tubeFar_subset

#check TopComb.InvolutionSignature.mapsTo_tubeIncl
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeIncl

#check TopComb.InvolutionSignature.continuous_norm₂
/-- info: 'TopComb.InvolutionSignature.continuous_norm₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.continuous_norm₂

#check TopComb.InvolutionSignature.norm₂_sq
/-- info: 'TopComb.InvolutionSignature.norm₂_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.norm₂_sq

#check TopComb.InvolutionSignature.norm₂_nonneg
/-- info: 'TopComb.InvolutionSignature.norm₂_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.norm₂_nonneg

#check TopComb.InvolutionSignature.norm₂_smul
/-- info: 'TopComb.InvolutionSignature.norm₂_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.norm₂_smul

#check TopComb.InvolutionSignature.norm₂_pos
/-- info: 'TopComb.InvolutionSignature.norm₂_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.norm₂_pos

#check TopComb.InvolutionSignature.bijective_pairPull_tubeIncl
/-- info: 'TopComb.InvolutionSignature.bijective_pairPull_tubeIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_pairPull_tubeIncl

#check TopComb.InvolutionSignature.bijective_cupPull_doubleClass
/-- info: 'TopComb.InvolutionSignature.bijective_cupPull_doubleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_cupPull_doubleClass

#check TopComb.InvolutionSignature.pairPull_doubleClass
/-- info: 'TopComb.InvolutionSignature.pairPull_doubleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_doubleClass

#check TopComb.InvolutionSignature.bijective_cupPull_far
/-- info: 'TopComb.InvolutionSignature.bijective_cupPull_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_cupPull_far

#check TopComb.InvolutionSignature.bijective_unionCup_far
/-- info: 'TopComb.InvolutionSignature.bijective_unionCup_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_unionCup_far

#check TopComb.InvolutionSignature.isCompact_compl_tubeOver
/-- info: 'TopComb.InvolutionSignature.isCompact_compl_tubeOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isCompact_compl_tubeOver

#check TopComb.InvolutionSignature.isCompact_compl_tubeFar
/-- info: 'TopComb.InvolutionSignature.isCompact_compl_tubeFar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isCompact_compl_tubeFar

#check TopComb.InvolutionSignature.exists_radius_of_isCompact
/-- info: 'TopComb.InvolutionSignature.exists_radius_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_radius_of_isCompact

#check TopComb.InvolutionSignature.eq_zero_of_forall_tube
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_forall_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_forall_tube

#check TopComb.InvolutionSignature.IsDoubleCover.injective_absPull
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.injective_absPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.injective_absPull

#check TopComb.InvolutionSignature.IsDoubleCover.exists_absPull_eq
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.exists_absPull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.exists_absPull_eq

#check TopComb.InvolutionSignature.IsDoubleCover.absPull_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.absPull_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.absPull_deck

#check TopComb.InvolutionSignature.IsDoubleCover.absPull_deck_deck
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.absPull_deck_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.absPull_deck_deck

#check TopComb.InvolutionSignature.IsDoubleCover.res_descend
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.res_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.res_descend

#check TopComb.InvolutionSignature.simplexMap_mkSimplex
/-- info: 'TopComb.InvolutionSignature.simplexMap_mkSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.simplexMap_mkSimplex

#check TopComb.InvolutionSignature.simplexMap_injective
/-- info: 'TopComb.InvolutionSignature.simplexMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.simplexMap_injective

#check TopComb.InvolutionSignature.cupPull_square
/-- info: 'TopComb.InvolutionSignature.cupPull_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.cupPull_square

#check TopComb.InvolutionSignature.IsDoubleCover.tube
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.tube

#check TopComb.InvolutionSignature.mapsTo_tubeDeck_fst
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeDeck_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeDeck_fst

#check TopComb.InvolutionSignature.mapsTo_tubeDeck_snd
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeDeck_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeDeck_snd

#check TopComb.InvolutionSignature.tubeFst_comp_tubeDeck
/-- info: 'TopComb.InvolutionSignature.tubeFst_comp_tubeDeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.tubeFst_comp_tubeDeck

#check TopComb.InvolutionSignature.tubeSnd_comp_tubeDeck
/-- info: 'TopComb.InvolutionSignature.tubeSnd_comp_tubeDeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.tubeSnd_comp_tubeDeck

#check TopComb.InvolutionSignature.pairPull_tubeDeck_tubeClass
/-- info: 'TopComb.InvolutionSignature.pairPull_tubeDeck_tubeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_tubeDeck_tubeClass

#check TopComb.InvolutionSignature.exists_unique_pairPull_eq_tubeClass
/-- info: 'TopComb.InvolutionSignature.exists_unique_pairPull_eq_tubeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_unique_pairPull_eq_tubeClass

#check TopComb.InvolutionSignature.coverFunctional_apply
/-- info: 'TopComb.InvolutionSignature.coverFunctional_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coverFunctional_apply

#check TopComb.InvolutionSignature.orientedFunctional_apply
/-- info: 'TopComb.InvolutionSignature.orientedFunctional_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.orientedFunctional_apply

#check TopComb.InvolutionSignature.coverFunctional_absPull
/-- info: 'TopComb.InvolutionSignature.coverFunctional_absPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coverFunctional_absPull

#check TopComb.InvolutionSignature.coverFunctional_deck
/-- info: 'TopComb.InvolutionSignature.coverFunctional_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coverFunctional_deck

#check TopComb.InvolutionSignature.Piece.pairPull_unionCup_eq
/-- info: 'TopComb.InvolutionSignature.Piece.pairPull_unionCup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.pairPull_unionCup_eq

#check TopComb.InvolutionSignature.IsLowerSet.preimage
/-- info: 'TopComb.InvolutionSignature.IsLowerSet.preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsLowerSet.preimage

#check TopComb.InvolutionSignature.mapsTo_tubeSwap_up
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeSwap_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeSwap_up

#check TopComb.InvolutionSignature.union_subset_tubeCompl
/-- info: 'TopComb.InvolutionSignature.union_subset_tubeCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.union_subset_tubeCompl

#check TopComb.InvolutionSignature.unionCup_lowClass
/-- info: 'TopComb.InvolutionSignature.unionCup_lowClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.unionCup_lowClass

#check TopComb.InvolutionSignature.form_eq_coverFunctional
/-- info: 'TopComb.InvolutionSignature.form_eq_coverFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.form_eq_coverFunctional

#check TopComb.InvolutionSignature.bijective_cupPull_lowClass
/-- info: 'TopComb.InvolutionSignature.bijective_cupPull_lowClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_cupPull_lowClass

#check TopComb.InvolutionSignature.quadIndex_coverForm
/-- info: 'TopComb.InvolutionSignature.quadIndex_coverForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_coverForm

#check TopComb.InvolutionSignature.quadIndex_of_subsingleton
/-- info: 'TopComb.InvolutionSignature.quadIndex_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_of_subsingleton

#check TopComb.InvolutionSignature.subsingleton_pairH_of_isEmpty
/-- info: 'TopComb.InvolutionSignature.subsingleton_pairH_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.subsingleton_pairH_of_isEmpty

#check TopComb.InvolutionSignature.isOpenEmbedding_tubeMap
/-- info: 'TopComb.InvolutionSignature.isOpenEmbedding_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.isOpenEmbedding_tubeMap

#check TopComb.InvolutionSignature.mapsTo_tubeMap_over
/-- info: 'TopComb.InvolutionSignature.mapsTo_tubeMap_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.mapsTo_tubeMap_over

#check TopComb.InvolutionSignature.pairPull_overClass
/-- info: 'TopComb.InvolutionSignature.pairPull_overClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.pairPull_overClass

#check TopComb.InvolutionSignature.res_overClass
/-- info: 'TopComb.InvolutionSignature.res_overClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.res_overClass

#check TopComb.InvolutionSignature.IsDoubleCover.pairPull_comp_descend
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.pairPull_comp_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.pairPull_comp_descend

#check TopComb.InvolutionSignature.coverFunctional_of_support
/-- info: 'TopComb.InvolutionSignature.coverFunctional_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.coverFunctional_of_support

#check TopComb.InvolutionSignature.IsDoubleCover.eq_or_eq_of_apply_eq
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.eq_or_eq_of_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.eq_or_eq_of_apply_eq

#check TopComb.InvolutionSignature.IsDoubleCover.isOpenEmbedding
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.isOpenEmbedding

#check TopComb.InvolutionSignature.bijective_toAbs_of_eq_empty
/-- info: 'TopComb.InvolutionSignature.bijective_toAbs_of_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.bijective_toAbs_of_eq_empty

#check TopComb.InvolutionSignature.eq_zero_of_forall_cover
/-- info: 'TopComb.InvolutionSignature.eq_zero_of_forall_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.eq_zero_of_forall_cover

#check TopComb.InvolutionSignature.quadIndex_coverForm_eq_zero
/-- info: 'TopComb.InvolutionSignature.quadIndex_coverForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_coverForm_eq_zero

#check TopComb.InvolutionSignature.quadIndex_form_doubleTube_of_cover
/-- info: 'TopComb.InvolutionSignature.quadIndex_form_doubleTube_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_form_doubleTube_of_cover

#check TopComb.InvolutionSignature.IsDoubleCover.of_isFreeDoubleCover
/-- info: 'TopComb.InvolutionSignature.IsDoubleCover.of_isFreeDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.IsDoubleCover.of_isFreeDoubleCover

#check TopComb.InvolutionSignature.quadIndex_form_doubleTube_eq_cupIndex
/-- info: 'TopComb.InvolutionSignature.quadIndex_form_doubleTube_eq_cupIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.quadIndex_form_doubleTube_eq_cupIndex

#check TopComb.InvolutionSignature.exists_quadIndex_form_doubleTube_eq_cupIndex
/-- info: 'TopComb.InvolutionSignature.exists_quadIndex_form_doubleTube_eq_cupIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.exists_quadIndex_form_doubleTube_eq_cupIndex

#check TopComb.InvolutionSignature.Piece.isCompact_preimage
/-- info: 'TopComb.InvolutionSignature.Piece.isCompact_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.isCompact_preimage

#check TopComb.InvolutionSignature.Piece.quadIndex_form_sum_fin
/-- info: 'TopComb.InvolutionSignature.Piece.quadIndex_form_sum_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.quadIndex_form_sum_fin

#check TopComb.InvolutionSignature.Piece.quadIndex_form_sum
/-- info: 'TopComb.InvolutionSignature.Piece.quadIndex_form_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionSignature.Piece.quadIndex_form_sum
