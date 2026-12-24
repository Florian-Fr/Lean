module

import TopComb.Cohomology.SteenrodSquares.NormalizedDiagonals
import TopComb.Cohomology.SteenrodSquares.Quadruples
import TopComb.Cohomology.SteenrodSquares.Cartan
import TopComb.Cohomology.SteenrodSquares.CochainSquares
import TopComb.CechBorel.SquaresCochains
import TopComb.CechBorel.SquaresTuple
import TopComb.CechBorel.SquaresTupleCartan
import TopComb.CechBorel.Squares
import TopComb.CechBorel.SquaresCech
import TopComb.CechBorel.SquaresNorm
import TopComb.CechBorel.SquaresSteenrodTuple
import TopComb.CechBorel.SquaresSteenrod
import TopComb.CechBorel.SquaresFibre
import TopComb.CechBorel.SquaresPowers
import TopComb.CechBorel.SquaresInvolution
import TopComb.CechBorel.SquaresDuality

/-! # Axiom audit of the library: Steenrod squares and involutions

Prints the statements on the Steenrod squares in Čech and Čech–Borel cohomology and on the fixed
sets of involutions (Bredon, *Introduction to Compact Transformation Groups*, Section VII.7) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SteenrodSquares.lean`. -/

#check TopComb.Steenrod.ncone
/-- info: 'TopComb.Steenrod.ncone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ncone

#check TopComb.Steenrod.ncone_ch_of_eq
/-- info: 'TopComb.Steenrod.ncone_ch_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ncone_ch_of_eq

#check TopComb.Steenrod.ncone_ch_of_ne
/-- info: 'TopComb.Steenrod.ncone_ch_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ncone_ch_of_ne

#check TopComb.Steenrod.comp_apply_zero
/-- info: 'TopComb.Steenrod.comp_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.comp_apply_zero

#check TopComb.Steenrod.comp_δ_zero_apply_zero
/-- info: 'TopComb.Steenrod.comp_δ_zero_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.comp_δ_zero_apply_zero

#check TopComb.Steenrod.injective_of_mono
/-- info: 'TopComb.Steenrod.injective_of_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.injective_of_mono

#check TopComb.Steenrod.comp_δ_zero_ne
/-- info: 'TopComb.Steenrod.comp_δ_zero_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.comp_δ_zero_ne

#check TopComb.Steenrod.cone1_comp_δ_zero
/-- info: 'TopComb.Steenrod.cone1_comp_δ_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cone1_comp_δ_zero

#check TopComb.Steenrod.bd_ncone
/-- info: 'TopComb.Steenrod.bd_ncone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.bd_ncone

#check TopComb.Steenrod.mono_cone1
/-- info: 'TopComb.Steenrod.mono_cone1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.mono_cone1

#check TopComb.Steenrod.aug_ncone
/-- info: 'TopComb.Steenrod.aug_ncone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug_ncone

#check TopComb.Steenrod.nHc
/-- info: 'TopComb.Steenrod.nHc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.nHc

#check TopComb.Steenrod.nHc_tmul
/-- info: 'TopComb.Steenrod.nHc_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.nHc_tmul

#check TopComb.Steenrod.Nd
/-- info: 'TopComb.Steenrod.Nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.Nd

#check TopComb.Steenrod.tmul_mem_Nd
/-- info: 'TopComb.Steenrod.tmul_mem_Nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.tmul_mem_Nd

#check TopComb.Steenrod.Nd_le
/-- info: 'TopComb.Steenrod.Nd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.Nd_le

#check TopComb.Steenrod.map_mem_Nd
/-- info: 'TopComb.Steenrod.map_mem_Nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.map_mem_Nd

#check TopComb.Steenrod.eq_on_Nd
/-- info: 'TopComb.Steenrod.eq_on_Nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.eq_on_Nd

#check TopComb.Steenrod.D_nHc
/-- info: 'TopComb.Steenrod.D_nHc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D_nHc

#check TopComb.Steenrod.aug2_nHc
/-- info: 'TopComb.Steenrod.aug2_nHc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug2_nHc

#check TopComb.Steenrod.nHc_mem
/-- info: 'TopComb.Steenrod.nHc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.nHc_mem

#check TopComb.Steenrod.T_mem
/-- info: 'TopComb.Steenrod.T_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T_mem

#check TopComb.Steenrod.sym_mem
/-- info: 'TopComb.Steenrod.sym_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym_mem

#check TopComb.Steenrod.fs_mem
/-- info: 'TopComb.Steenrod.fs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.fs_mem

#check TopComb.Steenrod.mono_front
/-- info: 'TopComb.Steenrod.mono_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.mono_front

#check TopComb.Steenrod.mono_back
/-- info: 'TopComb.Steenrod.mono_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.mono_back

#check TopComb.Steenrod.AW_mem
/-- info: 'TopComb.Steenrod.AW_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.AW_mem

#check TopComb.Steenrod.ndiag
/-- info: 'TopComb.Steenrod.ndiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag

#check TopComb.Steenrod.ndiag_zero
/-- info: 'TopComb.Steenrod.ndiag_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag_zero

#check TopComb.Steenrod.ndiag_succ
/-- info: 'TopComb.Steenrod.ndiag_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag_succ

#check TopComb.Steenrod.prevFace_mem
/-- info: 'TopComb.Steenrod.prevFace_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevFace_mem

#check TopComb.Steenrod.ndiag_mem
/-- info: 'TopComb.Steenrod.ndiag_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag_mem

#check TopComb.Steenrod.aug2_ndiag_succ
/-- info: 'TopComb.Steenrod.aug2_ndiag_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug2_ndiag_succ

#check TopComb.Steenrod.D_nHc_of
/-- info: 'TopComb.Steenrod.D_nHc_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D_nHc_of

#check TopComb.Steenrod.D_ndiag
/-- info: 'TopComb.Steenrod.D_ndiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D_ndiag

#check TopComb.Steenrod.isHigherDiagonals_ndiag
/-- info: 'TopComb.Steenrod.isHigherDiagonals_ndiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.isHigherDiagonals_ndiag

#check TopComb.Steenrod.le_of_mono
/-- info: 'TopComb.Steenrod.le_of_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.le_of_mono

#check TopComb.Steenrod.ndiag_eq_zero
/-- info: 'TopComb.Steenrod.ndiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag_eq_zero

#check TopComb.Steenrod.cf
/-- info: 'TopComb.Steenrod.cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf

#check TopComb.Steenrod.cf_self
/-- info: 'TopComb.Steenrod.cf_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf_self

#check TopComb.Steenrod.cf_ne
/-- info: 'TopComb.Steenrod.cf_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf_ne

#check TopComb.Steenrod.cf_dim
/-- info: 'TopComb.Steenrod.cf_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf_dim

#check TopComb.Steenrod.cf2
/-- info: 'TopComb.Steenrod.cf2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf2

#check TopComb.Steenrod.cf2_tmul
/-- info: 'TopComb.Steenrod.cf2_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf2_tmul

#check TopComb.Steenrod.cf2_T
/-- info: 'TopComb.Steenrod.cf2_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf2_T

#check TopComb.Steenrod.cf_id_ncone
/-- info: 'TopComb.Steenrod.cf_id_ncone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf_id_ncone

#check TopComb.Steenrod.cf2_id_nHc
/-- info: 'TopComb.Steenrod.cf2_id_nHc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf2_id_nHc

#check TopComb.Steenrod.cf_δ_bd_id
/-- info: 'TopComb.Steenrod.cf_δ_bd_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf_δ_bd_id

#check TopComb.Steenrod.cf2_δ_D
/-- info: 'TopComb.Steenrod.cf2_δ_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cf2_δ_D

#check TopComb.Steenrod.ndiag_self
/-- info: 'TopComb.Steenrod.ndiag_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ndiag_self

#check TopComb.Steenrod.pr_eq_zero_of_mem_Nd
/-- info: 'TopComb.Steenrod.pr_eq_zero_of_mem_Nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr_eq_zero_of_mem_Nd

#check TopComb.Steenrod.cupWith_ndiag_degree
/-- info: 'TopComb.Steenrod.cupWith_ndiag_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_ndiag_degree

#check TopComb.Steenrod.cupWith_ndiag_eq_zero
/-- info: 'TopComb.Steenrod.cupWith_ndiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_ndiag_eq_zero

#check TopComb.Steenrod.cupWith_ndiag_self
/-- info: 'TopComb.Steenrod.cupWith_ndiag_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_ndiag_self

#check TopComb.Steenrod.PC4
/-- info: 'TopComb.Steenrod.PC4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.PC4

#check TopComb.Steenrod.PC4.instAddCommGroup
/-- info: 'TopComb.Steenrod.PC4.instAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.PC4.instAddCommGroup

#check TopComb.Steenrod.PC4.hom_ext
/-- info: 'TopComb.Steenrod.PC4.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.PC4.hom_ext

#check TopComb.Steenrod.D4
/-- info: 'TopComb.Steenrod.D4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4

#check TopComb.Steenrod.D4_tmul
/-- info: 'TopComb.Steenrod.D4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_tmul

#check TopComb.Steenrod.T4
/-- info: 'TopComb.Steenrod.T4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T4

#check TopComb.Steenrod.T4_tmul
/-- info: 'TopComb.Steenrod.T4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T4_tmul

#check TopComb.Steenrod.P4
/-- info: 'TopComb.Steenrod.P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.P4

#check TopComb.Steenrod.P4_tmul
/-- info: 'TopComb.Steenrod.P4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.P4_tmul

#check TopComb.Steenrod.fs4
/-- info: 'TopComb.Steenrod.fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.fs4

#check TopComb.Steenrod.fs4_apply
/-- info: 'TopComb.Steenrod.fs4_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.fs4_apply

#check TopComb.Steenrod.aug4
/-- info: 'TopComb.Steenrod.aug4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4

#check TopComb.Steenrod.aug4_tmul
/-- info: 'TopComb.Steenrod.aug4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_tmul

#check TopComb.Steenrod.v2
/-- info: 'TopComb.Steenrod.v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.v2

#check TopComb.Steenrod.eps2
/-- info: 'TopComb.Steenrod.eps2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.eps2

#check TopComb.Steenrod.eps2_apply
/-- info: 'TopComb.Steenrod.eps2_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.eps2_apply

#check TopComb.Steenrod.H4
/-- info: 'TopComb.Steenrod.H4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.H4

#check TopComb.Steenrod.H4_tmul
/-- info: 'TopComb.Steenrod.H4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.H4_tmul

#check TopComb.Steenrod.aug2_D
/-- info: 'TopComb.Steenrod.aug2_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug2_D

#check TopComb.Steenrod.D_v2
/-- info: 'TopComb.Steenrod.D_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D_v2

#check TopComb.Steenrod.D4_H4
/-- info: 'TopComb.Steenrod.D4_H4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_H4

#check TopComb.Steenrod.P4_comp
/-- info: 'TopComb.Steenrod.P4_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.P4_comp

#check TopComb.Steenrod.D4_P4
/-- info: 'TopComb.Steenrod.D4_P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_P4

#check TopComb.Steenrod.D4_T4
/-- info: 'TopComb.Steenrod.D4_T4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_T4

#check TopComb.Steenrod.T4_P4
/-- info: 'TopComb.Steenrod.T4_P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T4_P4

#check TopComb.Steenrod.T4_T4
/-- info: 'TopComb.Steenrod.T4_T4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T4_T4

#check TopComb.Steenrod.aug4_T4
/-- info: 'TopComb.Steenrod.aug4_T4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_T4

#check TopComb.Steenrod.aug4_P4
/-- info: 'TopComb.Steenrod.aug4_P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_P4

#check TopComb.Steenrod.aug4_H4
/-- info: 'TopComb.Steenrod.aug4_H4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_H4

#check TopComb.Steenrod.aug4_fs4
/-- info: 'TopComb.Steenrod.aug4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_fs4

#check TopComb.Steenrod.D4_fs4
/-- info: 'TopComb.Steenrod.D4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_fs4

#check TopComb.Steenrod.T4_fs4
/-- info: 'TopComb.Steenrod.T4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.T4_fs4

#check TopComb.Steenrod.fs4_fs4
/-- info: 'TopComb.Steenrod.fs4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.fs4_fs4

#check TopComb.Steenrod.sym4
/-- info: 'TopComb.Steenrod.sym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym4

#check TopComb.Steenrod.sym4_apply
/-- info: 'TopComb.Steenrod.sym4_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym4_apply

#check TopComb.Steenrod.sym4_sym4
/-- info: 'TopComb.Steenrod.sym4_sym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym4_sym4

#check TopComb.Steenrod.D4_sym4
/-- info: 'TopComb.Steenrod.D4_sym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_sym4

#check TopComb.Steenrod.sym4_fs4
/-- info: 'TopComb.Steenrod.sym4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym4_fs4

#check TopComb.Steenrod.aug4_sym4
/-- info: 'TopComb.Steenrod.aug4_sym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_sym4

#check TopComb.Steenrod.prevSym4
/-- info: 'TopComb.Steenrod.prevSym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevSym4

#check TopComb.Steenrod.prevFace4
/-- info: 'TopComb.Steenrod.prevFace4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevFace4

#check TopComb.Steenrod.prevSym4_zero
/-- info: 'TopComb.Steenrod.prevSym4_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevSym4_zero

#check TopComb.Steenrod.prevSym4_succ
/-- info: 'TopComb.Steenrod.prevSym4_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevSym4_succ

#check TopComb.Steenrod.prevFace4_zero
/-- info: 'TopComb.Steenrod.prevFace4_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevFace4_zero

#check TopComb.Steenrod.prevFace4_succ
/-- info: 'TopComb.Steenrod.prevFace4_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevFace4_succ

#check TopComb.Steenrod.IsSystem4
/-- info: 'TopComb.Steenrod.IsSystem4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.IsSystem4

#check TopComb.Steenrod.htpy4
/-- info: 'TopComb.Steenrod.htpy4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.htpy4

#check TopComb.Steenrod.htpy4_eq
/-- info: 'TopComb.Steenrod.htpy4_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.htpy4_eq

#check TopComb.Steenrod.aug4_htpy4
/-- info: 'TopComb.Steenrod.aug4_htpy4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_htpy4

#check TopComb.Steenrod.aug4_prevSym4
/-- info: 'TopComb.Steenrod.aug4_prevSym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_prevSym4

#check TopComb.Steenrod.aug4_prevFace4
/-- info: 'TopComb.Steenrod.aug4_prevFace4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_prevFace4

#check TopComb.Steenrod.fs4_prevFace4
/-- info: 'TopComb.Steenrod.fs4_prevFace4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.fs4_prevFace4

#check TopComb.Steenrod.sym4_prevSym4
/-- info: 'TopComb.Steenrod.sym4_prevSym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sym4_prevSym4

#check TopComb.Steenrod.D4_htpy4
/-- info: 'TopComb.Steenrod.D4_htpy4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.D4_htpy4

#check TopComb.Steenrod.pr4
/-- info: 'TopComb.Steenrod.pr4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4

#check TopComb.Steenrod.pr4_tmul
/-- info: 'TopComb.Steenrod.pr4_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_tmul

#check TopComb.Steenrod.pr4_eq_zero_left
/-- info: 'TopComb.Steenrod.pr4_eq_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_eq_zero_left

#check TopComb.Steenrod.pr4_eq_zero_right
/-- info: 'TopComb.Steenrod.pr4_eq_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_eq_zero_right

#check TopComb.Steenrod.pr4_D4
/-- info: 'TopComb.Steenrod.pr4_D4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_D4

#check TopComb.Steenrod.pr4_T4
/-- info: 'TopComb.Steenrod.pr4_T4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_T4

#check TopComb.Steenrod.pr4_P4
/-- info: 'TopComb.Steenrod.pr4_P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_P4

#check TopComb.Steenrod.pr4_fs4
/-- info: 'TopComb.Steenrod.pr4_fs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_fs4

#check TopComb.Steenrod.op4
/-- info: 'TopComb.Steenrod.op4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.op4

#check TopComb.Steenrod.symOp4
/-- info: 'TopComb.Steenrod.symOp4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.symOp4

#check TopComb.Steenrod.pr4_prevSym4
/-- info: 'TopComb.Steenrod.pr4_prevSym4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_prevSym4

#check TopComb.Steenrod.pr4_prevFace4
/-- info: 'TopComb.Steenrod.pr4_prevFace4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_prevFace4

#check TopComb.Steenrod.std
/-- info: 'TopComb.Steenrod.std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.std

#check TopComb.Steenrod.top
/-- info: 'TopComb.Steenrod.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.top

#check TopComb.Steenrod.std_map_top
/-- info: 'TopComb.Steenrod.std_map_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.std_map_top

#check TopComb.Steenrod.ind
/-- info: 'TopComb.Steenrod.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ind

#check TopComb.Steenrod.ev_ind
/-- info: 'TopComb.Steenrod.ev_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ev_ind

#check TopComb.Steenrod.pairBasis
/-- info: 'TopComb.Steenrod.pairBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pairBasis

#check TopComb.Steenrod.pr_ind
/-- info: 'TopComb.Steenrod.pr_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr_ind

#check TopComb.Steenrod.eq_of_pr4
/-- info: 'TopComb.Steenrod.eq_of_pr4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.eq_of_pr4

#check TopComb.Steenrod.isSystem4_of_cobd
/-- info: 'TopComb.Steenrod.isSystem4_of_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.isSystem4_of_cobd

#check TopComb.Steenrod.dl
/-- info: 'TopComb.Steenrod.dl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.dl

#check TopComb.Steenrod.ev_cup_zero
/-- info: 'TopComb.Steenrod.ev_cup_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ev_cup_zero

#check TopComb.Steenrod.prodSystem
/-- info: 'TopComb.Steenrod.prodSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prodSystem

#check TopComb.Steenrod.pr4_tttComm
/-- info: 'TopComb.Steenrod.pr4_tttComm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_tttComm

#check TopComb.Steenrod.op4_prodSystem
/-- info: 'TopComb.Steenrod.op4_prodSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.op4_prodSystem

#check TopComb.Steenrod.cobd_cup_zero
/-- info: 'TopComb.Steenrod.cobd_cup_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd_cup_zero

#check TopComb.Steenrod.isSystem4_prodSystem
/-- info: 'TopComb.Steenrod.isSystem4_prodSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.isSystem4_prodSystem

#check TopComb.Steenrod.twist
/-- info: 'TopComb.Steenrod.twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.twist

#check TopComb.Steenrod.cupTwist
/-- info: 'TopComb.Steenrod.cupTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupTwist

#check TopComb.Steenrod.pr_twist
/-- info: 'TopComb.Steenrod.pr_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr_twist

#check TopComb.Steenrod.cupTwist_succ
/-- info: 'TopComb.Steenrod.cupTwist_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupTwist_succ

#check TopComb.Steenrod.cupTwist_self
/-- info: 'TopComb.Steenrod.cupTwist_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupTwist_self

#check TopComb.Steenrod.sumSystem
/-- info: 'TopComb.Steenrod.sumSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.sumSystem

#check TopComb.Steenrod.op4_sumSystem
/-- info: 'TopComb.Steenrod.op4_sumSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.op4_sumSystem

#check TopComb.Steenrod.cupTwist_add_left
/-- info: 'TopComb.Steenrod.cupTwist_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupTwist_add_left

#check TopComb.Steenrod.cobd_cupTwist
/-- info: 'TopComb.Steenrod.cobd_cupTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd_cupTwist

#check TopComb.Steenrod.symCupWith_succ_eq
/-- info: 'TopComb.Steenrod.symCupWith_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.symCupWith_succ_eq

#check TopComb.Steenrod.symSum
/-- info: 'TopComb.Steenrod.symSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.symSum

#check TopComb.Steenrod.isSystem4_sumSystem
/-- info: 'TopComb.Steenrod.isSystem4_sumSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.isSystem4_sumSystem

#check TopComb.Steenrod.oneC
/-- info: 'TopComb.Steenrod.oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.oneC

#check TopComb.Steenrod.ev_oneC
/-- info: 'TopComb.Steenrod.ev_oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.ev_oneC

#check TopComb.Steenrod.pr_oneC
/-- info: 'TopComb.Steenrod.pr_oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr_oneC

#check TopComb.Steenrod.pr4_oneC
/-- info: 'TopComb.Steenrod.pr4_oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.pr4_oneC

#check TopComb.Steenrod.cup_oneC_oneC
/-- info: 'TopComb.Steenrod.cup_oneC_oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cup_oneC_oneC

#check TopComb.Steenrod.cupWith_oneC
/-- info: 'TopComb.Steenrod.cupWith_oneC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_oneC

#check TopComb.Steenrod.aug4_prodSystem
/-- info: 'TopComb.Steenrod.aug4_prodSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.aug4_prodSystem

#check TopComb.Steenrod.cartanHtpy
/-- info: 'TopComb.Steenrod.cartanHtpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cartanHtpy

#check TopComb.Steenrod.cobd_cartanHtpy
/-- info: 'TopComb.Steenrod.cobd_cartanHtpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd_cartanHtpy

#check TopComb.Steenrod.prevCupWith
/-- info: 'TopComb.Steenrod.prevCupWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.prevCupWith

#check TopComb.Steenrod.cancel_mod_two
/-- info: 'TopComb.Steenrod.cancel_mod_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cancel_mod_two

#check TopComb.Steenrod.cobd_cupWith_cocycle
/-- info: 'TopComb.Steenrod.cobd_cupWith_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd_cupWith_cocycle

#check TopComb.Steenrod.cupWith_add_self
/-- info: 'TopComb.Steenrod.cupWith_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_add_self

#check TopComb.Steenrod.cobd_cupWith_cobd
/-- info: 'TopComb.Steenrod.cobd_cupWith_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cobd_cupWith_cobd

#check TopComb.Steenrod.cupWith_cobd_self
/-- info: 'TopComb.Steenrod.cupWith_cobd_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_cobd_self

#check TopComb.Steenrod.cupWith_change
/-- info: 'TopComb.Steenrod.cupWith_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_change

#check TopComb.Steenrod.cupWith_pull
/-- info: 'TopComb.Steenrod.cupWith_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cupWith_pull

#check TopComb.Steenrod.cup_zero_apply_of_degree
/-- info: 'TopComb.Steenrod.cup_zero_apply_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cup_zero_apply_of_degree

#check TopComb.Steenrod.cup_zero_degree
/-- info: 'TopComb.Steenrod.cup_zero_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Steenrod.cup_zero_degree

#check TopComb.CechBorel.twoCoeff
/-- info: 'TopComb.CechBorel.twoCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoCoeff

#check TopComb.CechBorel.invariantCochains
/-- info: 'TopComb.CechBorel.invariantCochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.invariantCochains

#check TopComb.CechBorel.ev_smul
/-- info: 'TopComb.CechBorel.ev_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ev_smul

#check TopComb.CechBorel.ev_eq_zero
/-- info: 'TopComb.CechBorel.ev_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ev_eq_zero

#check TopComb.CechBorel.pr_smul
/-- info: 'TopComb.CechBorel.pr_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pr_smul

#check TopComb.CechBorel.pr_eq_zero
/-- info: 'TopComb.CechBorel.pr_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pr_eq_zero

#check TopComb.CechBorel.cupWith_mem
/-- info: 'TopComb.CechBorel.cupWith_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupWith_mem

#check TopComb.CechBorel.cupSpans_left
/-- info: 'TopComb.CechBorel.cupSpans_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupSpans_left

#check TopComb.CechBorel.cupSpans_right
/-- info: 'TopComb.CechBorel.cupSpans_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupSpans_right

#check TopComb.CechBorel.cartanHtpy_mem
/-- info: 'TopComb.CechBorel.cartanHtpy_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cartanHtpy_mem

#check TopComb.CechBorel.cobd_succ_apply
/-- info: 'TopComb.CechBorel.cobd_succ_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_succ_apply

#check TopComb.CechBorel.cobd_mem
/-- info: 'TopComb.CechBorel.cobd_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_mem

#check TopComb.CechBorel.component
/-- info: 'TopComb.CechBorel.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.component

#check TopComb.CechBorel.fam
/-- info: 'TopComb.CechBorel.fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam

#check TopComb.CechBorel.fam_self
/-- info: 'TopComb.CechBorel.fam_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_self

#check TopComb.CechBorel.fam_ne
/-- info: 'TopComb.CechBorel.fam_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_ne

#check TopComb.CechBorel.fam_mem
/-- info: 'TopComb.CechBorel.fam_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_mem

#check TopComb.CechBorel.fam_add
/-- info: 'TopComb.CechBorel.fam_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_add

#check TopComb.CechBorel.fam_zero
/-- info: 'TopComb.CechBorel.fam_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_zero

#check TopComb.CechBorel.eq_fam
/-- info: 'TopComb.CechBorel.eq_fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_fam

#check TopComb.CechBorel.component_fam
/-- info: 'TopComb.CechBorel.component_fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.component_fam

#check TopComb.CechBorel.coboundary_component
/-- info: 'TopComb.CechBorel.coboundary_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_component

#check TopComb.CechBorel.cobd_fam
/-- info: 'TopComb.CechBorel.cobd_fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_fam

#check TopComb.CechBorel.invariantCocycles
/-- info: 'TopComb.CechBorel.invariantCocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.invariantCocycles

#check TopComb.CechBorel.mem_invariantCocycles
/-- info: 'TopComb.CechBorel.mem_invariantCocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_invariantCocycles

#check TopComb.CechBorel.cocycleComponent
/-- info: 'TopComb.CechBorel.cocycleComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleComponent

#check TopComb.CechBorel.famClass
/-- info: 'TopComb.CechBorel.famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass

#check TopComb.CechBorel.famClass_apply
/-- info: 'TopComb.CechBorel.famClass_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_apply

#check TopComb.CechBorel.famCocycle
/-- info: 'TopComb.CechBorel.famCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famCocycle

#check TopComb.CechBorel.famClass_famCocycle
/-- info: 'TopComb.CechBorel.famClass_famCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_famCocycle

#check TopComb.CechBorel.famClass_congr
/-- info: 'TopComb.CechBorel.famClass_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_congr

#check TopComb.CechBorel.famClass_eq_zero
/-- info: 'TopComb.CechBorel.famClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_eq_zero

#check TopComb.CechBorel.famClass_cobd
/-- info: 'TopComb.CechBorel.famClass_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_cobd

#check TopComb.CechBorel.famClass_eq_of_add
/-- info: 'TopComb.CechBorel.famClass_eq_of_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_eq_of_add

#check TopComb.CechBorel.famCup
/-- info: 'TopComb.CechBorel.famCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famCup

#check TopComb.CechBorel.famClass_cup
/-- info: 'TopComb.CechBorel.famClass_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_cup

#check TopComb.CechBorel.eq_of_lift_eq
/-- info: 'TopComb.CechBorel.eq_of_lift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_lift_eq

#check TopComb.CechBorel.liftAdditive
/-- info: 'TopComb.CechBorel.liftAdditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftAdditive

#check TopComb.CechBorel.liftAdditive_apply
/-- info: 'TopComb.CechBorel.liftAdditive_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.liftAdditive_apply

#check TopComb.CechBorel.ndiag_rel
/-- info: 'TopComb.CechBorel.ndiag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ndiag_rel

#check TopComb.CechBorel.famSelf
/-- info: 'TopComb.CechBorel.famSelf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famSelf

#check TopComb.CechBorel.sqClass
/-- info: 'TopComb.CechBorel.sqClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sqClass

#check TopComb.CechBorel.famClass_famSelf_add
/-- info: 'TopComb.CechBorel.famClass_famSelf_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_famSelf_add

#check TopComb.CechBorel.famClass_famSelf_cobd
/-- info: 'TopComb.CechBorel.famClass_famSelf_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_famSelf_cobd

#check TopComb.CechBorel.famCocycle_add
/-- info: 'TopComb.CechBorel.famCocycle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famCocycle_add

#check TopComb.CechBorel.sqClass_add
/-- info: 'TopComb.CechBorel.sqClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sqClass_add

#check TopComb.CechBorel.exists_fam_eq_cobd
/-- info: 'TopComb.CechBorel.exists_fam_eq_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fam_eq_cobd

#check TopComb.CechBorel.sqClass_eq_zero
/-- info: 'TopComb.CechBorel.sqClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sqClass_eq_zero

#check TopComb.CechBorel.tupleSqLinear
/-- info: 'TopComb.CechBorel.tupleSqLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSqLinear

#check TopComb.CechBorel.tupleSqLinear_cocycleClass
/-- info: 'TopComb.CechBorel.tupleSqLinear_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSqLinear_cocycleClass

#check TopComb.CechBorel.tupleSq
/-- info: 'TopComb.CechBorel.tupleSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq

#check TopComb.CechBorel.hom_tupleSq
/-- info: 'TopComb.CechBorel.hom_tupleSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.hom_tupleSq

#check TopComb.CechBorel.tupleSq_cocycleClass
/-- info: 'TopComb.CechBorel.tupleSq_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_cocycleClass

#check TopComb.CechBorel.famCocycle_cocycleComponent
/-- info: 'TopComb.CechBorel.famCocycle_cocycleComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famCocycle_cocycleComponent

#check TopComb.CechBorel.tupleSq_famClass
/-- info: 'TopComb.CechBorel.tupleSq_famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_famClass

#check TopComb.CechBorel.tupleSq_eq_zero
/-- info: 'TopComb.CechBorel.tupleSq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_eq_zero

#check TopComb.CechBorel.famCocycle_degree
/-- info: 'TopComb.CechBorel.famCocycle_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famCocycle_degree

#check TopComb.CechBorel.exists_famClass
/-- info: 'TopComb.CechBorel.exists_famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_famClass

#check TopComb.CechBorel.tupleSq_zero
/-- info: 'TopComb.CechBorel.tupleSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_zero

#check TopComb.CechBorel.tupleSq_self
/-- info: 'TopComb.CechBorel.tupleSq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_self

#check TopComb.CechBorel.pullC_mem
/-- info: 'TopComb.CechBorel.pullC_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullC_mem

#check TopComb.CechBorel.cobd_pullC
/-- info: 'TopComb.CechBorel.cobd_pullC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_pullC

#check TopComb.CechBorel.famPull
/-- info: 'TopComb.CechBorel.famPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famPull

#check TopComb.CechBorel.tupleCohomologyMap_famClass
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_famClass

#check TopComb.CechBorel.tupleSq_naturality
/-- info: 'TopComb.CechBorel.tupleSq_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_naturality

#check TopComb.CechBorel.fam_congr
/-- info: 'TopComb.CechBorel.fam_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fam_congr

#check TopComb.CechBorel.tripleConnecting_famClass
/-- info: 'TopComb.CechBorel.tripleConnecting_famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleConnecting_famClass

#check TopComb.CechBorel.tupleSq_connecting
/-- info: 'TopComb.CechBorel.tupleSq_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_connecting

#check TopComb.CechBorel.sum_antidiagonal_eq_sum_fin
/-- info: 'TopComb.CechBorel.sum_antidiagonal_eq_sum_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_antidiagonal_eq_sum_fin

#check TopComb.CechBorel.famSelf_degree
/-- info: 'TopComb.CechBorel.famSelf_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famSelf_degree

#check TopComb.CechBorel.sum_famCup_val
/-- info: 'TopComb.CechBorel.sum_famCup_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_famCup_val

#check TopComb.CechBorel.famClass_famSelf_famCup
/-- info: 'TopComb.CechBorel.famClass_famSelf_famCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_famSelf_famCup

#check TopComb.CechBorel.tupleSq_cup
/-- info: 'TopComb.CechBorel.tupleSq_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSq_cup

#check TopComb.CechBorel.sqDiagram
/-- info: 'TopComb.CechBorel.sqDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sqDiagram

#check TopComb.CechBorel.sq
/-- info: 'TopComb.CechBorel.sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq

#check TopComb.CechBorel.toCohomologyIn_sq
/-- info: 'TopComb.CechBorel.toCohomologyIn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_sq

#check TopComb.CechBorel.sq_toCohomologyIn
/-- info: 'TopComb.CechBorel.sq_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_toCohomologyIn

#check TopComb.CechBorel.sq_eq_zero
/-- info: 'TopComb.CechBorel.sq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_eq_zero

#check TopComb.CechBorel.sq_zero
/-- info: 'TopComb.CechBorel.sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_zero

#check TopComb.CechBorel.sq_self
/-- info: 'TopComb.CechBorel.sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_self

#check TopComb.CechBorel.sq_cup
/-- info: 'TopComb.CechBorel.sq_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_cup

#check TopComb.CechBorel.sq_naturality
/-- info: 'TopComb.CechBorel.sq_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_naturality

#check TopComb.CechBorel.cohomologyInMap_sq
/-- info: 'TopComb.CechBorel.cohomologyInMap_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_sq

#check TopComb.CechBorel.sq_connecting
/-- info: 'TopComb.CechBorel.sq_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_connecting

#check TopComb.Cech.sq
/-- info: 'TopComb.Cech.sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq

#check TopComb.Cech.trivialGroupIso_sq
/-- info: 'TopComb.Cech.trivialGroupIso_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialGroupIso_sq

#check TopComb.Cech.trivialGroupIso_sq_apply
/-- info: 'TopComb.Cech.trivialGroupIso_sq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialGroupIso_sq_apply

#check TopComb.Cech.exists_trivialGroupIso_eq
/-- info: 'TopComb.Cech.exists_trivialGroupIso_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_trivialGroupIso_eq

#check TopComb.Cech.sq_eq_zero
/-- info: 'TopComb.Cech.sq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_eq_zero

#check TopComb.Cech.sq_zero
/-- info: 'TopComb.Cech.sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_zero

#check TopComb.Cech.sq_self
/-- info: 'TopComb.Cech.sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_self

#check TopComb.Cech.sq_cup
/-- info: 'TopComb.Cech.sq_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_cup

#check TopComb.Cech.sq_naturality
/-- info: 'TopComb.Cech.sq_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_naturality

#check TopComb.Cech.cohomologyMap_sq
/-- info: 'TopComb.Cech.cohomologyMap_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_sq

#check TopComb.CechBorel.toCech_sq
/-- info: 'TopComb.CechBorel.toCech_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_sq

#check TopComb.CechBorel.toCech_sq_apply
/-- info: 'TopComb.CechBorel.toCech_sq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_sq_apply

#check TopComb.CechBorel.toFixedSpace_sq
/-- info: 'TopComb.CechBorel.toFixedSpace_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSpace_sq

#check TopComb.CechBorel.fixedRestriction_sq
/-- info: 'TopComb.CechBorel.fixedRestriction_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRestriction_sq

#check TopComb.CechBorel.fromBase_sq
/-- info: 'TopComb.CechBorel.fromBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_sq

#check TopComb.CechBorel.fromBase_sq_apply
/-- info: 'TopComb.CechBorel.fromBase_sq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_sq_apply

#check TopComb.CechBorel.sq_act
/-- info: 'TopComb.CechBorel.sq_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_act

#check TopComb.CechBorel.eq_mul_of_ne
/-- info: 'TopComb.CechBorel.eq_mul_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_mul_of_ne

#check TopComb.CechBorel.mul_self_of_card_two
/-- info: 'TopComb.CechBorel.mul_self_of_card_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mul_self_of_card_two

#check TopComb.CechBorel.norm
/-- info: 'TopComb.CechBorel.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm

#check TopComb.CechBorel.sigma
/-- info: 'TopComb.CechBorel.sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigma

#check TopComb.CechBorel.sigma_ne
/-- info: 'TopComb.CechBorel.sigma_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigma_ne

#check TopComb.CechBorel.sigma_one
/-- info: 'TopComb.CechBorel.sigma_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigma_one

#check TopComb.CechBorel.norm_add
/-- info: 'TopComb.CechBorel.norm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_add

#check TopComb.CechBorel.norm_zero
/-- info: 'TopComb.CechBorel.norm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_zero

#check TopComb.CechBorel.cup_sigma_succ
/-- info: 'TopComb.CechBorel.cup_sigma_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_sigma_succ

#check TopComb.CechBorel.cup_sigma_zero
/-- info: 'TopComb.CechBorel.cup_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cup_sigma_zero

#check TopComb.CechBorel.cobd_sigma
/-- info: 'TopComb.CechBorel.cobd_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_sigma

#check TopComb.CechBorel.cobd_norm
/-- info: 'TopComb.CechBorel.cobd_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_norm

#check TopComb.CechBorel.tot
/-- info: 'TopComb.CechBorel.tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot

#check TopComb.CechBorel.tot_succ
/-- info: 'TopComb.CechBorel.tot_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_succ

#check TopComb.CechBorel.tot_add
/-- info: 'TopComb.CechBorel.tot_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_add

#check TopComb.CechBorel.tot_zero
/-- info: 'TopComb.CechBorel.tot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_zero

#check TopComb.CechBorel.tot_succ_of_eq_zero
/-- info: 'TopComb.CechBorel.tot_succ_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_succ_of_eq_zero

#check TopComb.CechBorel.famDiff
/-- info: 'TopComb.CechBorel.famDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famDiff

#check TopComb.CechBorel.cobd_tot
/-- info: 'TopComb.CechBorel.cobd_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_tot

#check TopComb.CechBorel.square
/-- info: 'TopComb.CechBorel.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.square

#check TopComb.CechBorel.square_eq_zero
/-- info: 'TopComb.CechBorel.square_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.square_eq_zero

#check TopComb.CechBorel.famDiff_square
/-- info: 'TopComb.CechBorel.famDiff_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famDiff_square

#check TopComb.CechBorel.cobd_tot_square
/-- info: 'TopComb.CechBorel.cobd_tot_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_tot_square

#check TopComb.CechBorel.squareHtpy
/-- info: 'TopComb.CechBorel.squareHtpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.squareHtpy

#check TopComb.CechBorel.famDiff_squareHtpy
/-- info: 'TopComb.CechBorel.famDiff_squareHtpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famDiff_squareHtpy

#check TopComb.CechBorel.tot_square_add_cobd
/-- info: 'TopComb.CechBorel.tot_square_add_cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_square_add_cobd

#check TopComb.CechBorel.twoCoinduced
/-- info: 'TopComb.CechBorel.twoCoinduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoCoinduced

#check TopComb.CechBorel.IsEquivariantFam
/-- info: 'TopComb.CechBorel.IsEquivariantFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam

#check TopComb.CechBorel.IsEquivariantFam.ev_smul
/-- info: 'TopComb.CechBorel.IsEquivariantFam.ev_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.ev_smul

#check TopComb.CechBorel.IsEquivariantFam.ev_eq_zero
/-- info: 'TopComb.CechBorel.IsEquivariantFam.ev_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.ev_eq_zero

#check TopComb.CechBorel.IsEquivariantFam.add
/-- info: 'TopComb.CechBorel.IsEquivariantFam.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.add

#check TopComb.CechBorel.IsEquivariantFam.translate
/-- info: 'TopComb.CechBorel.IsEquivariantFam.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.translate

#check TopComb.CechBorel.IsEquivariantFam.cupWith
/-- info: 'TopComb.CechBorel.IsEquivariantFam.cupWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.cupWith

#check TopComb.CechBorel.IsEquivariantFam.cobd
/-- info: 'TopComb.CechBorel.IsEquivariantFam.cobd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsEquivariantFam.cobd

#check TopComb.CechBorel.isEquivariantFam_square
/-- info: 'TopComb.CechBorel.isEquivariantFam_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isEquivariantFam_square

#check TopComb.CechBorel.isEquivariantFam_squareHtpy
/-- info: 'TopComb.CechBorel.isEquivariantFam_squareHtpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isEquivariantFam_squareHtpy

#check TopComb.CechBorel.norm_mem
/-- info: 'TopComb.CechBorel.norm_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_mem

#check TopComb.CechBorel.sigma_mem
/-- info: 'TopComb.CechBorel.sigma_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigma_mem

#check TopComb.CechBorel.not_spans_bot
/-- info: 'TopComb.CechBorel.not_spans_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.not_spans_bot

#check TopComb.CechBorel.tot_mem
/-- info: 'TopComb.CechBorel.tot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_mem

#check TopComb.CechBorel.compFam
/-- info: 'TopComb.CechBorel.compFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.compFam

#check TopComb.CechBorel.compFam_self
/-- info: 'TopComb.CechBorel.compFam_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.compFam_self

#check TopComb.CechBorel.compFam_ne
/-- info: 'TopComb.CechBorel.compFam_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.compFam_ne

#check TopComb.CechBorel.compFam_add
/-- info: 'TopComb.CechBorel.compFam_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.compFam_add

#check TopComb.CechBorel.isEquivariantFam_compFam
/-- info: 'TopComb.CechBorel.isEquivariantFam_compFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isEquivariantFam_compFam

#check TopComb.CechBorel.cobd_compFam
/-- info: 'TopComb.CechBorel.cobd_compFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_compFam

#check TopComb.CechBorel.cobd_compFam_cocycle
/-- info: 'TopComb.CechBorel.cobd_compFam_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cobd_compFam_cocycle

#check TopComb.CechBorel.steenrodCocycle
/-- info: 'TopComb.CechBorel.steenrodCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodCocycle

#check TopComb.CechBorel.famClass_steenrodCocycle_congr
/-- info: 'TopComb.CechBorel.famClass_steenrodCocycle_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.famClass_steenrodCocycle_congr

#check TopComb.CechBorel.tupleSteenrod
/-- info: 'TopComb.CechBorel.tupleSteenrod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSteenrod

#check TopComb.CechBorel.tupleSteenrod_cocycleClass
/-- info: 'TopComb.CechBorel.tupleSteenrod_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSteenrod_cocycleClass

#check TopComb.CechBorel.pullC_sigma
/-- info: 'TopComb.CechBorel.pullC_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullC_sigma

#check TopComb.CechBorel.pullC_cup
/-- info: 'TopComb.CechBorel.pullC_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullC_cup

#check TopComb.CechBorel.pullC_tot
/-- info: 'TopComb.CechBorel.pullC_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullC_tot

#check TopComb.CechBorel.pullC_square
/-- info: 'TopComb.CechBorel.pullC_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullC_square

#check TopComb.CechBorel.tot_one
/-- info: 'TopComb.CechBorel.tot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tot_one

#check TopComb.CechBorel.tupleSteenrod_naturality
/-- info: 'TopComb.CechBorel.tupleSteenrod_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSteenrod_naturality

#check TopComb.CechBorel.evalAt
/-- info: 'TopComb.CechBorel.evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalAt

#check TopComb.CechBorel.tupleCohomologyMap_evalAt
/-- info: 'TopComb.CechBorel.tupleCohomologyMap_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleCohomologyMap_evalAt

#check TopComb.CechBorel.tupleSteenrod_fibre
/-- info: 'TopComb.CechBorel.tupleSteenrod_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSteenrod_fibre

#check TopComb.CechBorel.sigmaCocycle
/-- info: 'TopComb.CechBorel.sigmaCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigmaCocycle

#check TopComb.CechBorel.sigmaCup
/-- info: 'TopComb.CechBorel.sigmaCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigmaCup

#check TopComb.CechBorel.constTot
/-- info: 'TopComb.CechBorel.constTot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constTot

#check TopComb.CechBorel.constTot_val
/-- info: 'TopComb.CechBorel.constTot_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.constTot_val

#check TopComb.CechBorel.tupleSteenrod_const
/-- info: 'TopComb.CechBorel.tupleSteenrod_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tupleSteenrod_const

#check TopComb.CechBorel.nerveSteenrod
/-- info: 'TopComb.CechBorel.nerveSteenrod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveSteenrod

#check TopComb.CechBorel.nerveMap_nerveSteenrod
/-- info: 'TopComb.CechBorel.nerveMap_nerveSteenrod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_nerveSteenrod

#check TopComb.CechBorel.toCohomologyIn_nerveSteenrod_congr
/-- info: 'TopComb.CechBorel.toCohomologyIn_nerveSteenrod_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_nerveSteenrod_congr

#check TopComb.CechBorel.steenrodMap
/-- info: 'TopComb.CechBorel.steenrodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodMap

#check TopComb.CechBorel.steenrodMap_toCohomologyIn
/-- info: 'TopComb.CechBorel.steenrodMap_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodMap_toCohomologyIn

#check TopComb.CechBorel.steenrodMap_naturality
/-- info: 'TopComb.CechBorel.steenrodMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodMap_naturality

#check TopComb.CechBorel.toFibre_steenrodMap
/-- info: 'TopComb.CechBorel.toFibre_steenrodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFibre_steenrodMap

#check TopComb.CechBorel.cohomologyInMap_evalAt
/-- info: 'TopComb.CechBorel.cohomologyInMap_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_evalAt

#check TopComb.CechBorel.steenrodClass
/-- info: 'TopComb.CechBorel.steenrodClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodClass

#check TopComb.CechBorel.steenrodClass_shapiroIso
/-- info: 'TopComb.CechBorel.steenrodClass_shapiroIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodClass_shapiroIso

#check TopComb.CechBorel.exists_shapiroIso_eq
/-- info: 'TopComb.CechBorel.exists_shapiroIso_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_shapiroIso_eq

#check TopComb.CechBorel.trivialGroupIso_evalAt
/-- info: 'TopComb.CechBorel.trivialGroupIso_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_evalAt

#check TopComb.CechBorel.toCech_steenrodClass
/-- info: 'TopComb.CechBorel.toCech_steenrodClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_steenrodClass

#check TopComb.CechBorel.shapiroIso_naturality
/-- info: 'TopComb.CechBorel.shapiroIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shapiroIso_naturality

#check TopComb.CechBorel.steenrodClass_naturality
/-- info: 'TopComb.CechBorel.steenrodClass_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodClass_naturality

#check TopComb.CechBorel.classPow
/-- info: 'TopComb.CechBorel.classPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classPow

#check TopComb.CechBorel.nerveSigma
/-- info: 'TopComb.CechBorel.nerveSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveSigma

#check TopComb.CechBorel.nerveMap_nerveSigma
/-- info: 'TopComb.CechBorel.nerveMap_nerveSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveMap_nerveSigma

#check TopComb.CechBorel.sigmaClass
/-- info: 'TopComb.CechBorel.sigmaClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigmaClass

#check TopComb.CechBorel.fromPoint_sigmaClass
/-- info: 'TopComb.CechBorel.fromPoint_sigmaClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromPoint_sigmaClass

#check TopComb.CechBorel.sigmaClass_ne_zero
/-- info: 'TopComb.CechBorel.sigmaClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigmaClass_ne_zero

#check TopComb.CechBorel.sigmaClass_eq
/-- info: 'TopComb.CechBorel.sigmaClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sigmaClass_eq

#check TopComb.CechBorel.toCohomologyIn_constTot
/-- info: 'TopComb.CechBorel.toCohomologyIn_constTot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_constTot

#check TopComb.CechBorel.steenrodMap_const
/-- info: 'TopComb.CechBorel.steenrodMap_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodMap_const

#check TopComb.CechBorel.steenrodClass_toCech
/-- info: 'TopComb.CechBorel.steenrodClass_toCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodClass_toCech

#check TopComb.CechBorel.steenrodClass_of_trivial
/-- info: 'TopComb.CechBorel.steenrodClass_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.steenrodClass_of_trivial

#check TopComb.CechBorel.cechFixedRestriction
/-- info: 'TopComb.CechBorel.cechFixedRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cechFixedRestriction

#check TopComb.CechBorel.smul_fixedPreimage_subset
/-- info: 'TopComb.CechBorel.smul_fixedPreimage_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_fixedPreimage_subset

#check TopComb.CechBorel.fixedRestriction_steenrodClass
/-- info: 'TopComb.CechBorel.fixedRestriction_steenrodClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRestriction_steenrodClass

#check TopComb.CechBorel.cohomologyInMap_add_coeff
/-- info: 'TopComb.CechBorel.cohomologyInMap_add_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_add_coeff

#check TopComb.CechBorel.toCech_transfer_two
/-- info: 'TopComb.CechBorel.toCech_transfer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_transfer_two

#check TopComb.CechBorel.zmod_two_add_self
/-- info: 'TopComb.CechBorel.zmod_two_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.zmod_two_add_self

#check TopComb.CechBorel.exists_generator_two
/-- info: 'TopComb.CechBorel.exists_generator_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_generator_two

#check TopComb.CechBorel.restrict_ne_zero_of_fixedRestriction_ne_zero
/-- info: 'TopComb.CechBorel.restrict_ne_zero_of_fixedRestriction_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_ne_zero_of_fixedRestriction_ne_zero

#check TopComb.CechBorel.restrict_ne_zero_of_totallyNonhomologous
/-- info: 'TopComb.CechBorel.restrict_ne_zero_of_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_ne_zero_of_totallyNonhomologous

#check TopComb.CechBorel.restrict_ne_zero_of_cup_smul_ne_zero
/-- info: 'TopComb.CechBorel.restrict_ne_zero_of_cup_smul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_ne_zero_of_cup_smul_ne_zero

#check TopComb.CechBorel.nonempty_fixedPoints_of_ne_zero
/-- info: 'TopComb.CechBorel.nonempty_fixedPoints_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nonempty_fixedPoints_of_ne_zero

#check TopComb.CechBorel.eq_self_of_finrank_eq_one
/-- info: 'TopComb.CechBorel.eq_self_of_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_self_of_finrank_eq_one

#check TopComb.CechBorel.intCast_alternating_sum
/-- info: 'TopComb.CechBorel.intCast_alternating_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.intCast_alternating_sum

#check TopComb.CechBorel.exists_odd_middle
/-- info: 'TopComb.CechBorel.exists_odd_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_odd_middle

#check TopComb.CechBorel.cupTwo
/-- info: 'TopComb.CechBorel.cupTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupTwo

#check TopComb.CechBorel.pairCup_eq_cupTwo
/-- info: 'TopComb.CechBorel.pairCup_eq_cupTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup_eq_cupTwo

#check TopComb.CechBorel.ringCup_eq_cupTwo
/-- info: 'TopComb.CechBorel.ringCup_eq_cupTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringCup_eq_cupTwo

#check TopComb.CechBorel.cupTwo_comm
/-- info: 'TopComb.CechBorel.cupTwo_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupTwo_comm

#check TopComb.CechBorel.exists_generators_of_sphereProduct
/-- info: 'TopComb.CechBorel.exists_generators_of_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_generators_of_sphereProduct

#check TopComb.CechBorel.cupTwo_ne_zero_of_sphereProduct
/-- info: 'TopComb.CechBorel.cupTwo_ne_zero_of_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupTwo_ne_zero_of_sphereProduct

#check TopComb.CechBorel.pullTwo
/-- info: 'TopComb.CechBorel.pullTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullTwo

#check TopComb.CechBorel.pullTwo_pullTwo
/-- info: 'TopComb.CechBorel.pullTwo_pullTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullTwo_pullTwo

#check TopComb.CechBorel.injective_pullTwo
/-- info: 'TopComb.CechBorel.injective_pullTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_pullTwo

#check TopComb.CechBorel.isModCohomologySphere_fixedPoints_of_sphereProduct
/-- info: 'TopComb.CechBorel.isModCohomologySphere_fixedPoints_of_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isModCohomologySphere_fixedPoints_of_sphereProduct

#check TopComb.CechBorel.exists_restrict_ne_zero_of_odd_eulerChar
/-- info: 'TopComb.CechBorel.exists_restrict_ne_zero_of_odd_eulerChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_restrict_ne_zero_of_odd_eulerChar
