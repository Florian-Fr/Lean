module

import TopComb.Cech.Homotopy

/-! # Axiom audit of the library: homotopy invariance of Čech cohomology

Prints the statements on locally finite chains of contiguous simplicial maps (the sum of the prism
operators of all steps is a chain homotopy) and on the homotopy invariance of Čech cohomology for
paracompact Hausdorff spaces (homotopic maps of pairs induce equal maps, homotopy equivalences
and deformation retracts induce isomorphisms), used for Corollary III.7.14 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechHomotopy.lean`. -/

#check TopComb.Smith.not_injective_prismTuple
/-- info: 'TopComb.Smith.not_injective_prismTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.not_injective_prismTuple

#check TopComb.Smith.prism_single_eq_zero_of_eqOn
/-- info: 'TopComb.Smith.prism_single_eq_zero_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_single_eq_zero_of_eqOn

#check TopComb.Smith.cellBound
/-- info: 'TopComb.Smith.cellBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cellBound

#check TopComb.Smith.seqPrism
/-- info: 'TopComb.Smith.seqPrism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqPrism

#check TopComb.Smith.prism_single_eq_zero_of_cellBound_le
/-- info: 'TopComb.Smith.prism_single_eq_zero_of_cellBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_single_eq_zero_of_cellBound_le

#check TopComb.Smith.seqPrism_single
/-- info: 'TopComb.Smith.seqPrism_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqPrism_single

#check TopComb.Smith.cellBound_face_le
/-- info: 'TopComb.Smith.cellBound_face_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cellBound_face_le

#check TopComb.Smith.sum_range_map_sub
/-- info: 'TopComb.Smith.sum_range_map_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sum_range_map_sub

#check TopComb.Smith.map_single_eq_of_cellBound_le
/-- info: 'TopComb.Smith.map_single_eq_of_cellBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_single_eq_of_cellBound_le

#check TopComb.Smith.boundary_comp_seqPrism_add_seqPrism_comp_boundary
/-- info: 'TopComb.Smith.boundary_comp_seqPrism_add_seqPrism_comp_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_seqPrism_add_seqPrism_comp_boundary

#check TopComb.Smith.boundary_comp_seqPrism_zero
/-- info: 'TopComb.Smith.boundary_comp_seqPrism_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_seqPrism_zero

#check TopComb.Smith.RelChain.proj_seqPrism_single_of_mem
/-- info: 'TopComb.Smith.RelChain.proj_seqPrism_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.proj_seqPrism_single_of_mem

#check TopComb.Smith.RelChain.seqPrism
/-- info: 'TopComb.Smith.RelChain.seqPrism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.seqPrism

#check TopComb.Smith.RelChain.seqPrism_comp_proj
/-- info: 'TopComb.Smith.RelChain.seqPrism_comp_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.seqPrism_comp_proj

#check TopComb.Smith.RelChain.boundary_comp_seqPrism_add_seqPrism_comp_boundary
/-- info: 'TopComb.Smith.RelChain.boundary_comp_seqPrism_add_seqPrism_comp_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_comp_seqPrism_add_seqPrism_comp_boundary

#check TopComb.Smith.RelChain.boundary_comp_seqPrism_zero
/-- info: 'TopComb.Smith.RelChain.boundary_comp_seqPrism_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_comp_seqPrism_zero

#check TopComb.Smith.seqRelChainHomotopy
/-- info: 'TopComb.Smith.seqRelChainHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqRelChainHomotopy

#check TopComb.Smith.homologyMap_eq_of_seqContiguous
/-- info: 'TopComb.Smith.homologyMap_eq_of_seqContiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_eq_of_seqContiguous

#check TopComb.Smith.cohomologyMap_eq_of_seqContiguous
/-- info: 'TopComb.Smith.cohomologyMap_eq_of_seqContiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_eq_of_seqContiguous

#check TopComb.Cech.HasSlabs
/-- info: 'TopComb.Cech.HasSlabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasSlabs

#check TopComb.Cech.exists_hasSlabs
/-- info: 'TopComb.Cech.exists_hasSlabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_hasSlabs

#check TopComb.Cech.exists_scale
/-- info: 'TopComb.Cech.exists_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_scale

#check TopComb.Cech.stepTime
/-- info: 'TopComb.Cech.stepTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stepTime

#check TopComb.Cech.stepTime_zero
/-- info: 'TopComb.Cech.stepTime_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stepTime_zero

#check TopComb.Cech.stepTime_eq_one
/-- info: 'TopComb.Cech.stepTime_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stepTime_eq_one

#check TopComb.Cech.abs_stepTime_sub_le
/-- info: 'TopComb.Cech.abs_stepTime_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.abs_stepTime_sub_le

#check TopComb.Cech.stepTime_le_succ
/-- info: 'TopComb.Cech.stepTime_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stepTime_le_succ

#check TopComb.Cech.stepTime_succ_le
/-- info: 'TopComb.Cech.stepTime_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stepTime_succ_le

#check TopComb.Cech.exists_seq_projections
/-- info: 'TopComb.Cech.exists_seq_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_seq_projections

#check TopComb.Cech.cohomologyMap_prodMk_zero_eq_one
/-- info: 'TopComb.Cech.cohomologyMap_prodMk_zero_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_prodMk_zero_eq_one

#check TopComb.Cech.cohomologyMap_eq_of_homotopy
/-- info: 'TopComb.Cech.cohomologyMap_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_of_homotopy

#check TopComb.Cech.cohomologyIsoOfHomotopyEquivPair
/-- info: 'TopComb.Cech.cohomologyIsoOfHomotopyEquivPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfHomotopyEquivPair

#check TopComb.Cech.cohomologyIsoOfHomotopyEquivPair_hom
/-- info: 'TopComb.Cech.cohomologyIsoOfHomotopyEquivPair_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfHomotopyEquivPair_hom

#check TopComb.Cech.cohomologyIsoOfHomotopyEquiv
/-- info: 'TopComb.Cech.cohomologyIsoOfHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfHomotopyEquiv

#check TopComb.Cech.cohomologyIsoOfHomotopyEquiv_hom
/-- info: 'TopComb.Cech.cohomologyIsoOfHomotopyEquiv_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfHomotopyEquiv_hom

#check TopComb.Cech.isIso_cohomologyMap_of_deformationRetract
/-- info: 'TopComb.Cech.isIso_cohomologyMap_of_deformationRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_of_deformationRetract
