module

import TopComb.GCW.PrescribedFixedDegree.Algebra
import TopComb.GCW.PrescribedFixedDegree.CellHomology
import TopComb.GCW.PrescribedFixedDegree.EquivariantCells
import TopComb.GCW.PrescribedFixedDegree.WedgeCells
import TopComb.GCW.PrescribedFixedDegree.RelationComplex
import TopComb.GCW.PrescribedFixedDegree.Degree

/-! Complexes homotopy equivalent to spheres with fixed point sets of prescribed degree:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check TopComb.addSummandHom
/--
info: 'TopComb.addSummandHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandHom

#check TopComb.addSummandInv
/--
info: 'TopComb.addSummandInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandInv

#check TopComb.addSummandHom_apply_zero
/--
info: 'TopComb.addSummandHom_apply_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandHom_apply_zero

#check TopComb.addSummandHom_apply_succ
/--
info: 'TopComb.addSummandHom_apply_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandHom_apply_succ

#check TopComb.addSummandInv_fst
/--
info: 'TopComb.addSummandInv_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandInv_fst

#check TopComb.addSummandInv_snd
/--
info: 'TopComb.addSummandInv_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandInv_snd

#check TopComb.addSummandEquiv
/--
info: 'TopComb.addSummandEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addSummandEquiv

#check TopComb.augmentationInt
/--
info: 'TopComb.augmentationInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augmentationInt

#check TopComb.augmentationInt_single
/--
info: 'TopComb.augmentationInt_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augmentationInt_single

#check TopComb.dvdIdeal
/--
info: 'TopComb.dvdIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvdIdeal

#check TopComb.mem_dvdIdeal
/--
info: 'TopComb.mem_dvdIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_dvdIdeal

#check TopComb.groupSum
/--
info: 'TopComb.groupSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupSum

#check TopComb.augmentationInt_groupSum
/--
info: 'TopComb.augmentationInt_groupSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augmentationInt_groupSum

#check TopComb.mul_groupSum
/--
info: 'TopComb.mul_groupSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_groupSum

#check TopComb.dvdRetraction
/--
info: 'TopComb.dvdRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvdRetraction

#check TopComb.dvdSection
/--
info: 'TopComb.dvdSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvdSection

#check TopComb.dvdRetraction_comp_dvdSection
/--
info: 'TopComb.dvdRetraction_comp_dvdSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvdRetraction_comp_dvdSection

#check TopComb.TrivialInt
/--
info: 'TopComb.TrivialInt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialInt

#check TopComb.trivialIntEquiv
/--
info: 'TopComb.trivialIntEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntEquiv

#check TopComb.trivialIntEquiv_smul
/--
info: 'TopComb.trivialIntEquiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntEquiv_smul

#check TopComb.single_one_smul_trivialInt
/--
info: 'TopComb.single_one_smul_trivialInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.single_one_smul_trivialInt

#check TopComb.prodKerEquiv
/--
info: 'TopComb.prodKerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodKerEquiv

#check TopComb.prodKerEquiv_symm_fst
/--
info: 'TopComb.prodKerEquiv_symm_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodKerEquiv_symm_fst

#check TopComb.mulAddAugmentation
/--
info: 'TopComb.mulAddAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulAddAugmentation

#check TopComb.mulAddSection
/--
info: 'TopComb.mulAddSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulAddSection

#check TopComb.mulAddAugmentation_comp_mulAddSection
/--
info: 'TopComb.mulAddAugmentation_comp_mulAddSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulAddAugmentation_comp_mulAddSection

#check TopComb.kerMulAddAugmentationEquiv
/--
info: 'TopComb.kerMulAddAugmentationEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kerMulAddAugmentationEquiv

#check TopComb.exists_trivialInt_prod_free_equiv
/--
info: 'TopComb.exists_trivialInt_prod_free_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trivialInt_prod_free_equiv

#check TopComb.weightedAugmentation
/--
info: 'TopComb.weightedAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedAugmentation

#check TopComb.weightedAugmentation_single_none
/--
info: 'TopComb.weightedAugmentation_single_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedAugmentation_single_none

#check TopComb.weightedAugmentation_single_some
/--
info: 'TopComb.weightedAugmentation_single_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedAugmentation_single_some

#check TopComb.trivialIntProdBasis
/--
info: 'TopComb.trivialIntProdBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntProdBasis

#check TopComb.trivialIntProdBasis_none
/--
info: 'TopComb.trivialIntProdBasis_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntProdBasis_none

#check TopComb.trivialIntProdBasis_some
/--
info: 'TopComb.trivialIntProdBasis_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntProdBasis_some

#check TopComb.trivialIntProdBasis_smul
/--
info: 'TopComb.trivialIntProdBasis_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntProdBasis_smul

#check TopComb.mapDomain_smul_trivialIntProdBasis_repr
/--
info: 'TopComb.mapDomain_smul_trivialIntProdBasis_repr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDomain_smul_trivialIntProdBasis_repr

#check TopComb.exists_equivariant_relations
/--
info: 'TopComb.exists_equivariant_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_relations

#check TopComb.isZero_singularHomology_cellAttachment_of_linearIndependent
/--
info: 'TopComb.isZero_singularHomology_cellAttachment_of_linearIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_cellAttachment_of_linearIndependent

#check TopComb.EquivariantCells
/--
info: 'TopComb.EquivariantCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells

#check TopComb.EquivariantCells.Total
/--
info: 'TopComb.EquivariantCells.Total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.Total

#check TopComb.EquivariantCells.incl
/--
info: 'TopComb.EquivariantCells.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.incl

#check TopComb.EquivariantCells.cellMap
/--
info: 'TopComb.EquivariantCells.cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.cellMap

#check TopComb.EquivariantCells.isClosedEmbedding_incl
/--
info: 'TopComb.EquivariantCells.isClosedEmbedding_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.isClosedEmbedding_incl

#check TopComb.EquivariantCells.incl_φ
/--
info: 'TopComb.EquivariantCells.incl_φ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.incl_φ

#check TopComb.EquivariantCells.hom_ext
/--
info: 'TopComb.EquivariantCells.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.hom_ext

#check TopComb.EquivariantCells.translation
/--
info: 'TopComb.EquivariantCells.translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.translation

#check TopComb.EquivariantCells.translation_incl
/--
info: 'TopComb.EquivariantCells.translation_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.translation_incl

#check TopComb.EquivariantCells.translation_cellMap
/--
info: 'TopComb.EquivariantCells.translation_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.translation_cellMap

#check TopComb.EquivariantCells.smul_incl
/--
info: 'TopComb.EquivariantCells.smul_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.smul_incl

#check TopComb.EquivariantCells.smul_cellMap
/--
info: 'TopComb.EquivariantCells.smul_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.smul_cellMap

#check TopComb.EquivariantCells.relCWComplex
/--
info: 'TopComb.EquivariantCells.relCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.relCWComplex

#check TopComb.EquivariantCells.openCellSet
/--
info: 'TopComb.EquivariantCells.openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.openCellSet

#check TopComb.EquivariantCells.cellEquiv
/--
info: 'TopComb.EquivariantCells.cellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.cellEquiv

#check TopComb.EquivariantCells.isEmpty_cell
/--
info: 'TopComb.EquivariantCells.isEmpty_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.isEmpty_cell

#check TopComb.EquivariantCells.map_cellEquiv_symm
/--
info: 'TopComb.EquivariantCells.map_cellEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.map_cellEquiv_symm

#check TopComb.EquivariantCells.mem_openCellSet_iff
/--
info: 'TopComb.EquivariantCells.mem_openCellSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.mem_openCellSet_iff

#check TopComb.EquivariantCells.eq_of_cellMap_eq
/--
info: 'TopComb.EquivariantCells.eq_of_cellMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.eq_of_cellMap_eq

#check TopComb.EquivariantCells.openCell_eq
/--
info: 'TopComb.EquivariantCells.openCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.openCell_eq

#check TopComb.EquivariantCells.smul_openCellSet
/--
info: 'TopComb.EquivariantCells.smul_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.smul_openCellSet

#check TopComb.EquivariantCells.disjoint_openCellSet
/--
info: 'TopComb.EquivariantCells.disjoint_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.disjoint_openCellSet

#check TopComb.EquivariantCells.disjoint_range_incl_openCellSet
/--
info: 'TopComb.EquivariantCells.disjoint_range_incl_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.disjoint_range_incl_openCellSet

#check TopComb.EquivariantCells.exists_mem_openCellSet
/--
info: 'TopComb.EquivariantCells.exists_mem_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.exists_mem_openCellSet

#check TopComb.EquivariantCells.smul_eq_of_mem_openCellSet
/--
info: 'TopComb.EquivariantCells.smul_eq_of_mem_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.smul_eq_of_mem_openCellSet

#check TopComb.EquivariantCells.smul_eq_self_of_mem_openCellSet
/--
info: 'TopComb.EquivariantCells.smul_eq_self_of_mem_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.smul_eq_self_of_mem_openCellSet

#check TopComb.EquivariantCells.rangeCWComplex
/--
info: 'TopComb.EquivariantCells.rangeCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.rangeCWComplex

#check TopComb.EquivariantCells.rangeCellEquiv
/--
info: 'TopComb.EquivariantCells.rangeCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.rangeCellEquiv

#check TopComb.EquivariantCells.cellFrontier_inter_subset
/--
info: 'TopComb.EquivariantCells.cellFrontier_inter_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.cellFrontier_inter_subset

#check TopComb.EquivariantCells.cwComplex
/--
info: 'TopComb.EquivariantCells.cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.cwComplex

#check TopComb.EquivariantCells.cwComplexCellEquiv
/--
info: 'TopComb.EquivariantCells.cwComplexCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.cwComplexCellEquiv

#check TopComb.EquivariantCells.openCell_cwComplex_inl
/--
info: 'TopComb.EquivariantCells.openCell_cwComplex_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.openCell_cwComplex_inl

#check TopComb.EquivariantCells.openCell_cwComplex_inr
/--
info: 'TopComb.EquivariantCells.openCell_cwComplex_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.openCell_cwComplex_inr

#check TopComb.EquivariantCells.isEmpty_cell_cwComplex
/--
info: 'TopComb.EquivariantCells.isEmpty_cell_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.isEmpty_cell_cwComplex

#check TopComb.EquivariantCells.isCellularAction
/--
info: 'TopComb.EquivariantCells.isCellularAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCells.isCellularAction

#check TopComb.continuousConstSMul_punit
/--
info: 'TopComb.continuousConstSMul_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_punit

#check TopComb.constSMulMap
/--
info: 'TopComb.constSMulMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSMulMap

#check TopComb.constSMulMap_apply
/--
info: 'TopComb.constSMulMap_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSMulMap_apply

#check TopComb.wedgeCells
/--
info: 'TopComb.wedgeCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeCells

#check TopComb.WedgeSpace
/--
info: 'TopComb.WedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WedgeSpace

#check TopComb.wedgeBase
/--
info: 'TopComb.wedgeBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeBase

#check TopComb.wedgeBase_eq
/--
info: 'TopComb.wedgeBase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeBase_eq

#check TopComb.smul_wedgeBase
/--
info: 'TopComb.smul_wedgeBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_wedgeBase

#check TopComb.wedgeLoop
/--
info: 'TopComb.wedgeLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeLoop

#check TopComb.wedgeLoop_apply
/--
info: 'TopComb.wedgeLoop_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeLoop_apply

#check TopComb.constSMulMap_wedgeBase
/--
info: 'TopComb.constSMulMap_wedgeBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSMulMap_wedgeBase

#check TopComb.map_smul_wedgeLoop
/--
info: 'TopComb.map_smul_wedgeLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_smul_wedgeLoop

#check TopComb.subsingleton_homotopyGroup_wedgeSpace
/--
info: 'TopComb.subsingleton_homotopyGroup_wedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_wedgeSpace

#check TopComb.intHomology
/--
info: 'TopComb.intHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intHomology

#check TopComb.wedgeHomologyBasis
/--
info: 'TopComb.wedgeHomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeHomologyBasis

#check TopComb.wedgeHomologyBasis_apply
/--
info: 'TopComb.wedgeHomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeHomologyBasis_apply

#check TopComb.map_smul_wedgeHomologyBasis
/--
info: 'TopComb.map_smul_wedgeHomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_smul_wedgeHomologyBasis

#check TopComb.map_smul_wedgeHomologyBasis_repr_symm
/--
info: 'TopComb.map_smul_wedgeHomologyBasis_repr_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_smul_wedgeHomologyBasis_repr_symm

#check TopComb.isEmpty_cell_punit
/--
info: 'TopComb.isEmpty_cell_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cell_punit

#check TopComb.isCellularAction_punit
/--
info: 'TopComb.isCellularAction_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellularAction_punit

#check TopComb.isEmpty_cell_punit_of_le
/--
info: 'TopComb.isEmpty_cell_punit_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cell_punit_of_le

#check TopComb.wedgeCWComplex
/--
info: 'TopComb.wedgeCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeCWComplex

#check TopComb.isCellularAction_wedgeSpace
/--
info: 'TopComb.isCellularAction_wedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellularAction_wedgeSpace

#check TopComb.isEmpty_cell_wedgeSpace
/--
info: 'TopComb.isEmpty_cell_wedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cell_wedgeSpace

#check TopComb.isEmpty_cell_wedgeSpace_of_le
/--
info: 'TopComb.isEmpty_cell_wedgeSpace_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cell_wedgeSpace_of_le

#check TopComb.isZero_intHomology_wedgeSpace
/--
info: 'TopComb.isZero_intHomology_wedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intHomology_wedgeSpace

#check TopComb.cellMap_of_mem_boundary
/--
info: 'TopComb.cellMap_of_mem_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellMap_of_mem_boundary

#check TopComb.wedgeBase_notMem_openCellSet
/--
info: 'TopComb.wedgeBase_notMem_openCellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeBase_notMem_openCellSet

#check TopComb.wedgeSphere
/--
info: 'TopComb.wedgeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeSphere

#check TopComb.range_wedgeSphere
/--
info: 'TopComb.range_wedgeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_wedgeSphere

#check TopComb.injective_wedgeSphere
/--
info: 'TopComb.injective_wedgeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_wedgeSphere

#check TopComb.fixedPoints_wedgeSpace
/--
info: 'TopComb.fixedPoints_wedgeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_wedgeSpace

#check TopComb.exists_wedgeLoop_class
/--
info: 'TopComb.exists_wedgeLoop_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_wedgeLoop_class

#check TopComb.relationLoop
/--
info: 'TopComb.relationLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relationLoop

#check TopComb.hurewicz_relationLoop
/--
info: 'TopComb.hurewicz_relationLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hurewicz_relationLoop

#check TopComb.relationCells
/--
info: 'TopComb.relationCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relationCells

#check TopComb.RelationSpace
/--
info: 'TopComb.RelationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelationSpace

#check TopComb.relationCWComplex
/--
info: 'TopComb.relationCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relationCWComplex

#check TopComb.isCellularAction_relationSpace
/--
info: 'TopComb.isCellularAction_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellularAction_relationSpace

#check TopComb.isEmpty_cell_relationSpace
/--
info: 'TopComb.isEmpty_cell_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cell_relationSpace

#check TopComb.smul_ne_of_notMem_range_incl
/--
info: 'TopComb.smul_ne_of_notMem_range_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_ne_of_notMem_range_incl

#check TopComb.fixedPoints_relationSpace
/--
info: 'TopComb.fixedPoints_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_relationSpace

#check TopComb.stabilizer_relationSpace
/--
info: 'TopComb.stabilizer_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_relationSpace

#check TopComb.relationBase
/--
info: 'TopComb.relationBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relationBase

#check TopComb.subsingleton_homotopyGroup_relationSpace
/--
info: 'TopComb.subsingleton_homotopyGroup_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_relationSpace

#check TopComb.simplyConnectedSpace_relationSpace
/--
info: 'TopComb.simplyConnectedSpace_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_relationSpace

#check TopComb.isZero_intHomology_relationSpace
/--
info: 'TopComb.isZero_intHomology_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intHomology_relationSpace

#check TopComb.attachingClass
/--
info: 'TopComb.attachingClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.attachingClass

#check TopComb.exists_units_attachingClass
/--
info: 'TopComb.exists_units_attachingClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_units_attachingClass

#check TopComb.exists_relationHomologyEquiv
/--
info: 'TopComb.exists_relationHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relationHomologyEquiv

#check TopComb.isZero_intHomology_relationSpace_top
/--
info: 'TopComb.isZero_intHomology_relationSpace_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_intHomology_relationSpace_top

#check TopComb.sphereGenerator
/--
info: 'TopComb.sphereGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGenerator

#check TopComb.map_sphereGenerator
/--
info: 'TopComb.map_sphereGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_sphereGenerator

#check TopComb.exists_homotopyEquiv_relationSpace
/--
info: 'TopComb.exists_homotopyEquiv_relationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_relationSpace

#check TopComb.exists_gcwComplex_of_free_equiv
/--
info: 'TopComb.exists_gcwComplex_of_free_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gcwComplex_of_free_equiv

#check TopComb.exists_gcwComplex_fixedPoints_degree
/--
info: 'TopComb.exists_gcwComplex_fixedPoints_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gcwComplex_fixedPoints_degree
