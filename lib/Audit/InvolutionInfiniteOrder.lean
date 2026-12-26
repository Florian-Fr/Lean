module

import TopComb.InvolutionInfiniteOrder.FixedSets
import TopComb.InvolutionInfiniteOrder.PositiveEnds
import TopComb.InvolutionInfiniteOrder.DoubleLeibniz
import TopComb.InvolutionInfiniteOrder.TotalCochains
import TopComb.InvolutionInfiniteOrder.CechSingularProducts
import TopComb.InvolutionInfiniteOrder.CoefficientMaps
import TopComb.InvolutionInfiniteOrder.ConnectingMaps
import TopComb.InvolutionInfiniteOrder.EndForm
import TopComb.InvolutionInfiniteOrder.EndIndex
import TopComb.InvolutionInfiniteOrder.EuclideanInvolutions
import TopComb.InvolutionInfiniteOrder.FibreClasses
import TopComb.InvolutionInfiniteOrder.DoubledBundles
import TopComb.InvolutionInfiniteOrder.TubePieces
import TopComb.InvolutionInfiniteOrder.EndPieces
import TopComb.InvolutionInfiniteOrder.InfiniteOrder

/-! # Axiom audit of the library: involutions of infinite order

Prints the main statements of `TopComb.InvolutionInfiniteOrder` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionInfiniteOrder.lean`. -/

#check TopComb.InvolutionInfiniteOrder.apply_smul_eq_of_cone
/-- info: 'TopComb.InvolutionInfiniteOrder.apply_smul_eq_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.apply_smul_eq_of_cone

#check TopComb.InvolutionInfiniteOrder.subsingleton_homology_fixed
/-- info: 'TopComb.InvolutionInfiniteOrder.subsingleton_homology_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.subsingleton_homology_fixed

#check TopComb.InvolutionInfiniteOrder.finrank_fixedSpace_eq_of_end
/-- info: 'TopComb.InvolutionInfiniteOrder.finrank_fixedSpace_eq_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.finrank_fixedSpace_eq_of_end

#check TopComb.HomotopySphereInvolution.exists_end_of_addOrderOf_ne_zero
/-- info: 'TopComb.HomotopySphereInvolution.exists_end_of_addOrderOf_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_end_of_addOrderOf_ne_zero

#check TopComb.DoubleLeibniz.seqExt_seqSeg
/-- info: 'TopComb.DoubleLeibniz.seqExt_seqSeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.seqExt_seqSeg

#check TopComb.DoubleLeibniz.seqSeg_seqExt_seqSeg
/-- info: 'TopComb.DoubleLeibniz.seqSeg_seqExt_seqSeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.seqSeg_seqExt_seqSeg

#check TopComb.DoubleLeibniz.seqSeg_shift_seqExt_seqSeg
/-- info: 'TopComb.DoubleLeibniz.seqSeg_shift_seqExt_seqSeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.seqSeg_shift_seqExt_seqSeg

#check TopComb.DoubleLeibniz.mulRight_seqSeg
/-- info: 'TopComb.DoubleLeibniz.mulRight_seqSeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.mulRight_seqSeg

#check TopComb.DoubleLeibniz.mulLeft_seqSeg
/-- info: 'TopComb.DoubleLeibniz.mulLeft_seqSeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.mulLeft_seqSeg

#check TopComb.DoubleLeibniz.hcob_mulRight
/-- info: 'TopComb.DoubleLeibniz.hcob_mulRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.hcob_mulRight

#check TopComb.DoubleLeibniz.vcob_mulRight
/-- info: 'TopComb.DoubleLeibniz.vcob_mulRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.vcob_mulRight

#check TopComb.DoubleLeibniz.hcob_mulLeft
/-- info: 'TopComb.DoubleLeibniz.hcob_mulLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.hcob_mulLeft

#check TopComb.DoubleLeibniz.vcob_mulLeft
/-- info: 'TopComb.DoubleLeibniz.vcob_mulLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.vcob_mulLeft

#check TopComb.DoubleLeibniz.hcob_product
/-- info: 'TopComb.DoubleLeibniz.hcob_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.hcob_product

#check TopComb.DoubleLeibniz.vcob_product
/-- info: 'TopComb.DoubleLeibniz.vcob_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.vcob_product

#check TopComb.DoubleLeibniz.cob_mulRight_eq_zero
/-- info: 'TopComb.DoubleLeibniz.cob_mulRight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.cob_mulRight_eq_zero

#check TopComb.DoubleLeibniz.cob_mulLeft_eq_zero
/-- info: 'TopComb.DoubleLeibniz.cob_mulLeft_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.cob_mulLeft_eq_zero

#check TopComb.DoubleLeibniz.product_spec
/-- info: 'TopComb.DoubleLeibniz.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleLeibniz.product_spec

#check TopComb.Cech.mem_inf_iff
/-- info: 'TopComb.Cech.mem_inf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_inf_iff

#check TopComb.Cech.TotalCell.isSmall
/-- info: 'TopComb.Cech.TotalCell.isSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.isSmall

#check TopComb.Cech.IsSmall.exists_cell
/-- info: 'TopComb.Cech.IsSmall.exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSmall.exists_cell

#check TopComb.Cech.TotalCell.ext_pair
/-- info: 'TopComb.Cech.TotalCell.ext_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.ext_pair

#check TopComb.Cech.total_hom_ext
/-- info: 'TopComb.Cech.total_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.total_hom_ext

#check TopComb.Cech.TotalCell.pair_injective
/-- info: 'TopComb.Cech.TotalCell.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.pair_injective

#check TopComb.Cech.totalValues_cell
/-- info: 'TopComb.Cech.totalValues_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_cell

#check TopComb.Cech.cellValue_ofValues
/-- info: 'TopComb.Cech.cellValue_ofValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellValue_ofValues

#check TopComb.Cech.totalValues_ofValues
/-- info: 'TopComb.Cech.totalValues_ofValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_ofValues

#check TopComb.Cech.cechι_map_general
/-- info: 'TopComb.Cech.cechι_map_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_map_general

#check TopComb.Cech.TotalCell.simplex_erase
/-- info: 'TopComb.Cech.TotalCell.simplex_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.simplex_erase

#check TopComb.Cech.TotalCell.tuple_mem
/-- info: 'TopComb.Cech.TotalCell.tuple_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.tuple_mem

#check TopComb.Cech.TotalCell.tuple_erase
/-- info: 'TopComb.Cech.TotalCell.tuple_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TotalCell.tuple_erase

#check TopComb.Cech.hom_d_one
/-- info: 'TopComb.Cech.hom_d_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hom_d_one

#check TopComb.Cech.hom_d_two
/-- info: 'TopComb.Cech.hom_d_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hom_d_two

#check TopComb.Cech.totalValues_d
/-- info: 'TopComb.Cech.totalValues_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_d

#check TopComb.Cech.totalValues_familyAugmentation_zero
/-- info: 'TopComb.Cech.totalValues_familyAugmentation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_familyAugmentation_zero

#check TopComb.Cech.totalValues_familyAugmentation_succ
/-- info: 'TopComb.Cech.totalValues_familyAugmentation_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_familyAugmentation_succ

#check TopComb.Cech.ι_singularHom
/-- info: 'TopComb.Cech.ι_singularHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_singularHom

#check TopComb.Cech.totalValues_cechTotalAugmentation_zero
/-- info: 'TopComb.Cech.totalValues_cechTotalAugmentation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_cechTotalAugmentation_zero

#check TopComb.Cech.totalValues_cechTotalAugmentation_succ
/-- info: 'TopComb.Cech.totalValues_cechTotalAugmentation_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_cechTotalAugmentation_succ

#check TopComb.Cech.seqCob_eq_coboundary
/-- info: 'TopComb.Cech.seqCob_eq_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.seqCob_eq_coboundary

#check TopComb.Cech.valueCob_eq_tcob
/-- info: 'TopComb.Cech.valueCob_eq_tcob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.valueCob_eq_tcob

#check TopComb.Cech.seqSeg_comp_vertexSeq
/-- info: 'TopComb.Cech.seqSeg_comp_vertexSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.seqSeg_comp_vertexSeq

#check TopComb.Cech.IsSmall.face
/-- info: 'TopComb.Cech.IsSmall.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSmall.face

#check TopComb.Cech.Compares.congr
/-- info: 'TopComb.Cech.Compares.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Compares.congr

#check TopComb.Cech.Compares.tcob_eq
/-- info: 'TopComb.Cech.Compares.tcob_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Compares.tcob_eq

#check TopComb.Cech.onFaces_productFamily
/-- info: 'TopComb.Cech.onFaces_productFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onFaces_productFamily

#check TopComb.Cech.Compares.product
/-- info: 'TopComb.Cech.Compares.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Compares.product

#check TopComb.Cech.totalValues_sub
/-- info: 'TopComb.Cech.totalValues_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_sub

#check TopComb.Cech.totalValues_diff
/-- info: 'TopComb.Cech.totalValues_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalValues_diff

#check TopComb.Cech.exists_d_eq_iff
/-- info: 'TopComb.Cech.exists_d_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_d_eq_iff

#check TopComb.Cech.familyComparison_eq_iff
/-- info: 'TopComb.Cech.familyComparison_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison_eq_iff

#check TopComb.Cech.familyComparison_eq_iff'
/-- info: 'TopComb.Cech.familyComparison_eq_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison_eq_iff'

#check TopComb.Cech.IsSmall.image_mem
/-- info: 'TopComb.Cech.IsSmall.image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSmall.image_mem

#check TopComb.Cech.nerveFun_apply
/-- info: 'TopComb.Cech.nerveFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveFun_apply

#check TopComb.Cech.nerveFun_cup
/-- info: 'TopComb.Cech.nerveFun_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveFun_cup

#check TopComb.Cech.coboundary_nerveFun
/-- info: 'TopComb.Cech.coboundary_nerveFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coboundary_nerveFun

#check TopComb.Cech.familyComparison_cupHom
/-- info: 'TopComb.Cech.familyComparison_cupHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison_cupHom

#check TopComb.Cech.coveringLeg_cupHom
/-- info: 'TopComb.Cech.coveringLeg_cupHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringLeg_cupHom

#check TopComb.Cech.cechToSingular_cup
/-- info: 'TopComb.Cech.cechToSingular_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingular_cup

#check TopComb.NerveMaps.SRepresents.add
/-- info: 'TopComb.NerveMaps.SRepresents.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.add

#check TopComb.InvolutionInfiniteOrder.scochain_smul
/-- info: 'TopComb.InvolutionInfiniteOrder.scochain_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.scochain_smul

#check TopComb.NerveMaps.SRepresents.smul
/-- info: 'TopComb.NerveMaps.SRepresents.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.smul

#check TopComb.NerveMaps.SRepresents.unique
/-- info: 'TopComb.NerveMaps.SRepresents.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.unique

#check TopComb.InvolutionInfiniteOrder.scob_comp
/-- info: 'TopComb.InvolutionInfiniteOrder.scob_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.scob_comp

#check TopComb.InvolutionInfiniteOrder.scob_zero
/-- info: 'TopComb.InvolutionInfiniteOrder.scob_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.scob_zero

#check TopComb.NerveMaps.SRepresents.comp_zero
/-- info: 'TopComb.NerveMaps.SRepresents.comp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.comp_zero

#check TopComb.InvolutionInfiniteOrder.exists_comp
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_comp

#check TopComb.InvolutionInfiniteOrder.coeffMap_spec
/-- info: 'TopComb.InvolutionInfiniteOrder.coeffMap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.coeffMap_spec

#check TopComb.InvolutionInfiniteOrder.coeffMap_absPull
/-- info: 'TopComb.InvolutionInfiniteOrder.coeffMap_absPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.coeffMap_absPull

#check TopComb.InvolutionInfiniteOrder.coeffMap_coeffMap
/-- info: 'TopComb.InvolutionInfiniteOrder.coeffMap_coeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.coeffMap_coeffMap

#check TopComb.InvolutionInfiniteOrder.coeffMap_smul
/-- info: 'TopComb.InvolutionInfiniteOrder.coeffMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.coeffMap_smul

#check TopComb.InvolutionInfiniteOrder.coeffMap_cup
/-- info: 'TopComb.InvolutionInfiniteOrder.coeffMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.coeffMap_cup

#check TopComb.InvolutionInfiniteOrder.linearCombination_scob
/-- info: 'TopComb.InvolutionInfiniteOrder.linearCombination_scob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.linearCombination_scob

#check TopComb.InvolutionInfiniteOrder.exists_scob_eq
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_scob_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_scob_eq

#check TopComb.NerveMaps.SRepresents.eq_zero_iff_cycles
/-- info: 'TopComb.NerveMaps.SRepresents.eq_zero_iff_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.eq_zero_iff_cycles

#check TopComb.InvolutionInfiniteOrder.linearCombination_add_left
/-- info: 'TopComb.InvolutionInfiniteOrder.linearCombination_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.linearCombination_add_left

#check TopComb.InvolutionInfiniteOrder.linearCombination_smul_left
/-- info: 'TopComb.InvolutionInfiniteOrder.linearCombination_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.linearCombination_smul_left

#check TopComb.InvolutionInfiniteOrder.linearCombination_sum_left
/-- info: 'TopComb.InvolutionInfiniteOrder.linearCombination_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.linearCombination_sum_left

#check TopComb.InvolutionInfiniteOrder.linearCombination_comp_left
/-- info: 'TopComb.InvolutionInfiniteOrder.linearCombination_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.linearCombination_comp_left

#check TopComb.NerveMaps.SRepresents.value_eq
/-- info: 'TopComb.NerveMaps.SRepresents.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.value_eq

#check TopComb.InvolutionInfiniteOrder.cycleValue_apply
/-- info: 'TopComb.InvolutionInfiniteOrder.cycleValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.cycleValue_apply

#check TopComb.NerveMaps.SRepresents.sum
/-- info: 'TopComb.NerveMaps.SRepresents.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.sum

#check TopComb.InvolutionInfiniteOrder.surjective_of_separating
/-- info: 'TopComb.InvolutionInfiniteOrder.surjective_of_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.surjective_of_separating

#check TopComb.InvolutionInfiniteOrder.span_range_coeffMap
/-- info: 'TopComb.InvolutionInfiniteOrder.span_range_coeffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.span_range_coeffMap

#check TopComb.InvolutionInfiniteOrder.toSingular_pullClass
/-- info: 'TopComb.InvolutionInfiniteOrder.toSingular_pullClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.toSingular_pullClass

#check TopComb.InvolutionInfiniteOrder.compare_pullClass
/-- info: 'TopComb.InvolutionInfiniteOrder.compare_pullClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.compare_pullClass

#check TopComb.InvolutionInfiniteOrder.compare_smul
/-- info: 'TopComb.InvolutionInfiniteOrder.compare_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.compare_smul

#check TopComb.InvolutionInfiniteOrder.compare_cup
/-- info: 'TopComb.InvolutionInfiniteOrder.compare_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.compare_cup

#check TopComb.InvolutionInfiniteOrder.exists_retraction
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_retraction

#check TopComb.InvolutionInfiniteOrder.biprod_apply
/-- info: 'TopComb.InvolutionInfiniteOrder.biprod_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.biprod_apply

#check TopComb.InvolutionInfiniteOrder.openConnecting_eq_zero_iff
/-- info: 'TopComb.InvolutionInfiniteOrder.openConnecting_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.openConnecting_eq_zero_iff

#check TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_iff
/-- info: 'TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_iff

#check TopComb.InvolutionInfiniteOrder.openConnecting_restrict
/-- info: 'TopComb.InvolutionInfiniteOrder.openConnecting_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.openConnecting_restrict

#check TopComb.InvolutionInfiniteOrder.closedConnecting_restrict
/-- info: 'TopComb.InvolutionInfiniteOrder.closedConnecting_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.closedConnecting_restrict

#check TopComb.InvolutionInfiniteOrder.compare_fieldRestrict
/-- info: 'TopComb.InvolutionInfiniteOrder.compare_fieldRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.compare_fieldRestrict

#check TopComb.InvolutionInfiniteOrder.openConnecting_compare_eq_zero
/-- info: 'TopComb.InvolutionInfiniteOrder.openConnecting_compare_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.openConnecting_compare_eq_zero

#check TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_of_compare
/-- info: 'TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_of_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.closedConnecting_eq_zero_of_compare

#check TopComb.InvolutionInfiniteOrder.exists_openConnecting_compare
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_openConnecting_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_openConnecting_compare

#check TopComb.InvolutionInfiniteOrder.quadIndex_pos_of_nonneg
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_pos_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_pos_of_nonneg

#check TopComb.InvolutionInfiniteOrder.nonneg_of_span
/-- info: 'TopComb.InvolutionInfiniteOrder.nonneg_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.nonneg_of_span

#check TopComb.InvolutionInfiniteOrder.quadIndex_ne_zero_of_rational
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_ne_zero_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_ne_zero_of_rational

#check TopComb.InvolutionInfiniteOrder.endForm_apply
/-- info: 'TopComb.InvolutionInfiniteOrder.endForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.endForm_apply

#check TopComb.InvolutionInfiniteOrder.fieldRestrict_cup
/-- info: 'TopComb.InvolutionInfiniteOrder.fieldRestrict_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.fieldRestrict_cup

#check TopComb.InvolutionInfiniteOrder.restrict_restrict_left
/-- info: 'TopComb.InvolutionInfiniteOrder.restrict_restrict_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.restrict_restrict_left

#check TopComb.InvolutionInfiniteOrder.restrict_pullClass_right
/-- info: 'TopComb.InvolutionInfiniteOrder.restrict_pullClass_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.restrict_pullClass_right

#check TopComb.InvolutionInfiniteOrder.quadIndex_endForm_ne_zero_of_injective
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_endForm_ne_zero_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_endForm_ne_zero_of_injective

#check TopComb.InvolutionInfiniteOrder.exists_sublevel_push
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_sublevel_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_sublevel_push

#check TopComb.InvolutionInfiniteOrder.bijective_toSingular
/-- info: 'TopComb.InvolutionInfiniteOrder.bijective_toSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.bijective_toSingular

#check TopComb.InvolutionInfiniteOrder.finiteDimensional_sublevel
/-- info: 'TopComb.InvolutionInfiniteOrder.finiteDimensional_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.finiteDimensional_sublevel

#check TopComb.InvolutionInfiniteOrder.injective_of_equiv
/-- info: 'TopComb.InvolutionInfiniteOrder.injective_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.injective_of_equiv

#check TopComb.InvolutionInfiniteOrder.nonempty_top_equiv
/-- info: 'TopComb.InvolutionInfiniteOrder.nonempty_top_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.nonempty_top_equiv

#check TopComb.IsPositiveEnd.exists_quadIndex_ne_zero
/-- info: 'TopComb.IsPositiveEnd.exists_quadIndex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPositiveEnd.exists_quadIndex_ne_zero

#check TopComb.InvolutionInfiniteOrder.det_eq_one_of_involutive
/-- info: 'TopComb.InvolutionInfiniteOrder.det_eq_one_of_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.det_eq_one_of_involutive

#check TopComb.InvolutionInfiniteOrder.comap_involution_eq_self
/-- info: 'TopComb.InvolutionInfiniteOrder.comap_involution_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.comap_involution_eq_self

#check TopComb.InvolutionInfiniteOrder.endToSphere_comp_sphereToEnd
/-- info: 'TopComb.InvolutionInfiniteOrder.endToSphere_comp_sphereToEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.endToSphere_comp_sphereToEnd

#check TopComb.InvolutionInfiniteOrder.subsingleton_pairH_end
/-- info: 'TopComb.InvolutionInfiniteOrder.subsingleton_pairH_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.subsingleton_pairH_end

#check TopComb.InvolutionInfiniteOrder.exists_add_self_eq
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_add_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_add_self_eq

#check TopComb.InvolutionInfiniteOrder.index_ne_two_of_subsingleton_homology
/-- info: 'TopComb.InvolutionInfiniteOrder.index_ne_two_of_subsingleton_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.index_ne_two_of_subsingleton_homology

#check TopComb.InvolutionInfiniteOrder.pairPull_ne_zero_of_isThomClass
/-- info: 'TopComb.InvolutionInfiniteOrder.pairPull_ne_zero_of_isThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.pairPull_ne_zero_of_isThomClass

#check TopComb.InvolutionInfiniteOrder.mapsTo_frameMap
/-- info: 'TopComb.InvolutionInfiniteOrder.mapsTo_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.mapsTo_frameMap

#check TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero

#check TopComb.InvolutionInfiniteOrder.subsingleton_homology_one_fixed
/-- info: 'TopComb.InvolutionInfiniteOrder.subsingleton_homology_one_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.subsingleton_homology_one_fixed

#check TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero_fixed
/-- info: 'TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.exists_fibrewise_ne_zero_fixed

#check TopComb.relCup_eq_pairPull_unionCup
/-- info: 'TopComb.relCup_eq_pairPull_unionCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCup_eq_pairPull_unionCup

#check TopComb.dblProj_apply
/-- info: 'TopComb.dblProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dblProj_apply

#check TopComb.isIdempotentElem_dblProj
/-- info: 'TopComb.isIdempotentElem_dblProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIdempotentElem_dblProj

#check TopComb.norm_dblProj_le
/-- info: 'TopComb.norm_dblProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_dblProj_le

#check TopComb.finrank_range_dblProj
/-- info: 'TopComb.finrank_range_dblProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_range_dblProj

#check TopComb.dblFst_or_dblSnd
/-- info: 'TopComb.dblFst_or_dblSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dblFst_or_dblSnd

#check TopComb.isFibrewiseNonzero_dblClass
/-- info: 'TopComb.isFibrewiseNonzero_dblClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFibrewiseNonzero_dblClass

#check TopComb.mapsTo_bundleMap
/-- info: 'TopComb.mapsTo_bundleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_bundleMap

#check TopComb.isNonzeroOnFibres_bundlePull
/-- info: 'TopComb.isNonzeroOnFibres_bundlePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonzeroOnFibres_bundlePull

#check TopComb.mapsTo_tubeToTot
/-- info: 'TopComb.mapsTo_tubeToTot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_tubeToTot

#check TopComb.pairPull_dblClass
/-- info: 'TopComb.pairPull_dblClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPull_dblClass

#check TopComb.mem_tubeCompl_iff
/-- info: 'TopComb.mem_tubeCompl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_tubeCompl_iff

#check TopComb.pairPull_eq_cupPull_of_isGysin
/-- info: 'TopComb.pairPull_eq_cupPull_of_isGysin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPull_eq_cupPull_of_isGysin

#check TopComb.endFunctional_comap_of_eq
/-- info: 'TopComb.endFunctional_comap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.endFunctional_comap_of_eq

#check TopComb.exists_functional_tubeFunctional
/-- info: 'TopComb.exists_functional_tubeFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_functional_tubeFunctional

#check TopComb.cupIndex_tubeFunctional_eq_zero
/-- info: 'TopComb.cupIndex_tubeFunctional_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cupIndex_tubeFunctional_eq_zero

#check TopComb.finiteDimensional_absH_of_isTransverseZeroSet
/-- info: 'TopComb.finiteDimensional_absH_of_isTransverseZeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteDimensional_absH_of_isTransverseZeroSet

#check TopComb.contDiff_prodMap_self
/-- info: 'TopComb.contDiff_prodMap_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_prodMap_self

#check TopComb.normSqTotal_tubePoint
/-- info: 'TopComb.normSqTotal_tubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSqTotal_tubePoint

#check TopComb.isOpenEmbedding_tubePoint
/-- info: 'TopComb.isOpenEmbedding_tubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_tubePoint

#check TopComb.range_tubePoint
/-- info: 'TopComb.range_tubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_tubePoint

#check TopComb.fstSq_add_sndSq_tubePoint
/-- info: 'TopComb.fstSq_add_sndSq_tubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fstSq_add_sndSq_tubePoint

#check TopComb.isOpenEmbedding_tubeEmbedding
/-- info: 'TopComb.isOpenEmbedding_tubeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_tubeEmbedding

#check TopComb.range_tubeEmbedding
/-- info: 'TopComb.range_tubeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_tubeEmbedding

#check TopComb.tubeEmbedding_tubeSwap
/-- info: 'TopComb.tubeEmbedding_tubeSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeEmbedding_tubeSwap

#check TopComb.isLowerSet_preimage_low
/-- info: 'TopComb.isLowerSet_preimage_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLowerSet_preimage_low

#check TopComb.tubePoint_mem_ballBundle
/-- info: 'TopComb.tubePoint_mem_ballBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubePoint_mem_ballBundle

#check TopComb.inverse_tubeEmbedding
/-- info: 'TopComb.inverse_tubeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inverse_tubeEmbedding

#check TopComb.tubeEmbedding_zero
/-- info: 'TopComb.tubeEmbedding_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeEmbedding_zero

#check TopComb.range_tubeEmbedding_subset
/-- info: 'TopComb.range_tubeEmbedding_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_tubeEmbedding_subset

#check TopComb.isTransverseZeroSet_tube
/-- info: 'TopComb.isTransverseZeroSet_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransverseZeroSet_tube

#check TopComb.InvolutionInfiniteOrder.nonempty_chartedSpace_of_isOpenEmbedding
/-- info: 'TopComb.InvolutionInfiniteOrder.nonempty_chartedSpace_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.nonempty_chartedSpace_of_isOpenEmbedding

#check TopComb.InvolutionInfiniteOrder.quadIndex_eq_zero_of_subsingleton
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_eq_zero_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_eq_zero_of_subsingleton

#check TopComb.InvolutionInfiniteOrder.norm_endEmbedding
/-- info: 'TopComb.InvolutionInfiniteOrder.norm_endEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.norm_endEmbedding

#check TopComb.InvolutionInfiniteOrder.isOpenEmbedding_endEmbedding
/-- info: 'TopComb.InvolutionInfiniteOrder.isOpenEmbedding_endEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.isOpenEmbedding_endEmbedding

#check TopComb.InvolutionInfiniteOrder.endForm_eq_connectingForm
/-- info: 'TopComb.InvolutionInfiniteOrder.endForm_eq_connectingForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.endForm_eq_connectingForm

#check TopComb.InvolutionInfiniteOrder.isIdempotentElem_normalProj
/-- info: 'TopComb.InvolutionInfiniteOrder.isIdempotentElem_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.isIdempotentElem_normalProj

#check TopComb.InvolutionInfiniteOrder.finrank_range_normalProj
/-- info: 'TopComb.InvolutionInfiniteOrder.finrank_range_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.finrank_range_normalProj

#check TopComb.InvolutionInfiniteOrder.quadIndex_tube_eq_zero
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_tube_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_tube_eq_zero

#check TopComb.InvolutionInfiniteOrder.quadIndex_end_ne_zero
/-- info: 'TopComb.InvolutionInfiniteOrder.quadIndex_end_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.quadIndex_end_ne_zero

#check TopComb.InvolutionInfiniteOrder.not_isPositiveEnd
/-- info: 'TopComb.InvolutionInfiniteOrder.not_isPositiveEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionInfiniteOrder.not_isPositiveEnd

#check TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing_of_lt
/-- info: 'TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing_of_lt

#check TopComb.Brieskorn.addOrderOf_signsInvolution_of_ne
/-- info: 'TopComb.Brieskorn.addOrderOf_signsInvolution_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.addOrderOf_signsInvolution_of_ne
