module

import TopComb.SpectralSequence.CellLinks
import TopComb.SpectralSequence.Lattice
import TopComb.SpectralSequence.MoebiusPages
import TopComb.SpectralSequence.Pivot
import TopComb.SpectralSequence.PivotMoebius
import TopComb.SpectralSequence.PivotPoset
import TopComb.SpectralSequence.ReducedCells
import TopComb.SpectralSequence.Whitney

/-! Axiom audit of the pivot filtrations, the Whitney cohomology and the Betti numbers of lattices -/

#check TopComb.GluingData.LinkSimplex.span
/--
info: 'TopComb.GluingData.LinkSimplex.span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.span

#check TopComb.GluingData.LinkSimplex.spot
/--
info: 'TopComb.GluingData.LinkSimplex.spot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.spot

#check TopComb.GluingData.LinkSimplex.vertex_span_spot
/--
info: 'TopComb.GluingData.LinkSimplex.vertex_span_spot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.vertex_span_spot

#check TopComb.GluingData.LinkSimplex.ext_span
/--
info: 'TopComb.GluingData.LinkSimplex.ext_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.ext_span

#check TopComb.GluingData.LinkSimplex.exists_span_eq
/--
info: 'TopComb.GluingData.LinkSimplex.exists_span_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.exists_span_eq

#check TopComb.GluingData.LinkSimplex.complFace_pos_eq
/--
info: 'TopComb.GluingData.LinkSimplex.complFace_pos_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.complFace_pos_eq

#check TopComb.GluingData.LinkSimplex.rest_eq_face
/--
info: 'TopComb.GluingData.LinkSimplex.rest_eq_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.rest_eq_face

#check TopComb.GluingData.LinkSimplex.eq_succAboveOrderEmb
/--
info: 'TopComb.GluingData.LinkSimplex.eq_succAboveOrderEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.eq_succAboveOrderEmb

#check TopComb.GluingData.LinkSimplex.face_δ_eq
/--
info: 'TopComb.GluingData.LinkSimplex.face_δ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.face_δ_eq

#check TopComb.GluingData.LinkSimplex.face_span
/--
info: 'TopComb.GluingData.LinkSimplex.face_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.face_span

#check TopComb.GluingData.LinkSimplex.sign
/--
info: 'TopComb.GluingData.LinkSimplex.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.sign

#check TopComb.GluingData.LinkSimplex.sign_mul_sign
/--
info: 'TopComb.GluingData.LinkSimplex.sign_mul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.sign_mul_sign

#check TopComb.GluingData.LinkSimplex.neg_one_pow_mul_sign
/--
info: 'TopComb.GluingData.LinkSimplex.neg_one_pow_mul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.neg_one_pow_mul_sign

#check TopComb.gluingCellEquiv
/--
info: 'TopComb.gluingCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingCellEquiv

#check TopComb.gluingCellEquiv_apply
/--
info: 'TopComb.gluingCellEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingCellEquiv_apply

#check TopComb.gluingCellEquiv_symm_apply
/--
info: 'TopComb.gluingCellEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingCellEquiv_symm_apply

#check TopComb.gluingCell_ext
/--
info: 'TopComb.gluingCell_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingCell_ext

#check TopComb.gluing_d_apply
/--
info: 'TopComb.gluing_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluing_d_apply

#check TopComb.HasIsolatedComplement
/--
info: 'TopComb.HasIsolatedComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasIsolatedComplement

#check TopComb.VerticesOutside
/--
info: 'TopComb.VerticesOutside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VerticesOutside

#check TopComb.HasIsolatedComplement.eq_of_notMem
/--
info: 'TopComb.HasIsolatedComplement.eq_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasIsolatedComplement.eq_of_notMem

#check TopComb.vertex_mem_of_mem
/--
info: 'TopComb.vertex_mem_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertex_mem_of_mem

#check TopComb.HasIsolatedComplement.exists_vertex
/--
info: 'TopComb.HasIsolatedComplement.exists_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasIsolatedComplement.exists_vertex

#check TopComb.HasIsolatedComplement.face_mem
/--
info: 'TopComb.HasIsolatedComplement.face_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasIsolatedComplement.face_mem

#check TopComb.linkCochainMapF
/--
info: 'TopComb.linkCochainMapF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkCochainMapF

#check TopComb.linkCochainMapF_zero
/--
info: 'TopComb.linkCochainMapF_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkCochainMapF_zero

#check TopComb.linkCochainMapF_succ
/--
info: 'TopComb.linkCochainMapF_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkCochainMapF_succ

#check TopComb.linkCochainMap
/--
info: 'TopComb.linkCochainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkCochainMap

#check TopComb.linkCochainMap_f_apply
/--
info: 'TopComb.linkCochainMap_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkCochainMap_f_apply

#check TopComb.cellFunctionsEquiv_symm_coe
/--
info: 'TopComb.cellFunctionsEquiv_symm_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFunctionsEquiv_symm_coe

#check TopComb.bijective_linkCochainMap
/--
info: 'TopComb.bijective_linkCochainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_linkCochainMap

#check TopComb.relativeCohomologyLinkEquiv
/--
info: 'TopComb.relativeCohomologyLinkEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relativeCohomologyLinkEquiv

#check TopComb.GluingData.LinkSimplex.face_rest
/--
info: 'TopComb.GluingData.LinkSimplex.face_rest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.face_rest

#check TopComb.starPrimitive
/--
info: 'TopComb.starPrimitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starPrimitive

#check TopComb.starPrimitive_rest
/--
info: 'TopComb.starPrimitive_rest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starPrimitive_rest

#check TopComb.starPrimitive_eq_zero
/--
info: 'TopComb.starPrimitive_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starPrimitive_eq_zero

#check TopComb.cellCochains_d_starPrimitive
/--
info: 'TopComb.cellCochains_d_starPrimitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochains_d_starPrimitive

#check TopComb.subsingleton_augCellCohomology_of_isStarOf
/--
info: 'TopComb.subsingleton_augCellCohomology_of_isStarOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellCohomology_of_isStarOf

#check TopComb.deletionEquiv
/--
info: 'TopComb.deletionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletionEquiv

#check TopComb.intervalBetti
/--
info: 'TopComb.intervalBetti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalBetti

#check TopComb.intervalBetti_of_lt
/--
info: 'TopComb.intervalBetti_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalBetti_of_lt

#check TopComb.intervalBetti_of_isEmpty
/--
info: 'TopComb.intervalBetti_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalBetti_of_isEmpty

#check TopComb.finrank_homology_interval
/--
info: 'TopComb.finrank_homology_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_homology_interval

#check TopComb.notAbove
/--
info: 'TopComb.notAbove' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notAbove

#check TopComb.notAboveRank
/--
info: 'TopComb.notAboveRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notAboveRank

#check TopComb.strictMono_notAboveRank
/--
info: 'TopComb.strictMono_notAboveRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictMono_notAboveRank

#check TopComb.notAboveRank_pos
/--
info: 'TopComb.notAboveRank_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notAboveRank_pos

#check TopComb.latticePivot
/--
info: 'TopComb.latticePivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.latticePivot

#check TopComb.latticePivot_weight_le
/--
info: 'TopComb.latticePivot_weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.latticePivot_weight_le

#check TopComb.latticePage
/--
info: 'TopComb.latticePage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.latticePage

#check TopComb.finrank_latticeLink
/--
info: 'TopComb.finrank_latticeLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_latticeLink

#check TopComb.finite_augCellCohomology_join
/--
info: 'TopComb.finite_augCellCohomology_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_augCellCohomology_join

#check TopComb.finrank_latticePage_pos
/--
info: 'TopComb.finrank_latticePage_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_latticePage_pos

#check TopComb.finrank_latticePage_zero
/--
info: 'TopComb.finrank_latticePage_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_latticePage_zero

#check TopComb.latticePivot_filtration_eq_bot
/--
info: 'TopComb.latticePivot_filtration_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.latticePivot_filtration_eq_bot

#check TopComb.latticePivot_filtration_eq_top
/--
info: 'TopComb.latticePivot_filtration_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.latticePivot_filtration_eq_top

#check TopComb.diagonalRank_latticePage
/--
info: 'TopComb.diagonalRank_latticePage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalRank_latticePage

#check TopComb.finrank_cellCohomology_interval
/--
info: 'TopComb.finrank_cellCohomology_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cellCohomology_interval

#check TopComb.intervalBetti_le_sum
/--
info: 'TopComb.intervalBetti_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalBetti_le_sum

#check TopComb.sum_sub_le_intervalBetti_sub
/--
info: 'TopComb.sum_sub_le_intervalBetti_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_sub_le_intervalBetti_sub

#check TopComb.intervalBetti_eq_sum
/--
info: 'TopComb.intervalBetti_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalBetti_eq_sum

#check TopComb.trispEulerChar_nerve_eq_finsum
/--
info: 'TopComb.trispEulerChar_nerve_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trispEulerChar_nerve_eq_finsum

#check TopComb.moebius_eq_bigradedEulerChar_page
/--
info: 'TopComb.moebius_eq_bigradedEulerChar_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moebius_eq_bigradedEulerChar_page

#check TopComb.PivotFunction
/--
info: 'TopComb.PivotFunction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction

#check TopComb.PivotFunction.ofSubset
/--
info: 'TopComb.PivotFunction.ofSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.ofSubset

#check TopComb.PivotFunction.ofSubset_weight
/--
info: 'TopComb.PivotFunction.ofSubset_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.ofSubset_weight

#check TopComb.PivotFunction.ofSubset_weight_eq_zero_iff
/--
info: 'TopComb.PivotFunction.ofSubset_weight_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.ofSubset_weight_eq_zero_iff

#check TopComb.PivotFunction.support
/--
info: 'TopComb.PivotFunction.support' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.support

#check TopComb.PivotFunction.filtration
/--
info: 'TopComb.PivotFunction.filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.filtration

#check TopComb.PivotFunction.mem_filtration_iff
/--
info: 'TopComb.PivotFunction.mem_filtration_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.mem_filtration_iff

#check TopComb.PivotFunction.filtrationIso
/--
info: 'TopComb.PivotFunction.filtrationIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.filtrationIso

#check TopComb.PivotFunction.filtration_eq_bot
/--
info: 'TopComb.PivotFunction.filtration_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.filtration_eq_bot

#check TopComb.PivotFunction.filtration_eq_top
/--
info: 'TopComb.PivotFunction.filtration_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.filtration_eq_top

#check TopComb.PivotFunction.existsUnique_pivot
/--
info: 'TopComb.PivotFunction.existsUnique_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.existsUnique_pivot

#check TopComb.PivotFunction.Stage
/--
info: 'TopComb.PivotFunction.Stage' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.Stage

#check TopComb.PivotFunction.apex
/--
info: 'TopComb.PivotFunction.apex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.apex

#check TopComb.PivotFunction.val_vertex_obj
/--
info: 'TopComb.PivotFunction.val_vertex_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.val_vertex_obj

#check TopComb.PivotFunction.mem_stage_iff
/--
info: 'TopComb.PivotFunction.mem_stage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.mem_stage_iff

#check TopComb.PivotFunction.vertexObj
/--
info: 'TopComb.PivotFunction.vertexObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.vertexObj

#check TopComb.PivotFunction.vertexObj_vertex
/--
info: 'TopComb.PivotFunction.vertexObj_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.vertexObj_vertex

#check TopComb.PivotFunction.vertexObj_injective
/--
info: 'TopComb.PivotFunction.vertexObj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.vertexObj_injective

#check TopComb.PivotFunction.weight_vertexObj_le
/--
info: 'TopComb.PivotFunction.weight_vertexObj_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.weight_vertexObj_le

#check TopComb.PivotFunction.vertex_notMem_iff
/--
info: 'TopComb.PivotFunction.vertex_notMem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.vertex_notMem_iff

#check TopComb.PivotFunction.hasIsolatedComplement
/--
info: 'TopComb.PivotFunction.hasIsolatedComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.hasIsolatedComplement

#check TopComb.PivotFunction.verticesOutsideEquiv
/--
info: 'TopComb.PivotFunction.verticesOutsideEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.verticesOutsideEquiv

#check TopComb.PivotFunction.stageHom
/--
info: 'TopComb.PivotFunction.stageHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.stageHom

#check TopComb.PivotFunction.val_stageHom
/--
info: 'TopComb.PivotFunction.val_stageHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.val_stageHom

#check TopComb.PivotFunction.apexVertex
/--
info: 'TopComb.PivotFunction.apexVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.apexVertex

#check TopComb.PivotFunction.vertexObj_apexVertex
/--
info: 'TopComb.PivotFunction.vertexObj_apexVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.vertexObj_apexVertex

#check TopComb.PivotFunction.existsUnique_stageHom
/--
info: 'TopComb.PivotFunction.existsUnique_stageHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.existsUnique_stageHom

#check TopComb.PivotFunction.linkStageIso
/--
info: 'TopComb.PivotFunction.linkStageIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.linkStageIso

#check TopComb.PivotFunction.linkApexIso
/--
info: 'TopComb.PivotFunction.linkApexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.linkApexIso

#check TopComb.PivotFunction.reducedCohomologyLinkEquiv
/--
info: 'TopComb.PivotFunction.reducedCohomologyLinkEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.reducedCohomologyLinkEquiv

#check TopComb.PivotFunction.pageOneLinkEquiv
/--
info: 'TopComb.PivotFunction.pageOneLinkEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.pageOneLinkEquiv

#check TopComb.subsingleton_cellPage_of_neg
/--
info: 'TopComb.subsingleton_cellPage_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cellPage_of_neg

#check TopComb.PivotFunction.pageOneEquiv
/--
info: 'TopComb.PivotFunction.pageOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.pageOneEquiv

#check TopComb.PivotFunction.filtrationZeroIso
/--
info: 'TopComb.PivotFunction.filtrationZeroIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.filtrationZeroIso

#check TopComb.PivotFunction.pageOneZeroEquiv
/--
info: 'TopComb.PivotFunction.pageOneZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.pageOneZeroEquiv

#check TopComb.AcyclicCat.homInduction
/--
info: 'TopComb.AcyclicCat.homInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.homInduction

#check TopComb.AcyclicCat.numArrows_eq_zero
/--
info: 'TopComb.AcyclicCat.numArrows_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.numArrows_eq_zero

#check TopComb.AcyclicCat.altChainSum_congr
/--
info: 'TopComb.AcyclicCat.altChainSum_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.altChainSum_congr

#check TopComb.AcyclicCat.altChainSum_ite_of_not
/--
info: 'TopComb.AcyclicCat.altChainSum_ite_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.altChainSum_ite_of_not

#check TopComb.AcyclicCat.altChainSum_eq_zero
/--
info: 'TopComb.AcyclicCat.altChainSum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.altChainSum_eq_zero

#check TopComb.AcyclicCat.finite_fullSubcategory
/--
info: 'TopComb.AcyclicCat.finite_fullSubcategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.finite_fullSubcategory

#check TopComb.AcyclicCat.finite_fullSubcategory_hom
/--
info: 'TopComb.AcyclicCat.finite_fullSubcategory_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.finite_fullSubcategory_hom

#check TopComb.AcyclicCat.altChainSum_fullSubcategory
/--
info: 'TopComb.AcyclicCat.altChainSum_fullSubcategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.altChainSum_fullSubcategory

#check TopComb.AcyclicCat.moebius_eq_altChainSum
/--
info: 'TopComb.AcyclicCat.moebius_eq_altChainSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_altChainSum

#check TopComb.PivotFunction.altChainSum_weight_le
/--
info: 'TopComb.PivotFunction.altChainSum_weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.altChainSum_weight_le

#check TopComb.PivotFunction.altChainSum_eq_add_sum
/--
info: 'TopComb.PivotFunction.altChainSum_eq_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.altChainSum_eq_add_sum

#check TopComb.PivotFunction.moebius_eq_add_sum
/--
info: 'TopComb.PivotFunction.moebius_eq_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PivotFunction.moebius_eq_add_sum

#check TopComb.full_starFunctor
/--
info: 'TopComb.full_starFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.full_starFunctor

#check TopComb.starEquivOfComparable
/--
info: 'TopComb.starEquivOfComparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starEquivOfComparable

#check TopComb.subsingleton_augCellCohomology_of_comparable
/--
info: 'TopComb.subsingleton_augCellCohomology_of_comparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellCohomology_of_comparable

#check TopComb.joinNerveEmptyIso
/--
info: 'TopComb.joinNerveEmptyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinNerveEmptyIso

#check TopComb.subsingleton_augCellCohomology_join
/--
info: 'TopComb.subsingleton_augCellCohomology_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellCohomology_join

#check TopComb.posetPivot
/--
info: 'TopComb.posetPivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetPivot

#check TopComb.posetPivot_weight
/--
info: 'TopComb.posetPivot_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetPivot_weight

#check TopComb.posetPivot_weight_of_notMem
/--
info: 'TopComb.posetPivot_weight_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetPivot_weight_of_notMem

#check TopComb.posetPivot_support
/--
info: 'TopComb.posetPivot_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetPivot_support

#check TopComb.belowApexEquiv
/--
info: 'TopComb.belowApexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.belowApexEquiv

#check TopComb.aboveApexEquiv
/--
info: 'TopComb.aboveApexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aboveApexEquiv

#check TopComb.posetLinkIso
/--
info: 'TopComb.posetLinkIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetLinkIso

#check TopComb.weightEquiv
/--
info: 'TopComb.weightEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightEquiv

#check TopComb.posetPageOneEquiv
/--
info: 'TopComb.posetPageOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetPageOneEquiv

#check TopComb.kerHomologyClass_eq_zero_iff
/--
info: 'TopComb.kerHomologyClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kerHomologyClass_eq_zero_iff

#check TopComb.subsingleton_homology_of_exact
/--
info: 'TopComb.subsingleton_homology_of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homology_of_exact

#check TopComb.bijective_pi_homologyMap
/--
info: 'TopComb.bijective_pi_homologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pi_homologyMap

#check TopComb.homologyPiEquiv
/--
info: 'TopComb.homologyPiEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyPiEquiv

#check TopComb.cellAugmentation
/--
info: 'TopComb.cellAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellAugmentation

#check TopComb.cellAugmentation_apply
/--
info: 'TopComb.cellAugmentation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellAugmentation_apply

#check TopComb.cellAugmentation_comp_d
/--
info: 'TopComb.cellAugmentation_comp_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellAugmentation_comp_d

#check TopComb.augCellCochains
/--
info: 'TopComb.augCellCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCochains

#check TopComb.augCellCohomology
/--
info: 'TopComb.augCellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomology

#check TopComb.augCellCohomologyNatEquiv
/--
info: 'TopComb.augCellCohomologyNatEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomologyNatEquiv

#check TopComb.augCellCohomologyCongr
/--
info: 'TopComb.augCellCohomologyCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomologyCongr

#check TopComb.subsingleton_augCellCohomology_of_lt
/--
info: 'TopComb.subsingleton_augCellCohomology_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellCohomology_of_lt

#check TopComb.augHomologySuccEquiv
/--
info: 'TopComb.augHomologySuccEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augHomologySuccEquiv

#check TopComb.augCellCohomologyEquivOfPos
/--
info: 'TopComb.augCellCohomologyEquivOfPos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomologyEquivOfPos

#check TopComb.augCellCochainsMapF
/--
info: 'TopComb.augCellCochainsMapF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCochainsMapF

#check TopComb.augCellCochainsMap
/--
info: 'TopComb.augCellCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCochainsMap

#check TopComb.augCellCochainsIso
/--
info: 'TopComb.augCellCochainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCochainsIso

#check TopComb.cellCochainsIsoOfIso
/--
info: 'TopComb.cellCochainsIsoOfIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsIsoOfIso

#check TopComb.augCellCohomologyEquivOfIso
/--
info: 'TopComb.augCellCohomologyEquivOfIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomologyEquivOfIso

#check TopComb.isEmpty_simplices_of_isEmpty
/--
info: 'TopComb.isEmpty_simplices_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_simplices_of_isEmpty

#check TopComb.augCellCohomologyNegOneEquiv
/--
info: 'TopComb.augCellCohomologyNegOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augCellCohomologyNegOneEquiv

#check TopComb.subsingleton_augCellCohomology_of_isEmpty
/--
info: 'TopComb.subsingleton_augCellCohomology_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellCohomology_of_isEmpty

#check TopComb.finite_augCellCohomology
/--
info: 'TopComb.finite_augCellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_augCellCohomology

#check TopComb.finrank_cellCohomology_eq
/--
info: 'TopComb.finrank_cellCohomology_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cellCohomology_eq

#check TopComb.subsingleton_cellPage_of_le
/--
info: 'TopComb.subsingleton_cellPage_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cellPage_of_le

#check TopComb.wholePivot
/--
info: 'TopComb.wholePivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wholePivot

#check TopComb.wholePivot_weight
/--
info: 'TopComb.wholePivot_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wholePivot_weight

#check TopComb.subsingleton_wholePage
/--
info: 'TopComb.subsingleton_wholePage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_wholePage

#check TopComb.wholePageOneEquiv
/--
info: 'TopComb.wholePageOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wholePageOneEquiv

#check TopComb.WhitneyCohomology
/--
info: 'TopComb.WhitneyCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhitneyCohomology

#check TopComb.whitneyEquiv
/--
info: 'TopComb.whitneyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.whitneyEquiv
