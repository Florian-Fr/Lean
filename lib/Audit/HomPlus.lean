module

import TopComb.HomPlus.Cochains
import TopComb.HomPlus.Cohomology
import TopComb.HomPlus.Defs
import TopComb.HomPlus.EulerChar
import TopComb.HomPlus.Filtration
import TopComb.HomPlus.FirstDifferential
import TopComb.HomPlus.HomSpectralSequence
import TopComb.HomPlus.Independence
import TopComb.HomPlus.Orientation
import TopComb.HomPlus.PairSequence
import TopComb.SpectralSequence.NatClasses

/-!
# Axiom audit for the complexes `Hom₊(T, G)`

`HomPlus/Defs.lean`, `HomPlus/Independence.lean`: the complexes and their description as links and
as independence complexes. `HomPlus/Cochains.lean`, `HomPlus/Cohomology.lean`,
`HomPlus/Orientation.lean`: cochains, and the comparison with the cochains of `Hom(T, G)`.
`HomPlus/Filtration.lean`, `HomPlus/FirstDifferential.lean`, `HomPlus/HomSpectralSequence.lean`: the
filtration by the support and its spectral sequence. `HomPlus/EulerChar.lean`: Euler
characteristics. `HomPlus/PairSequence.lean`: the long exact sequence for the cells without full
support. `SpectralSequence/NatClasses.lean`: representatives of the elements of the pages.
-/


#check TopComb.JoinComplex.Cell
/--
info: 'TopComb.JoinComplex.Cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cell

#check TopComb.JoinComplex.size_pos_of_cell
/--
info: 'TopComb.JoinComplex.size_pos_of_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_pos_of_cell

#check TopComb.JoinComplex.eraseAt
/--
info: 'TopComb.JoinComplex.eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt

#check TopComb.JoinComplex.eraseAt_self
/--
info: 'TopComb.JoinComplex.eraseAt_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt_self

#check TopComb.JoinComplex.eraseAt_of_ne
/--
info: 'TopComb.JoinComplex.eraseAt_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt_of_ne

#check TopComb.JoinComplex.eraseAt_le
/--
info: 'TopComb.JoinComplex.eraseAt_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt_le

#check TopComb.JoinComplex.size_eraseAt
/--
info: 'TopComb.JoinComplex.size_eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_eraseAt

#check TopComb.JoinComplex.joinExponent
/--
info: 'TopComb.JoinComplex.joinExponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinExponent

#check TopComb.JoinComplex.joinSign
/--
info: 'TopComb.JoinComplex.joinSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinSign

#check TopComb.JoinComplex.valueAt
/--
info: 'TopComb.JoinComplex.valueAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt

#check TopComb.JoinComplex.valueAt_of_mem
/--
info: 'TopComb.JoinComplex.valueAt_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_of_mem

#check TopComb.JoinComplex.valueAt_of_not
/--
info: 'TopComb.JoinComplex.valueAt_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_of_not

#check TopComb.JoinComplex.valueAt_coe
/--
info: 'TopComb.JoinComplex.valueAt_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_coe

#check TopComb.JoinComplex.valueAt_add
/--
info: 'TopComb.JoinComplex.valueAt_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_add

#check TopComb.JoinComplex.valueAt_smul
/--
info: 'TopComb.JoinComplex.valueAt_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_smul

#check TopComb.JoinComplex.coboundary
/--
info: 'TopComb.JoinComplex.coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary

#check TopComb.JoinComplex.coboundary_apply
/--
info: 'TopComb.JoinComplex.coboundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_apply

#check TopComb.JoinComplex.lexGraph
/--
info: 'TopComb.JoinComplex.lexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexGraph

#check TopComb.JoinComplex.mem_lexGraph
/--
info: 'TopComb.JoinComplex.mem_lexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_lexGraph

#check TopComb.JoinComplex.card_lexGraph
/--
info: 'TopComb.JoinComplex.card_lexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_lexGraph

#check TopComb.JoinComplex.lexGraph_injective
/--
info: 'TopComb.JoinComplex.lexGraph_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexGraph_injective

#check TopComb.JoinComplex.lexGraph_eraseAt
/--
info: 'TopComb.JoinComplex.lexGraph_eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexGraph_eraseAt

#check TopComb.JoinComplex.joinExponent_eq
/--
info: 'TopComb.JoinComplex.joinExponent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinExponent_eq

#check TopComb.JoinComplex.lexCells
/--
info: 'TopComb.JoinComplex.lexCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexCells

#check TopComb.JoinComplex.mem_lexCells
/--
info: 'TopComb.JoinComplex.mem_lexCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_lexCells

#check TopComb.JoinComplex.lexCell
/--
info: 'TopComb.JoinComplex.lexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexCell

#check TopComb.JoinComplex.lexCell_mem
/--
info: 'TopComb.JoinComplex.lexCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexCell_mem

#check TopComb.JoinComplex.dim_lexCell
/--
info: 'TopComb.JoinComplex.dim_lexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.dim_lexCell

#check TopComb.JoinComplex.lexCellEquiv
/--
info: 'TopComb.JoinComplex.lexCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexCellEquiv

#check TopComb.JoinComplex.lexCellEquiv_apply
/--
info: 'TopComb.JoinComplex.lexCellEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lexCellEquiv_apply

#check TopComb.JoinComplex.cellCoboundary_lexCellEquiv
/--
info: 'TopComb.JoinComplex.cellCoboundary_lexCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCoboundary_lexCellEquiv

#check TopComb.JoinComplex.coboundary_eq
/--
info: 'TopComb.JoinComplex.coboundary_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_eq

#check TopComb.JoinComplex.coboundary_comp_symm
/--
info: 'TopComb.JoinComplex.coboundary_comp_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_comp_symm

#check TopComb.JoinComplex.coboundary_coboundary
/--
info: 'TopComb.JoinComplex.coboundary_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_coboundary

#check TopComb.JoinComplex.cochainComplex
/--
info: 'TopComb.JoinComplex.cochainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainComplex

#check TopComb.JoinComplex.cochainComplex_X
/--
info: 'TopComb.JoinComplex.cochainComplex_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainComplex_X

#check TopComb.JoinComplex.cochainComplex_d
/--
info: 'TopComb.JoinComplex.cochainComplex_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainComplex_d

#check TopComb.JoinComplex.cochainComplex_d_apply
/--
info: 'TopComb.JoinComplex.cochainComplex_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainComplex_d_apply

#check TopComb.JoinComplex.cochainIso
/--
info: 'TopComb.JoinComplex.cochainIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainIso

#check TopComb.JoinComplex.cochainIso_hom_f_apply
/--
info: 'TopComb.JoinComplex.cochainIso_hom_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainIso_hom_f_apply

#check TopComb.JoinComplex.valueAt_restrict
/--
info: 'TopComb.JoinComplex.valueAt_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_restrict

#check TopComb.JoinComplex.restrictMap
/--
info: 'TopComb.JoinComplex.restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.restrictMap

#check TopComb.JoinComplex.restrictMap_f_apply
/--
info: 'TopComb.JoinComplex.restrictMap_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.restrictMap_f_apply

#check TopComb.JoinComplex.relCochains
/--
info: 'TopComb.JoinComplex.relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relCochains

#check TopComb.JoinComplex.mem_relCochains
/--
info: 'TopComb.JoinComplex.mem_relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_relCochains

#check TopComb.JoinComplex.valueAt_of_mem_relCochains
/--
info: 'TopComb.JoinComplex.valueAt_of_mem_relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_of_mem_relCochains

#check TopComb.JoinComplex.relCochains_anti
/--
info: 'TopComb.JoinComplex.relCochains_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relCochains_anti

#check TopComb.JoinComplex.coboundary_mem_relCochains
/--
info: 'TopComb.JoinComplex.coboundary_mem_relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_mem_relCochains

#check TopComb.JoinComplex.d_mem_relCochains
/--
info: 'TopComb.JoinComplex.d_mem_relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_mem_relCochains

#check TopComb.JoinComplex.relCochainComplex
/--
info: 'TopComb.JoinComplex.relCochainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relCochainComplex

#check TopComb.JoinComplex.relCochainComplex_d_apply
/--
info: 'TopComb.JoinComplex.relCochainComplex_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relCochainComplex_d_apply

#check TopComb.JoinComplex.relInclusion
/--
info: 'TopComb.JoinComplex.relInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relInclusion

#check TopComb.JoinComplex.relInclusion_f_apply
/--
info: 'TopComb.JoinComplex.relInclusion_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relInclusion_f_apply

#check TopComb.JoinComplex.relShortComplex
/--
info: 'TopComb.JoinComplex.relShortComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.relShortComplex

#check TopComb.JoinComplex.shortExact_rel
/--
info: 'TopComb.JoinComplex.shortExact_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.shortExact_rel

#check TopComb.JoinComplex.sum_eq_one_of_realization
/--
info: 'TopComb.JoinComplex.sum_eq_one_of_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_eq_one_of_realization

#check TopComb.JoinComplex.nonneg_of_realization
/--
info: 'TopComb.JoinComplex.nonneg_of_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonneg_of_realization

#check TopComb.JoinComplex.realizationToPointSet
/--
info: 'TopComb.JoinComplex.realizationToPointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.realizationToPointSet

#check TopComb.JoinComplex.continuous_realizationToPointSet
/--
info: 'TopComb.JoinComplex.continuous_realizationToPointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.continuous_realizationToPointSet

#check TopComb.JoinComplex.bijective_realizationToPointSet
/--
info: 'TopComb.JoinComplex.bijective_realizationToPointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.bijective_realizationToPointSet

#check TopComb.JoinComplex.realizationHomeomorph
/--
info: 'TopComb.JoinComplex.realizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.realizationHomeomorph

#check TopComb.JoinComplex.realizationCohomologyIso
/--
info: 'TopComb.JoinComplex.realizationCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.realizationCohomologyIso

#check TopComb.homPlusCohomologyIso
/--
info: 'TopComb.homPlusCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusCohomologyIso

#check TopComb.JoinComplex
/--
info: 'TopComb.JoinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex

#check TopComb.JoinComplex.size
/--
info: 'TopComb.JoinComplex.size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size

#check TopComb.JoinComplex.supp
/--
info: 'TopComb.JoinComplex.supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp

#check TopComb.JoinComplex.mem_supp
/--
info: 'TopComb.JoinComplex.mem_supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_supp

#check TopComb.JoinComplex.supp_mono
/--
info: 'TopComb.JoinComplex.supp_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_mono

#check TopComb.JoinComplex.supp_eq_univ_iff
/--
info: 'TopComb.JoinComplex.supp_eq_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_eq_univ_iff

#check TopComb.JoinComplex.size_eq_sum_supp
/--
info: 'TopComb.JoinComplex.size_eq_sum_supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_eq_sum_supp

#check TopComb.JoinComplex.card_supp_le_size
/--
info: 'TopComb.JoinComplex.card_supp_le_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_supp_le_size

#check TopComb.JoinComplex.size_eq_zero_iff
/--
info: 'TopComb.JoinComplex.size_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_eq_zero_iff

#check TopComb.JoinComplex.size_pos_iff
/--
info: 'TopComb.JoinComplex.size_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_pos_iff

#check TopComb.JoinComplex.supp_eq_empty_iff
/--
info: 'TopComb.JoinComplex.supp_eq_empty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_eq_empty_iff

#check TopComb.JoinComplex.size_mono
/--
info: 'TopComb.JoinComplex.size_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_mono

#check TopComb.JoinComplex.fibres
/--
info: 'TopComb.JoinComplex.fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fibres

#check TopComb.JoinComplex.mem_fibres
/--
info: 'TopComb.JoinComplex.mem_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_fibres

#check TopComb.JoinComplex.fibres_mono
/--
info: 'TopComb.JoinComplex.fibres_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fibres_mono

#check TopComb.JoinComplex.graph
/--
info: 'TopComb.JoinComplex.graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.graph

#check TopComb.JoinComplex.mem_graph
/--
info: 'TopComb.JoinComplex.mem_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_graph

#check TopComb.JoinComplex.card_graph
/--
info: 'TopComb.JoinComplex.card_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_graph

#check TopComb.JoinComplex.fibres_graph
/--
info: 'TopComb.JoinComplex.fibres_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fibres_graph

#check TopComb.JoinComplex.graph_fibres
/--
info: 'TopComb.JoinComplex.graph_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.graph_fibres

#check TopComb.JoinComplex.fibresEquiv
/--
info: 'TopComb.JoinComplex.fibresEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fibresEquiv

#check TopComb.JoinComplex.size_fibres
/--
info: 'TopComb.JoinComplex.size_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_fibres

#check TopComb.JoinComplex.mem_supp_fibres
/--
info: 'TopComb.JoinComplex.mem_supp_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_supp_fibres

#check TopComb.JoinComplex.supp_fibres
/--
info: 'TopComb.JoinComplex.supp_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_fibres

#check TopComb.JoinComplex.toSimplicial
/--
info: 'TopComb.JoinComplex.toSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.toSimplicial

#check TopComb.JoinComplex.mem_toSimplicial
/--
info: 'TopComb.JoinComplex.mem_toSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_toSimplicial

#check TopComb.JoinComplex.graph_mem_toSimplicial
/--
info: 'TopComb.JoinComplex.graph_mem_toSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.graph_mem_toSimplicial

#check TopComb.JoinComplex.toSimplicial_top
/--
info: 'TopComb.JoinComplex.toSimplicial_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.toSimplicial_top

#check TopComb.JoinComplex.toSimplicial_mono
/--
info: 'TopComb.JoinComplex.toSimplicial_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.toSimplicial_mono

#check TopComb.JoinComplex.faceIso
/--
info: 'TopComb.JoinComplex.faceIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.faceIso

#check TopComb.homPlusCells
/--
info: 'TopComb.homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusCells

#check TopComb.mem_homPlusCells
/--
info: 'TopComb.mem_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homPlusCells

#check TopComb.coe_mem_homPlusCells
/--
info: 'TopComb.coe_mem_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mem_homPlusCells

#check TopComb.empty_mem_homPlusCells
/--
info: 'TopComb.empty_mem_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.empty_mem_homPlusCells

#check TopComb.homPlus
/--
info: 'TopComb.homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus

#check TopComb.mem_homPlus_iff_fibres
/--
info: 'TopComb.mem_homPlus_iff_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homPlus_iff_fibres

#check TopComb.mem_homPlus
/--
info: 'TopComb.mem_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homPlus

#check TopComb.singleton_mem_homPlus
/--
info: 'TopComb.singleton_mem_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_homPlus

#check TopComb.homPlus_mono
/--
info: 'TopComb.homPlus_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_mono

#check TopComb.homPlus_of_forall
/--
info: 'TopComb.homPlus_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_of_forall

#check TopComb.homPlusComplex
/--
info: 'TopComb.homPlusComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusComplex

#check TopComb.homPlusMap
/--
info: 'TopComb.homPlusMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusMap

#check TopComb.homPlusMap_apply
/--
info: 'TopComb.homPlusMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusMap_apply

#check TopComb.homPlusComap
/--
info: 'TopComb.homPlusComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusComap

#check TopComb.homPlusComapCells
/--
info: 'TopComb.homPlusComapCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusComapCells

#check TopComb.homPlusComapCells_apply
/--
info: 'TopComb.homPlusComapCells_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusComapCells_apply

#check TopComb.size_homPlusComapCells_pos
/--
info: 'TopComb.size_homPlusComapCells_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.size_homPlusComapCells_pos

#check TopComb.suppMap
/--
info: 'TopComb.suppMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suppMap

#check TopComb.image_suppMap
/--
info: 'TopComb.image_suppMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_suppMap

#check TopComb.homPlus_loopRel
/--
info: 'TopComb.homPlus_loopRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_loopRel

#check TopComb.suppMap_eq_homPlusMap
/--
info: 'TopComb.suppMap_eq_homPlusMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suppMap_eq_homPlusMap

#check TopComb.coneRel
/--
info: 'TopComb.coneRel' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRel

#check TopComb.coneRel_some_some
/--
info: 'TopComb.coneRel_some_some' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRel_some_some

#check TopComb.coneRel_none_left
/--
info: 'TopComb.coneRel_none_left' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRel_none_left

#check TopComb.coneRel_none_right
/--
info: 'TopComb.coneRel_none_right' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRel_none_right

#check TopComb.LoopGraph.cone
/--
info: 'TopComb.LoopGraph.cone' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.cone

#check TopComb.coneRelEmbedding
/--
info: 'TopComb.coneRelEmbedding' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRelEmbedding

#check TopComb.ProductComplex.vertexJoin
/--
info: 'TopComb.ProductComplex.vertexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.vertexJoin

#check TopComb.ProductComplex.mem_vertexJoin
/--
info: 'TopComb.ProductComplex.mem_vertexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mem_vertexJoin

#check TopComb.ProductComplex.link
/--
info: 'TopComb.ProductComplex.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.link

#check TopComb.ProductComplex.mem_link
/--
info: 'TopComb.ProductComplex.mem_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mem_link

#check TopComb.ProductComplex.linkFace
/--
info: 'TopComb.ProductComplex.linkFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.linkFace

#check TopComb.ProductComplex.mem_linkFace
/--
info: 'TopComb.ProductComplex.mem_linkFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mem_linkFace

#check TopComb.ProductComplex.vertexJoin_linkFace
/--
info: 'TopComb.ProductComplex.vertexJoin_linkFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.vertexJoin_linkFace

#check TopComb.ProductComplex.linkFace_vertexJoin
/--
info: 'TopComb.ProductComplex.linkFace_vertexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.linkFace_vertexJoin

#check TopComb.ProductComplex.linkIso
/--
info: 'TopComb.ProductComplex.linkIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.linkIso

#check TopComb.constApex
/--
info: 'TopComb.constApex' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constApex

#check TopComb.constApex_apply
/--
info: 'TopComb.constApex_apply' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constApex_apply

#check TopComb.vertexJoin_none_mem_homCells
/--
info: 'TopComb.vertexJoin_none_mem_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexJoin_none_mem_homCells

#check TopComb.map_homPlus_eq_link
/--
info: 'TopComb.map_homPlus_eq_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_homPlus_eq_link

#check TopComb.homPlusLinkIso
/--
info: 'TopComb.homPlusLinkIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusLinkIso

#check TopComb.neg_reducedEulerChar_eq_sum
/--
info: 'TopComb.neg_reducedEulerChar_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_reducedEulerChar_eq_sum

#check TopComb.reducedEulerChar_map_equiv
/--
info: 'TopComb.reducedEulerChar_map_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_map_equiv

#check TopComb.neg_reducedEulerChar_iJoinPre
/--
info: 'TopComb.neg_reducedEulerChar_iJoinPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_reducedEulerChar_iJoinPre

#check TopComb.JoinComplex.altSum
/--
info: 'TopComb.JoinComplex.altSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.altSum

#check TopComb.JoinComplex.exactSum
/--
info: 'TopComb.JoinComplex.exactSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exactSum

#check TopComb.JoinComplex.altSum_eq_sum_exactSum
/--
info: 'TopComb.JoinComplex.altSum_eq_sum_exactSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.altSum_eq_sum_exactSum

#check TopComb.JoinComplex.sum_neg_one_pow_card_of_subset
/--
info: 'TopComb.JoinComplex.sum_neg_one_pow_card_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_neg_one_pow_card_of_subset

#check TopComb.JoinComplex.exactSum_univ
/--
info: 'TopComb.JoinComplex.exactSum_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exactSum_univ

#check TopComb.JoinComplex.altSum_eq_neg_reducedEulerChar
/--
info: 'TopComb.JoinComplex.altSum_eq_neg_reducedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.altSum_eq_neg_reducedEulerChar

#check TopComb.ProductComplex.reducedEuler
/--
info: 'TopComb.ProductComplex.reducedEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.reducedEuler

#check TopComb.ProductComplex.reducedEuler_eq_sum
/--
info: 'TopComb.ProductComplex.reducedEuler_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.reducedEuler_eq_sum

#check TopComb.ProductComplex.reducedEuler_homCells
/--
info: 'TopComb.ProductComplex.reducedEuler_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.reducedEuler_homCells

#check TopComb.JoinComplex.exactSum_eq
/--
info: 'TopComb.JoinComplex.exactSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exactSum_eq

#check TopComb.altSum_homPlusCells
/--
info: 'TopComb.altSum_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.altSum_homPlusCells

#check TopComb.exactSum_homPlusCells
/--
info: 'TopComb.exactSum_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exactSum_homPlusCells

#check TopComb.altSum_homPlusCells_univ
/--
info: 'TopComb.altSum_homPlusCells_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.altSum_homPlusCells_univ

#check TopComb.exactSum_homPlusCells_univ
/--
info: 'TopComb.exactSum_homPlusCells_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exactSum_homPlusCells_univ

#check TopComb.exactSum_homPlusCells_empty
/--
info: 'TopComb.exactSum_homPlusCells_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exactSum_homPlusCells_empty

#check TopComb.altSum_homPlusCells_empty
/--
info: 'TopComb.altSum_homPlusCells_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.altSum_homPlusCells_empty

#check TopComb.sum_neg_one_pow_card_nonempty
/--
info: 'TopComb.sum_neg_one_pow_card_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_neg_one_pow_card_nonempty

#check TopComb.reducedEulerChar_homPlus
/--
info: 'TopComb.reducedEulerChar_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_homPlus

#check TopComb.reducedEuler_hom
/--
info: 'TopComb.reducedEuler_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEuler_hom

#check TopComb.reducedEulerChar_homPlus_ne
/--
info: 'TopComb.reducedEulerChar_homPlus_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_homPlus_ne

#check TopComb.reducedEuler_hom_ne
/--
info: 'TopComb.reducedEuler_hom_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEuler_hom_ne

#check TopComb.reducedEulerChar_indepComplex_ne
/--
info: 'TopComb.reducedEulerChar_indepComplex_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_indepComplex_ne

#check TopComb.reducedEuler_hom_complete
/--
info: 'TopComb.reducedEuler_hom_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEuler_hom_complete

#check TopComb.JoinComplex.zeroExt
/--
info: 'TopComb.JoinComplex.zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt

#check TopComb.JoinComplex.zeroExt_of_mem
/--
info: 'TopComb.JoinComplex.zeroExt_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_of_mem

#check TopComb.JoinComplex.zeroExt_of_notMem
/--
info: 'TopComb.JoinComplex.zeroExt_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_of_notMem

#check TopComb.JoinComplex.zeroExt_coe
/--
info: 'TopComb.JoinComplex.zeroExt_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_coe

#check TopComb.JoinComplex.mem_zeroExt
/--
info: 'TopComb.JoinComplex.mem_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_zeroExt

#check TopComb.JoinComplex.zeroExt_mono
/--
info: 'TopComb.JoinComplex.zeroExt_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_mono

#check TopComb.JoinComplex.zeroExt_injective
/--
info: 'TopComb.JoinComplex.zeroExt_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_injective

#check TopComb.JoinComplex.onSupport
/--
info: 'TopComb.JoinComplex.onSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.onSupport

#check TopComb.JoinComplex.mem_onSupport
/--
info: 'TopComb.JoinComplex.mem_onSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_onSupport

#check TopComb.JoinComplex.onSupport_homPlusCells
/--
info: 'TopComb.JoinComplex.onSupport_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.onSupport_homPlusCells

#check TopComb.JoinComplex.fullCells_onSupport_homPlusCells
/--
info: 'TopComb.JoinComplex.fullCells_onSupport_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCells_onSupport_homPlusCells

#check TopComb.JoinComplex.sum_card_zeroExt
/--
info: 'TopComb.JoinComplex.sum_card_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_card_zeroExt

#check TopComb.JoinComplex.size_zeroExt
/--
info: 'TopComb.JoinComplex.size_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_zeroExt

#check TopComb.JoinComplex.supp_zeroExt
/--
info: 'TopComb.JoinComplex.supp_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_zeroExt

#check TopComb.JoinComplex.card_supp_zeroExt
/--
info: 'TopComb.JoinComplex.card_supp_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_supp_zeroExt

#check TopComb.JoinComplex.supp_zeroExt_of_full
/--
info: 'TopComb.JoinComplex.supp_zeroExt_of_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_zeroExt_of_full

#check TopComb.JoinComplex.zeroExt_restrict
/--
info: 'TopComb.JoinComplex.zeroExt_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExt_restrict

#check TopComb.JoinComplex.joinExponent_zeroExt
/--
info: 'TopComb.JoinComplex.joinExponent_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinExponent_zeroExt

#check TopComb.JoinComplex.eraseAt_zeroExt
/--
info: 'TopComb.JoinComplex.eraseAt_zeroExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt_zeroExt

#check TopComb.JoinComplex.zeroExtCell
/--
info: 'TopComb.JoinComplex.zeroExtCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zeroExtCell

#check TopComb.JoinComplex.coe_zeroExtCell
/--
info: 'TopComb.JoinComplex.coe_zeroExtCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coe_zeroExtCell

#check TopComb.JoinComplex.valueAt_comp_zeroExtCell
/--
info: 'TopComb.JoinComplex.valueAt_comp_zeroExtCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_comp_zeroExtCell

#check TopComb.JoinComplex.coboundary_zeroExtCell
/--
info: 'TopComb.JoinComplex.coboundary_zeroExtCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coboundary_zeroExtCell

#check TopComb.JoinComplex.suppRestrict
/--
info: 'TopComb.JoinComplex.suppRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppRestrict

#check TopComb.JoinComplex.suppRestrict_f_apply
/--
info: 'TopComb.JoinComplex.suppRestrict_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppRestrict_f_apply

#check TopComb.JoinComplex.suppLE
/--
info: 'TopComb.JoinComplex.suppLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppLE

#check TopComb.JoinComplex.mem_suppLE
/--
info: 'TopComb.JoinComplex.mem_suppLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_suppLE

#check TopComb.JoinComplex.suppLE_mono
/--
info: 'TopComb.JoinComplex.suppLE_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppLE_mono

#check TopComb.JoinComplex.properSupport_eq_suppLE
/--
info: 'TopComb.JoinComplex.properSupport_eq_suppLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properSupport_eq_suppLE

#check TopComb.JoinComplex.suppFiltration
/--
info: 'TopComb.JoinComplex.suppFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration

#check TopComb.JoinComplex.mem_suppFiltration
/--
info: 'TopComb.JoinComplex.mem_suppFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_suppFiltration

#check TopComb.JoinComplex.suppFiltration_anti
/--
info: 'TopComb.JoinComplex.suppFiltration_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration_anti

#check TopComb.JoinComplex.d_mem_suppFiltration
/--
info: 'TopComb.JoinComplex.d_mem_suppFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_mem_suppFiltration

#check TopComb.JoinComplex.suppFiltration_eq_top
/--
info: 'TopComb.JoinComplex.suppFiltration_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration_eq_top

#check TopComb.JoinComplex.suppFiltration_eq_bot
/--
info: 'TopComb.JoinComplex.suppFiltration_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration_eq_bot

#check TopComb.JoinComplex.suppFiltration_eq_bot_of_lt
/--
info: 'TopComb.JoinComplex.suppFiltration_eq_bot_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration_eq_bot_of_lt

#check TopComb.JoinComplex.suppSS
/--
info: 'TopComb.JoinComplex.suppSS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppSS

#check TopComb.JoinComplex.isFiniteBetween_suppSS
/--
info: 'TopComb.JoinComplex.isFiniteBetween_suppSS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isFiniteBetween_suppSS

#check TopComb.JoinComplex.SuppSets
/--
info: 'TopComb.JoinComplex.SuppSets' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SuppSets

#check TopComb.JoinComplex.card_suppSets
/--
info: 'TopComb.JoinComplex.card_suppSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_suppSets

#check TopComb.JoinComplex.comp_zeroExtCell_mem
/--
info: 'TopComb.JoinComplex.comp_zeroExtCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.comp_zeroExtCell_mem

#check TopComb.JoinComplex.entryMap
/--
info: 'TopComb.JoinComplex.entryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMap

#check TopComb.JoinComplex.entryMap_apply
/--
info: 'TopComb.JoinComplex.entryMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMap_apply

#check TopComb.JoinComplex.entryMap_eq_zero_iff
/--
info: 'TopComb.JoinComplex.entryMap_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMap_eq_zero_iff

#check TopComb.JoinComplex.exists_entryMap_eq
/--
info: 'TopComb.JoinComplex.exists_entryMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_entryMap_eq

#check TopComb.JoinComplex.surjective_entryMap
/--
info: 'TopComb.JoinComplex.surjective_entryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.surjective_entryMap

#check TopComb.JoinComplex.cellCoboundary_entryMap
/--
info: 'TopComb.JoinComplex.cellCoboundary_entryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCoboundary_entryMap

#check TopComb.JoinComplex.entryMapOn
/--
info: 'TopComb.JoinComplex.entryMapOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMapOn

#check TopComb.JoinComplex.entryMapOn_apply
/--
info: 'TopComb.JoinComplex.entryMapOn_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMapOn_apply

#check TopComb.JoinComplex.surjective_entryMapOn
/--
info: 'TopComb.JoinComplex.surjective_entryMapOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.surjective_entryMapOn

#check TopComb.JoinComplex.ker_entryMapOn
/--
info: 'TopComb.JoinComplex.ker_entryMapOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ker_entryMapOn

#check TopComb.JoinComplex.grEquiv
/--
info: 'TopComb.JoinComplex.grEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.grEquiv

#check TopComb.JoinComplex.grEquiv_mk
/--
info: 'TopComb.JoinComplex.grEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.grEquiv_mk

#check TopComb.JoinComplex.suppCochains
/--
info: 'TopComb.JoinComplex.suppCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCochains

#check TopComb.JoinComplex.entryMapOnZ
/--
info: 'TopComb.JoinComplex.entryMapOnZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMapOnZ

#check TopComb.JoinComplex.entryMapOnZ_apply
/--
info: 'TopComb.JoinComplex.entryMapOnZ_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMapOnZ_apply

#check TopComb.JoinComplex.entryAt
/--
info: 'TopComb.JoinComplex.entryAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryAt

#check TopComb.JoinComplex.entryAt_apply
/--
info: 'TopComb.JoinComplex.entryAt_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryAt_apply

#check TopComb.JoinComplex.exists_zerothPageEquiv
/--
info: 'TopComb.JoinComplex.exists_zerothPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_zerothPageEquiv

#check TopComb.JoinComplex.zerothPageEquiv
/--
info: 'TopComb.JoinComplex.zerothPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zerothPageEquiv

#check TopComb.JoinComplex.zerothPageEquiv_natClass
/--
info: 'TopComb.JoinComplex.zerothPageEquiv_natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.zerothPageEquiv_natClass

#check TopComb.JoinComplex.d_entryMap_eq_zero
/--
info: 'TopComb.JoinComplex.d_entryMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_entryMap_eq_zero

#check TopComb.JoinComplex.entryClass
/--
info: 'TopComb.JoinComplex.entryClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryClass

#check TopComb.JoinComplex.entryClass_apply_eq_zero_iff
/--
info: 'TopComb.JoinComplex.entryClass_apply_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryClass_apply_eq_zero_iff

#check TopComb.JoinComplex.mem_natZ_one_of_d_entryMap
/--
info: 'TopComb.JoinComplex.mem_natZ_one_of_d_entryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_natZ_one_of_d_entryMap

#check TopComb.JoinComplex.surjective_entryClass
/--
info: 'TopComb.JoinComplex.surjective_entryClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.surjective_entryClass

#check TopComb.JoinComplex.entryClass_eq_zero_iff
/--
info: 'TopComb.JoinComplex.entryClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryClass_eq_zero_iff

#check TopComb.JoinComplex.exists_firstPageEquiv
/--
info: 'TopComb.JoinComplex.exists_firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_firstPageEquiv

#check TopComb.JoinComplex.firstPageEquiv
/--
info: 'TopComb.JoinComplex.firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstPageEquiv

#check TopComb.JoinComplex.firstPageEquiv_natClass
/--
info: 'TopComb.JoinComplex.firstPageEquiv_natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstPageEquiv_natClass

#check TopComb.JoinComplex.subsingleton_page_suppSS
/--
info: 'TopComb.JoinComplex.subsingleton_page_suppSS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_page_suppSS

#check TopComb.JoinComplex.even_evenCard_add
/--
info: 'TopComb.JoinComplex.even_evenCard_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.even_evenCard_add

#check TopComb.JoinComplex.suppIncl
/--
info: 'TopComb.JoinComplex.suppIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppIncl

#check TopComb.JoinComplex.strictMono_suppIncl
/--
info: 'TopComb.JoinComplex.strictMono_suppIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.strictMono_suppIncl

#check TopComb.JoinComplex.comapCell_mem_onSupport
/--
info: 'TopComb.JoinComplex.comapCell_mem_onSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.comapCell_mem_onSupport

#check TopComb.JoinComplex.suppComap
/--
info: 'TopComb.JoinComplex.suppComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppComap

#check TopComb.JoinComplex.suppComapLin
/--
info: 'TopComb.JoinComplex.suppComapLin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppComapLin

#check TopComb.JoinComplex.suppComapLin_apply
/--
info: 'TopComb.JoinComplex.suppComapLin_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppComapLin_apply

#check TopComb.JoinComplex.d_suppComapLin
/--
info: 'TopComb.JoinComplex.d_suppComapLin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_suppComapLin

#check TopComb.JoinComplex.SuppSets.erase
/--
info: 'TopComb.JoinComplex.SuppSets.erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SuppSets.erase

#check TopComb.JoinComplex.SuppSets.erase_subset
/--
info: 'TopComb.JoinComplex.SuppSets.erase_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SuppSets.erase_subset

#check TopComb.JoinComplex.mem_range_suppIncl_erase
/--
info: 'TopComb.JoinComplex.mem_range_suppIncl_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_range_suppIncl_erase

#check TopComb.JoinComplex.firstSign
/--
info: 'TopComb.JoinComplex.firstSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstSign

#check TopComb.JoinComplex.valueAt_eq_zero
/--
info: 'TopComb.JoinComplex.valueAt_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_eq_zero

#check TopComb.JoinComplex.entryMap_coboundary
/--
info: 'TopComb.JoinComplex.entryMap_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.entryMap_coboundary

#check TopComb.JoinComplex.sum_zsmul_class
/--
info: 'TopComb.JoinComplex.sum_zsmul_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_zsmul_class

#check TopComb.JoinComplex.firstPageEquiv_d
/--
info: 'TopComb.JoinComplex.firstPageEquiv_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstPageEquiv_d

#check TopComb.JoinComplex.firstPageEquiv_d_of_charTwo
/--
info: 'TopComb.JoinComplex.firstPageEquiv_d_of_charTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstPageEquiv_d_of_charTwo

#check TopComb.cellCochainCongr
/--
info: 'TopComb.cellCochainCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainCongr

#check TopComb.cellCochainCongr_hom_f_apply
/--
info: 'TopComb.cellCochainCongr_hom_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainCongr_hom_f_apply

#check TopComb.comapCochain_comp_cellCochainCongr
/--
info: 'TopComb.comapCochain_comp_cellCochainCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapCochain_comp_cellCochainCongr

#check TopComb.relOn
/--
info: 'TopComb.relOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relOn

#check TopComb.relOnIncl
/--
info: 'TopComb.relOnIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relOnIncl

#check TopComb.relOnIncl_injective
/--
info: 'TopComb.relOnIncl_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relOnIncl_injective

#check TopComb.homPlusSS
/--
info: 'TopComb.homPlusSS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusSS

#check TopComb.suppHomIso
/--
info: 'TopComb.suppHomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suppHomIso

#check TopComb.suppComap_comp_suppHomIso
/--
info: 'TopComb.suppComap_comp_suppHomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suppComap_comp_suppHomIso

#check TopComb.homPlusGrEquiv
/--
info: 'TopComb.homPlusGrEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusGrEquiv

#check TopComb.homPlusGrEquiv_mk
/--
info: 'TopComb.homPlusGrEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusGrEquiv_mk

#check TopComb.homPlusGrEquiv_coboundary
/--
info: 'TopComb.homPlusGrEquiv_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusGrEquiv_coboundary

#check TopComb.homPlusZerothPageEquiv
/--
info: 'TopComb.homPlusZerothPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusZerothPageEquiv

#check TopComb.homPlusZerothPageEquiv_natClass
/--
info: 'TopComb.homPlusZerothPageEquiv_natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusZerothPageEquiv_natClass

#check TopComb.suppHomologyIso
/--
info: 'TopComb.suppHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suppHomologyIso

#check TopComb.homologyMap_suppComap_comp_suppHomologyIso
/--
info: 'TopComb.homologyMap_suppComap_comp_suppHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_suppComap_comp_suppHomologyIso

#check TopComb.homPlusFirstPageEquiv
/--
info: 'TopComb.homPlusFirstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusFirstPageEquiv

#check TopComb.homPlusFirstPageEquiv_d
/--
info: 'TopComb.homPlusFirstPageEquiv_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusFirstPageEquiv_d

#check TopComb.homPlusFirstPageEquiv_d_of_charTwo
/--
info: 'TopComb.homPlusFirstPageEquiv_d_of_charTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusFirstPageEquiv_d_of_charTwo

#check TopComb.isFiniteBetween_homPlusSS
/--
info: 'TopComb.isFiniteBetween_homPlusSS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteBetween_homPlusSS

#check TopComb.homPlusConvergence
/--
info: 'TopComb.homPlusConvergence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusConvergence

#check TopComb.homPlusAbutmentEquiv
/--
info: 'TopComb.homPlusAbutmentEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusAbutmentEquiv

#check TopComb.indepComplex
/--
info: 'TopComb.indepComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepComplex

#check TopComb.mem_indepComplex
/--
info: 'TopComb.mem_indepComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_indepComplex

#check TopComb.singleton_mem_indepComplex
/--
info: 'TopComb.singleton_mem_indepComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_indepComplex

#check TopComb.indepComplex_adj
/--
info: 'TopComb.indepComplex_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepComplex_adj

#check TopComb.indepComplex_restrict
/--
info: 'TopComb.indepComplex_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepComplex_restrict

#check TopComb.indepComplex_sum
/--
info: 'TopComb.indepComplex_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepComplex_sum

#check TopComb.homPlus_eq_indepComplex
/--
info: 'TopComb.homPlus_eq_indepComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_eq_indepComplex

#check TopComb.homPlus_eq_indepComplex_prod
/--
info: 'TopComb.homPlus_eq_indepComplex_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_eq_indepComplex_prod

#check TopComb.iJoinPre
/--
info: 'TopComb.iJoinPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iJoinPre

#check TopComb.mem_iJoinPre
/--
info: 'TopComb.mem_iJoinPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_iJoinPre

#check TopComb.iJoinPre_toPre
/--
info: 'TopComb.iJoinPre_toPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iJoinPre_toPre

#check TopComb.iJoinPre_top
/--
info: 'TopComb.iJoinPre_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iJoinPre_top

#check TopComb.swapSigma
/--
info: 'TopComb.swapSigma' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.swapSigma

#check TopComb.swapSigma_apply
/--
info: 'TopComb.swapSigma_apply' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.swapSigma_apply

#check TopComb.map_homPlus_ne
/--
info: 'TopComb.map_homPlus_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_homPlus_ne

#check TopComb.image_fst_mem_indepComplex
/--
info: 'TopComb.image_fst_mem_indepComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_fst_mem_indepComplex

#check TopComb.card_le_of_mem_homPlus
/--
info: 'TopComb.card_le_of_mem_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_mem_homPlus

#check TopComb.product_mem_homPlus
/--
info: 'TopComb.product_mem_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.product_mem_homPlus

#check TopComb.dimension_homPlus
/--
info: 'TopComb.dimension_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dimension_homPlus

#check TopComb.homPlus_eq_bot
/--
info: 'TopComb.homPlus_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_eq_bot

#check TopComb.homPlus_of_isEmpty
/--
info: 'TopComb.homPlus_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlus_of_isEmpty

#check TopComb.JoinComplex.properSupport
/--
info: 'TopComb.JoinComplex.properSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properSupport

#check TopComb.JoinComplex.mem_properSupport
/--
info: 'TopComb.JoinComplex.mem_properSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_properSupport

#check TopComb.JoinComplex.not_mem_properSupport_iff
/--
info: 'TopComb.JoinComplex.not_mem_properSupport_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.not_mem_properSupport_iff

#check TopComb.JoinComplex.fullCells
/--
info: 'TopComb.JoinComplex.fullCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCells

#check TopComb.JoinComplex.mem_fullCells
/--
info: 'TopComb.JoinComplex.mem_fullCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_fullCells

#check TopComb.JoinComplex.fullCells_homPlusCells
/--
info: 'TopComb.JoinComplex.fullCells_homPlusCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCells_homPlusCells

#check TopComb.JoinComplex.size_coe
/--
info: 'TopComb.JoinComplex.size_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_coe

#check TopComb.JoinComplex.coe_notMem_properSupport
/--
info: 'TopComb.JoinComplex.coe_notMem_properSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coe_notMem_properSupport

#check TopComb.JoinComplex.evenCard
/--
info: 'TopComb.JoinComplex.evenCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.evenCard

#check TopComb.JoinComplex.evenCard_eraseAt
/--
info: 'TopComb.JoinComplex.evenCard_eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.evenCard_eraseAt

#check TopComb.JoinComplex.joinExponent_coe
/--
info: 'TopComb.JoinComplex.joinExponent_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinExponent_coe

#check TopComb.JoinComplex.neg_one_pow_evenCard_mul
/--
info: 'TopComb.JoinComplex.neg_one_pow_evenCard_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_evenCard_mul

#check TopComb.JoinComplex.shiftEmbedding
/--
info: 'TopComb.JoinComplex.shiftEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.shiftEmbedding

#check TopComb.JoinComplex.shiftEmbedding_f
/--
info: 'TopComb.JoinComplex.shiftEmbedding_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.shiftEmbedding_f

#check TopComb.JoinComplex.fullCochains
/--
info: 'TopComb.JoinComplex.fullCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCochains

#check TopComb.JoinComplex.eq_zero_of_mem_relCochains_properSupport
/--
info: 'TopComb.JoinComplex.eq_zero_of_mem_relCochains_properSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_mem_relCochains_properSupport

#check TopComb.JoinComplex.fullCell
/--
info: 'TopComb.JoinComplex.fullCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCell

#check TopComb.JoinComplex.fullCell_coe
/--
info: 'TopComb.JoinComplex.fullCell_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCell_coe

#check TopComb.JoinComplex.fullCell_injective
/--
info: 'TopComb.JoinComplex.fullCell_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCell_injective

#check TopComb.JoinComplex.exists_fullCell_eq
/--
info: 'TopComb.JoinComplex.exists_fullCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_fullCell_eq

#check TopComb.JoinComplex.rho
/--
info: 'TopComb.JoinComplex.rho' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rho

#check TopComb.JoinComplex.rho_apply
/--
info: 'TopComb.JoinComplex.rho_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rho_apply

#check TopComb.JoinComplex.neg_one_pow_smul_smul
/--
info: 'TopComb.JoinComplex.neg_one_pow_smul_smul' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_smul_smul

#check TopComb.JoinComplex.rho_single
/--
info: 'TopComb.JoinComplex.rho_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rho_single

#check TopComb.JoinComplex.cochainValue_rho
/--
info: 'TopComb.JoinComplex.cochainValue_rho' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cochainValue_rho

#check TopComb.JoinComplex.rho_coboundary
/--
info: 'TopComb.JoinComplex.rho_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rho_coboundary

#check TopComb.JoinComplex.bijective_rho
/--
info: 'TopComb.JoinComplex.bijective_rho' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.bijective_rho

#check TopComb.JoinComplex.rhoEquiv
/--
info: 'TopComb.JoinComplex.rhoEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rhoEquiv

#check TopComb.JoinComplex.rhoEquiv_apply
/--
info: 'TopComb.JoinComplex.rhoEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rhoEquiv_apply

#check TopComb.JoinComplex.d_rhoEquiv
/--
info: 'TopComb.JoinComplex.d_rhoEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_rhoEquiv

#check TopComb.JoinComplex.rhoIso
/--
info: 'TopComb.JoinComplex.rhoIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rhoIso

#check TopComb.JoinComplex.rhoIso_hom_f_apply
/--
info: 'TopComb.JoinComplex.rhoIso_hom_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rhoIso_hom_f_apply

#check TopComb.JoinComplex.mem_relCochains_eq_zero
/--
info: 'TopComb.JoinComplex.mem_relCochains_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_relCochains_eq_zero

#check TopComb.JoinComplex.fullCocycleClass
/--
info: 'TopComb.JoinComplex.fullCocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCocycleClass

#check TopComb.JoinComplex.cellCoboundary_rhoEquiv_eq_zero
/--
info: 'TopComb.JoinComplex.cellCoboundary_rhoEquiv_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCoboundary_rhoEquiv_eq_zero

#check TopComb.JoinComplex.exists_d_eq_iff
/--
info: 'TopComb.JoinComplex.exists_d_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_d_eq_iff

#check TopComb.JoinComplex.rhoCocycleClass
/--
info: 'TopComb.JoinComplex.rhoCocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.rhoCocycleClass

#check TopComb.JoinComplex.exists_fullHomologyEquiv
/--
info: 'TopComb.JoinComplex.exists_fullHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_fullHomologyEquiv

#check TopComb.JoinComplex.fullHomologyEquiv
/--
info: 'TopComb.JoinComplex.fullHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullHomologyEquiv

#check TopComb.JoinComplex.fullHomologyEquiv_fullCocycleClass
/--
info: 'TopComb.JoinComplex.fullHomologyEquiv_fullCocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullHomologyEquiv_fullCocycleClass

#check TopComb.JoinComplex.properCells
/--
info: 'TopComb.JoinComplex.properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properCells

#check TopComb.JoinComplex.mem_properCells
/--
info: 'TopComb.JoinComplex.mem_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_properCells

#check TopComb.JoinComplex.properCells_le
/--
info: 'TopComb.JoinComplex.properCells_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properCells_le

#check TopComb.JoinComplex.onSupport_properCells
/--
info: 'TopComb.JoinComplex.onSupport_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.onSupport_properCells

#check TopComb.JoinComplex.fullCells_properCells
/--
info: 'TopComb.JoinComplex.fullCells_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullCells_properCells

#check TopComb.JoinComplex.properShortComplex
/--
info: 'TopComb.JoinComplex.properShortComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properShortComplex

#check TopComb.JoinComplex.shortExact_properCells
/--
info: 'TopComb.JoinComplex.shortExact_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.shortExact_properCells

#check TopComb.JoinComplex.suppFiltration_properCells_eq_bot
/--
info: 'TopComb.JoinComplex.suppFiltration_properCells_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppFiltration_properCells_eq_bot

#check TopComb.JoinComplex.isFiniteBetween_suppSS_properCells
/--
info: 'TopComb.JoinComplex.isFiniteBetween_suppSS_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isFiniteBetween_suppSS_properCells

#check TopComb.JoinComplex.homologyToProper
/--
info: 'TopComb.JoinComplex.homologyToProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.homologyToProper

#check TopComb.JoinComplex.fullToHomology
/--
info: 'TopComb.JoinComplex.fullToHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullToHomology

#check TopComb.JoinComplex.fullToHomology_rhoCocycleClass
/--
info: 'TopComb.JoinComplex.fullToHomology_rhoCocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullToHomology_rhoCocycleClass

#check TopComb.JoinComplex.properToFull
/--
info: 'TopComb.JoinComplex.properToFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.properToFull

#check TopComb.JoinComplex.exact_fullToHomology_homologyToProper
/--
info: 'TopComb.JoinComplex.exact_fullToHomology_homologyToProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exact_fullToHomology_homologyToProper

#check TopComb.JoinComplex.exact_homologyToProper_properToFull
/--
info: 'TopComb.JoinComplex.exact_homologyToProper_properToFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exact_homologyToProper_properToFull

#check TopComb.JoinComplex.exact_properToFull_fullToHomology
/--
info: 'TopComb.JoinComplex.exact_properToFull_fullToHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exact_properToFull_fullToHomology

#check TopComb.moduleCatHomologyClass_congr
/--
info: 'TopComb.moduleCatHomologyClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCatHomologyClass_congr

#check TopComb.CochainFiltration.embeddingUpNat_f_eq
/--
info: 'TopComb.CochainFiltration.embeddingUpNat_f_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.embeddingUpNat_f_eq

#check TopComb.CochainFiltration.natZ
/--
info: 'TopComb.CochainFiltration.natZ' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.natZ

#check TopComb.CochainFiltration.mem_natZ
/--
info: 'TopComb.CochainFiltration.mem_natZ' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_natZ

#check TopComb.CochainFiltration.d_mem_natZ
/--
info: 'TopComb.CochainFiltration.d_mem_natZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_mem_natZ

#check TopComb.CochainFiltration.extendEquiv_mem_Z
/--
info: 'TopComb.CochainFiltration.extendEquiv_mem_Z' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.extendEquiv_mem_Z

#check TopComb.CochainFiltration.natZMap
/--
info: 'TopComb.CochainFiltration.natZMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.natZMap

#check TopComb.CochainFiltration.coe_natZMap
/--
info: 'TopComb.CochainFiltration.coe_natZMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.coe_natZMap

#check TopComb.CochainFiltration.surjective_natZMap
/--
info: 'TopComb.CochainFiltration.surjective_natZMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_natZMap

#check TopComb.CochainFiltration.natClass
/--
info: 'TopComb.CochainFiltration.natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.natClass

#check TopComb.CochainFiltration.surjective_natClass
/--
info: 'TopComb.CochainFiltration.surjective_natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_natClass

#check TopComb.CochainFiltration.natClass_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.natClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.natClass_eq_zero_iff

#check TopComb.CochainFiltration.page_d_natClass
/--
info: 'TopComb.CochainFiltration.page_d_natClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_d_natClass
