module

import TopComb.Hom.CWStructure
import TopComb.Hom.CellAcyclic
import TopComb.Hom.CellComparison
import TopComb.Hom.CellMaps
import TopComb.Hom.CellNaturality
import TopComb.Hom.CellOrientation
import TopComb.Hom.CellularCohomology
import TopComb.Hom.Cochain
import TopComb.Homology.ExcisiveCoupleComparison

/-!
# Axiom audit for the CW structure and the cellular cochains of Hom complexes

`Hom/CWStructure.lean`: the CW structure. `Hom/CellChains.lean`, `Hom/CellAcyclic.lean`,
`Hom/CellComparison.lean`, `Hom/Cochain.lean`: oriented chains and cochains and their comparison
with singular homology and cohomology. `Hom/CellSigns.lean`, `Hom/CellOrientation.lean`,
`Hom/CellMaps.lean`, `Hom/CellNaturality.lean`: the maps in both arguments.
`Hom/CellularCohomology.lean`: the statements for the spaces `HomSp r s`.
-/

#check TopComb.IsExcisiveCouple.quasiIso_of_isPushout
/--
info: 'TopComb.IsExcisiveCouple.quasiIso_of_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.quasiIso_of_isPushout

#check TopComb.even_inversions_comp
/--
info: 'TopComb.even_inversions_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_inversions_comp

#check TopComb.neg_one_pow_inversions_eq_sign
/--
info: 'TopComb.neg_one_pow_inversions_eq_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_inversions_eq_sign

#check TopComb.ProductComplex.cellBoundary_cellBoundary
/--
info: 'TopComb.ProductComplex.cellBoundary_cellBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellBoundary_cellBoundary

#check TopComb.ProductComplex.cellChainComplex
/--
info: 'TopComb.ProductComplex.cellChainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellChainComplex

#check TopComb.ProductComplex.facetSign_mul_comm
/--
info: 'TopComb.ProductComplex.facetSign_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.facetSign_mul_comm

#check TopComb.ProductComplex.incidence_del
/--
info: 'TopComb.ProductComplex.incidence_del' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.incidence_del

#check TopComb.ProductComplex.incidence_ne_zero_iff
/--
info: 'TopComb.ProductComplex.incidence_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.incidence_ne_zero_iff

#check TopComb.ProductComplex.exists_partialEquiv_cellSet
/--
info: 'TopComb.ProductComplex.exists_partialEquiv_cellSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_partialEquiv_cellSet

#check TopComb.ProductComplex.cwComplexOfEmbedding
/--
info: 'TopComb.ProductComplex.cwComplexOfEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cwComplexOfEmbedding

#check TopComb.ProductComplex.cwComplex
/--
info: 'TopComb.ProductComplex.cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cwComplex

#check TopComb.ProductComplex.finite_cwComplex
/--
info: 'TopComb.ProductComplex.finite_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.finite_cwComplex

#check TopComb.ProductComplex.isRegularCW_cwComplex
/--
info: 'TopComb.ProductComplex.isRegularCW_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.isRegularCW_cwComplex

#check TopComb.ProductComplex.toSubcomplex
/--
info: 'TopComb.ProductComplex.toSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toSubcomplex

#check TopComb.ProductComplex.isEmpty_cell
/--
info: 'TopComb.ProductComplex.isEmpty_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.isEmpty_cell

#check TopComb.ProductComplex.exists_cellBoundary_eq_of_cellBoundary_eq_zero
/--
info: 'TopComb.ProductComplex.exists_cellBoundary_eq_of_cellBoundary_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_cellBoundary_eq_of_cellBoundary_eq_zero

#check TopComb.ProductComplex.exists_cellBoundary_eq_of_cellAugmentation_eq_zero
/--
info: 'TopComb.ProductComplex.exists_cellBoundary_eq_of_cellAugmentation_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_cellBoundary_eq_of_cellAugmentation_eq_zero

#check TopComb.ProductComplex.quasiIso_cellToSingular
/--
info: 'TopComb.ProductComplex.quasiIso_cellToSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.quasiIso_cellToSingular

#check TopComb.ProductComplex.cellHomologyIso
/--
info: 'TopComb.ProductComplex.cellHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellHomologyIso

#check TopComb.ProductComplex.cellToSingularHomotopy
/--
info: 'TopComb.ProductComplex.cellToSingularHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellToSingularHomotopy

#check TopComb.ProductComplex.cellInclusion_comp_cellToSingular
/--
info: 'TopComb.ProductComplex.cellInclusion_comp_cellToSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellInclusion_comp_cellToSingular

#check TopComb.ProductComplex.cellCoboundary_apply
/--
info: 'TopComb.ProductComplex.cellCoboundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCoboundary_apply

#check TopComb.ProductComplex.cellCoboundary_apply_eq_sum_incidence
/--
info: 'TopComb.ProductComplex.cellCoboundary_apply_eq_sum_incidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCoboundary_apply_eq_sum_incidence

#check TopComb.ProductComplex.cellCochainIso
/--
info: 'TopComb.ProductComplex.cellCochainIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCochainIso

#check TopComb.ProductComplex.cellCohomologyIso
/--
info: 'TopComb.ProductComplex.cellCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCohomologyIso

#check TopComb.ProductComplex.cellCohomologyIso_naturality
/--
info: 'TopComb.ProductComplex.cellCohomologyIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCohomologyIso_naturality

#check TopComb.ProductComplex.cellHomologyIso_naturality
/--
info: 'TopComb.ProductComplex.cellHomologyIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellHomologyIso_naturality

#check TopComb.ProductComplex.facetSign_mapCell
/--
info: 'TopComb.ProductComplex.facetSign_mapCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.facetSign_mapCell

#check TopComb.ProductComplex.facetSign_mul_comapSign
/--
info: 'TopComb.ProductComplex.facetSign_mul_comapSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.facetSign_mul_comapSign

#check TopComb.ProductComplex.mapSign_comp
/--
info: 'TopComb.ProductComplex.mapSign_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapSign_comp

#check TopComb.ProductComplex.comapSign_comp
/--
info: 'TopComb.ProductComplex.comapSign_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapSign_comp

#check TopComb.ProductComplex.mapSign_perm
/--
info: 'TopComb.ProductComplex.mapSign_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapSign_perm

#check TopComb.ProductComplex.comapSign_swap
/--
info: 'TopComb.ProductComplex.comapSign_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapSign_swap

#check TopComb.ProductComplex.mapChain
/--
info: 'TopComb.ProductComplex.mapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChain

#check TopComb.ProductComplex.mapChain_f_cellChain
/--
info: 'TopComb.ProductComplex.mapChain_f_cellChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChain_f_cellChain

#check TopComb.ProductComplex.mapChain_comp
/--
info: 'TopComb.ProductComplex.mapChain_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChain_comp

#check TopComb.ProductComplex.mapChain_id
/--
info: 'TopComb.ProductComplex.mapChain_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChain_id

#check TopComb.ProductComplex.comapChain
/--
info: 'TopComb.ProductComplex.comapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapChain

#check TopComb.ProductComplex.comapChain_f_cellChain
/--
info: 'TopComb.ProductComplex.comapChain_f_cellChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapChain_f_cellChain

#check TopComb.ProductComplex.comapChain_comp
/--
info: 'TopComb.ProductComplex.comapChain_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapChain_comp

#check TopComb.ProductComplex.comapChain_id
/--
info: 'TopComb.ProductComplex.comapChain_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapChain_id

#check TopComb.ProductComplex.mapChain_comp_comapChain
/--
info: 'TopComb.ProductComplex.mapChain_comp_comapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChain_comp_comapChain

#check TopComb.ProductComplex.homotopyOfNatural
/--
info: 'TopComb.ProductComplex.homotopyOfNatural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.homotopyOfNatural

#check TopComb.ProductComplex.mapChainHomotopy
/--
info: 'TopComb.ProductComplex.mapChainHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapChainHomotopy

#check TopComb.ProductComplex.comapChainHomotopy
/--
info: 'TopComb.ProductComplex.comapChainHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapChainHomotopy

#check TopComb.ProductComplex.cellHomologyIso_mapChain
/--
info: 'TopComb.ProductComplex.cellHomologyIso_mapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellHomologyIso_mapChain

#check TopComb.ProductComplex.cellCohomologyIso_mapChain
/--
info: 'TopComb.ProductComplex.cellCohomologyIso_mapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCohomologyIso_mapChain

#check TopComb.ProductComplex.cellHomologyIso_comapChain
/--
info: 'TopComb.ProductComplex.cellHomologyIso_comapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellHomologyIso_comapChain

#check TopComb.ProductComplex.cellCohomologyIso_comapChain
/--
info: 'TopComb.ProductComplex.cellCohomologyIso_comapChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellCohomologyIso_comapChain

#check TopComb.HomComplex.HomSp.cwComplex
/--
info: 'TopComb.HomComplex.HomSp.cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cwComplex

#check TopComb.HomComplex.HomSp.finite_cwComplex
/--
info: 'TopComb.HomComplex.HomSp.finite_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.finite_cwComplex

#check TopComb.HomComplex.HomSp.isRegularCW
/--
info: 'TopComb.HomComplex.HomSp.isRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isRegularCW

#check TopComb.HomComplex.HomSp.closedCell_cellEquiv
/--
info: 'TopComb.HomComplex.HomSp.closedCell_cellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.closedCell_cellEquiv

#check TopComb.HomComplex.HomSp.mem_openCell_cellEquiv_iff
/--
info: 'TopComb.HomComplex.HomSp.mem_openCell_cellEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mem_openCell_cellEquiv_iff

#check TopComb.HomComplex.HomSp.facePosetIso
/--
info: 'TopComb.HomComplex.HomSp.facePosetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.facePosetIso

#check TopComb.HomComplex.HomSp.cochains_d_apply
/--
info: 'TopComb.HomComplex.HomSp.cochains_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cochains_d_apply

#check TopComb.HomComplex.HomSp.cochains_d_apply_of_charTwo
/--
info: 'TopComb.HomComplex.HomSp.cochains_d_apply_of_charTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cochains_d_apply_of_charTwo

#check TopComb.HomComplex.HomSp.homologyIso
/--
info: 'TopComb.HomComplex.HomSp.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homologyIso

#check TopComb.HomComplex.HomSp.cohomologyIso
/--
info: 'TopComb.HomComplex.HomSp.cohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cohomologyIso

#check TopComb.HomComplex.HomSp.isZero_H
/--
info: 'TopComb.HomComplex.HomSp.isZero_H' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isZero_H

#check TopComb.HomComplex.HomSp.pull_comp_cohomologyIso
/--
info: 'TopComb.HomComplex.HomSp.pull_comp_cohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pull_comp_cohomologyIso

#check TopComb.HomComplex.HomSp.homologyIso_comp_map
/--
info: 'TopComb.HomComplex.HomSp.homologyIso_comp_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homologyIso_comp_map

#check TopComb.HomComplex.HomSp.mapCochains_f_apply
/--
info: 'TopComb.HomComplex.HomSp.mapCochains_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mapCochains_f_apply

#check TopComb.HomComplex.HomSp.mapCochains_comp
/--
info: 'TopComb.HomComplex.HomSp.mapCochains_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mapCochains_comp

#check TopComb.HomComplex.HomSp.pull_map
/--
info: 'TopComb.HomComplex.HomSp.pull_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pull_map

#check TopComb.HomComplex.HomSp.homologyIso_map
/--
info: 'TopComb.HomComplex.HomSp.homologyIso_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homologyIso_map

#check TopComb.HomComplex.HomSp.comapCochains_f_apply
/--
info: 'TopComb.HomComplex.HomSp.comapCochains_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comapCochains_f_apply

#check TopComb.HomComplex.HomSp.comapCochains_comp
/--
info: 'TopComb.HomComplex.HomSp.comapCochains_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comapCochains_comp

#check TopComb.HomComplex.HomSp.pull_comap
/--
info: 'TopComb.HomComplex.HomSp.pull_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pull_comap

#check TopComb.HomComplex.HomSp.homologyIso_comap
/--
info: 'TopComb.HomComplex.HomSp.homologyIso_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homologyIso_comap

#check TopComb.HomComplex.HomSp.flipCochains_comp_self
/--
info: 'TopComb.HomComplex.HomSp.flipCochains_comp_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.flipCochains_comp_self

#check TopComb.HomComplex.HomSp.flipCochains_f_apply
/--
info: 'TopComb.HomComplex.HomSp.flipCochains_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.flipCochains_f_apply

#check TopComb.HomComplex.HomSp.pull_flip
/--
info: 'TopComb.HomComplex.HomSp.pull_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pull_flip

#check TopComb.HomComplex.HomSp.flipCochains_comp_mapCochains
/--
info: 'TopComb.HomComplex.HomSp.flipCochains_comp_mapCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.flipCochains_comp_mapCochains
