module

import TopComb.Nerve.RetractionCollapse
import TopComb.Nerve.UpperFiber
import TopComb.Graph.Fold
import TopComb.Hom.Product
import TopComb.Hom.EdgeNeighborhood
import TopComb.Hom.Fold
import TopComb.Hom.FoldCells
import TopComb.Hom.Flag

/-!
# Axiom audit for folds, products and `1`-skeletons of Hom complexes

`Nerve/RetractionCollapse.lean`, `Nerve/UpperFiber.lean`: retractions of posets and their order
complexes. `Graph/Fold.lean`: folds of graphs. `Hom/Product.lean`, `Hom/EdgeNeighborhood.lean`,
`Hom/Fold.lean`, `Hom/FoldCells.lean`, `Hom/Flag.lean`: Hom complexes of products and of folds, the
neighbourhood complex, and complexes of morphisms with isomorphic `1`-skeletons.
-/

#check TopComb.Nerve.realizationMap_comp_of_leftInverse
/--
info: 'TopComb.Nerve.realizationMap_comp_of_leftInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.realizationMap_comp_of_leftInverse

#check TopComb.Nerve.HomotopyRetraction
/--
info: 'TopComb.Nerve.HomotopyRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HomotopyRetraction

#check TopComb.Nerve.HomotopyRetraction.homotopyEquiv
/--
info: 'TopComb.Nerve.HomotopyRetraction.homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HomotopyRetraction.homotopyEquiv

#check TopComb.Nerve.HomotopyRetraction.of_orderIso
/--
info: 'TopComb.Nerve.HomotopyRetraction.of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HomotopyRetraction.of_orderIso

#check TopComb.Nerve.HomotopyRetraction.trans
/--
info: 'TopComb.Nerve.HomotopyRetraction.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HomotopyRetraction.trans

#check TopComb.Nerve.CollapseRetraction
/--
info: 'TopComb.Nerve.CollapseRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CollapseRetraction

#check TopComb.Nerve.map_fullSub_orderComplex_range
/--
info: 'TopComb.Nerve.map_fullSub_orderComplex_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_fullSub_orderComplex_range

#check TopComb.Nerve.CollapseRetraction.of_orderIso
/--
info: 'TopComb.Nerve.CollapseRetraction.of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CollapseRetraction.of_orderIso

#check TopComb.Nerve.CollapseRetraction.trans
/--
info: 'TopComb.Nerve.CollapseRetraction.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CollapseRetraction.trans

#check TopComb.Nerve.CollapseRetraction.sameSimpleHomotopyType
/--
info: 'TopComb.Nerve.CollapseRetraction.sameSimpleHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CollapseRetraction.sameSimpleHomotopyType

#check TopComb.Nerve.CollapseRetraction.homotopicRel
/--
info: 'TopComb.Nerve.CollapseRetraction.homotopicRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CollapseRetraction.homotopicRel

#check TopComb.Nerve.ClosureRetraction
/--
info: 'TopComb.Nerve.ClosureRetraction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction

#check TopComb.Nerve.ClosureRetraction.of_le
/--
info: 'TopComb.Nerve.ClosureRetraction.of_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.of_le

#check TopComb.Nerve.ClosureRetraction.collapseRetraction
/--
info: 'TopComb.Nerve.ClosureRetraction.collapseRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.collapseRetraction

#check TopComb.Nerve.ClosureRetraction.collapsesTo
/--
info: 'TopComb.Nerve.ClosureRetraction.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.collapsesTo

#check TopComb.Nerve.ClosureRetraction.homotopyRetraction
/--
info: 'TopComb.Nerve.ClosureRetraction.homotopyRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.ClosureRetraction.homotopyRetraction

#check TopComb.Nerve.orderComplexToDual
/--
info: 'TopComb.Nerve.orderComplexToDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexToDual

#check TopComb.Nerve.coe_orderComplexToDual
/--
info: 'TopComb.Nerve.coe_orderComplexToDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.coe_orderComplexToDual

#check TopComb.Nerve.orderComplexDualHomeomorph
/--
info: 'TopComb.Nerve.orderComplexDualHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexDualHomeomorph

#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_ge
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_ge

#check TopComb.inducedRel
/--
info: 'TopComb.inducedRel' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel

#check TopComb.inducedRel_loopGraph
/--
info: 'TopComb.inducedRel_loopGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel_loopGraph

#check TopComb.inducedRel_simpleGraph
/--
info: 'TopComb.inducedRel_simpleGraph' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel_simpleGraph

#check TopComb.inducedRel.incl
/--
info: 'TopComb.inducedRel.incl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.incl

#check TopComb.inducedRel.coe_incl
/--
info: 'TopComb.inducedRel.coe_incl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.coe_incl

#check TopComb.inducedRel.incl_injective
/--
info: 'TopComb.inducedRel.incl_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.incl_injective

#check TopComb.inducedRel.val
/--
info: 'TopComb.inducedRel.val' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.val

#check TopComb.inducedRel.val_apply
/--
info: 'TopComb.inducedRel.val_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.val_apply

#check TopComb.inducedRel.univIso
/--
info: 'TopComb.inducedRel.univIso' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedRel.univIso

#check TopComb.IsFold
/--
info: 'TopComb.IsFold' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold

#check TopComb.isFold_iff_of_symm
/--
info: 'TopComb.isFold_iff_of_symm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFold_iff_of_symm

#check TopComb.FoldRetraction
/--
info: 'TopComb.FoldRetraction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction

#check TopComb.IsFold.mem_compl
/--
info: 'TopComb.IsFold.mem_compl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.mem_compl

#check TopComb.IsFold.retraction
/--
info: 'TopComb.IsFold.retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.retraction

#check TopComb.IsFold.coe_retraction_self
/--
info: 'TopComb.IsFold.coe_retraction_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.coe_retraction_self

#check TopComb.IsFold.coe_retraction_of_ne
/--
info: 'TopComb.IsFold.coe_retraction_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.coe_retraction_of_ne

#check TopComb.IsFold.foldRetraction
/--
info: 'TopComb.IsFold.foldRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.foldRetraction

#check TopComb.isFold_iff_forall_rel
/--
info: 'TopComb.isFold_iff_forall_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFold_iff_forall_rel

#check TopComb.not_isFold_eq_bool
/--
info: 'TopComb.not_isFold_eq_bool' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isFold_eq_bool

#check TopComb.FoldStep
/--
info: 'TopComb.FoldStep' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldStep

#check TopComb.FoldsTo
/--
info: 'TopComb.FoldsTo' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldsTo

#check TopComb.FoldStep.subset
/--
info: 'TopComb.FoldStep.subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldStep.subset

#check TopComb.FoldsTo.subset
/--
info: 'TopComb.FoldsTo.subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldsTo.subset

#check TopComb.IsFold.foldsTo
/--
info: 'TopComb.IsFold.foldsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.foldsTo

#check TopComb.FoldStep.exists_retraction
/--
info: 'TopComb.FoldStep.exists_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldStep.exists_retraction

#check TopComb.eq_of_adj_of_dist_add_one
/--
info: 'TopComb.eq_of_adj_of_dist_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_adj_of_dist_add_one

#check TopComb.foldsTo_edge_of_isTree
/--
info: 'TopComb.foldsTo_edge_of_isTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldsTo_edge_of_isTree

#check TopComb.foldsTo_edge_cycleGraph_four
/--
info: 'TopComb.foldsTo_edge_cycleGraph_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldsTo_edge_cycleGraph_four

#check TopComb.exists_foldsTo_compl_of_isAcyclic
/--
info: 'TopComb.exists_foldsTo_compl_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_foldsTo_compl_of_isAcyclic

#check TopComb.HomCell.prodEmbedding
/--
info: 'TopComb.HomCell.prodEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.prodEmbedding

#check TopComb.HomCell.prodEmbedding_apply
/--
info: 'TopComb.HomCell.prodEmbedding_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.prodEmbedding_apply

#check TopComb.HomCell.prodProj
/--
info: 'TopComb.HomCell.prodProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.prodProj

#check TopComb.HomCell.prodProj_apply
/--
info: 'TopComb.HomCell.prodProj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.prodProj_apply

#check TopComb.HomCell.closureRetraction_prod
/--
info: 'TopComb.HomCell.closureRetraction_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.closureRetraction_prod

#check TopComb.HomCell.curryEmbedding
/--
info: 'TopComb.HomCell.curryEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.curryEmbedding

#check TopComb.HomCell.mem_curryEmbedding
/--
info: 'TopComb.HomCell.mem_curryEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mem_curryEmbedding

#check TopComb.HomCell.uncurryMap
/--
info: 'TopComb.HomCell.uncurryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.uncurryMap

#check TopComb.HomCell.uncurryMap_apply
/--
info: 'TopComb.HomCell.uncurryMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.uncurryMap_apply

#check TopComb.HomCell.closureRetraction_curry
/--
info: 'TopComb.HomCell.closureRetraction_curry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.closureRetraction_curry

#check TopComb.loopedGraph
/--
info: 'TopComb.loopedGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopedGraph

#check TopComb.loopedGraph_adj
/--
info: 'TopComb.loopedGraph_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopedGraph_adj

#check TopComb.loopedGraph_adj_of_symm
/--
info: 'TopComb.loopedGraph_adj_of_symm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopedGraph_adj_of_symm

#check TopComb.LoopGraph.toSimple_induce_loops
/--
info: 'TopComb.LoopGraph.toSimple_induce_loops' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.toSimple_induce_loops

#check TopComb.HomCell.loopRelCliqueIso
/--
info: 'TopComb.HomCell.loopRelCliqueIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.loopRelCliqueIso

#check TopComb.HomCell.mem_loopRelCliqueIso
/--
info: 'TopComb.HomCell.mem_loopRelCliqueIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mem_loopRelCliqueIso

#check TopComb.HomCell.sameSimpleHomotopyType_loopRel
/--
info: 'TopComb.HomCell.sameSimpleHomotopyType_loopRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sameSimpleHomotopyType_loopRel

#check TopComb.HomCell.loopRelProdIso
/--
info: 'TopComb.HomCell.loopRelProdIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.loopRelProdIso

#check TopComb.HomCell.sameSimpleHomotopyType_cliqueComplex
/--
info: 'TopComb.HomCell.sameSimpleHomotopyType_cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sameSimpleHomotopyType_cliqueComplex

#check TopComb.collapsible_bipFst_fiber
/--
info: 'TopComb.collapsible_bipFst_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsible_bipFst_fiber

#check TopComb.sameSimpleHomotopyType_bipCells
/--
info: 'TopComb.sameSimpleHomotopyType_bipCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_bipCells

#check TopComb.exists_homotopyEquiv_bipFst
/--
info: 'TopComb.exists_homotopyEquiv_bipFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_bipFst

#check TopComb.HomCell.sameSimpleHomotopyType_edge
/--
info: 'TopComb.HomCell.sameSimpleHomotopyType_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sameSimpleHomotopyType_edge

#check TopComb.HomCell.comapEmbedding
/--
info: 'TopComb.HomCell.comapEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comapEmbedding

#check TopComb.HomCell.comapEmbedding_apply
/--
info: 'TopComb.HomCell.comapEmbedding_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comapEmbedding_apply

#check TopComb.HomCell.mapEmbedding
/--
info: 'TopComb.HomCell.mapEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mapEmbedding

#check TopComb.HomCell.mapEmbedding_trans
/--
info: 'TopComb.HomCell.mapEmbedding_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mapEmbedding_trans

#check TopComb.HomCell.mapEmbedding_apply
/--
info: 'TopComb.HomCell.mapEmbedding_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mapEmbedding_apply

#check TopComb.FoldRetraction.injective
/--
info: 'TopComb.FoldRetraction.injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction.injective

#check TopComb.FoldRetraction.surjective
/--
info: 'TopComb.FoldRetraction.surjective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction.surjective

#check TopComb.FoldRetraction.rel
/--
info: 'TopComb.FoldRetraction.rel' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction.rel

#check TopComb.FoldRetraction.closureRetraction_comap
/--
info: 'TopComb.FoldRetraction.closureRetraction_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction.closureRetraction_comap

#check TopComb.FoldRetraction.closureRetraction_map
/--
info: 'TopComb.FoldRetraction.closureRetraction_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldRetraction.closureRetraction_map

#check TopComb.FoldsTo.exists_retraction_comap
/--
info: 'TopComb.FoldsTo.exists_retraction_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldsTo.exists_retraction_comap

#check TopComb.FoldsTo.exists_retraction_map
/--
info: 'TopComb.FoldsTo.exists_retraction_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FoldsTo.exists_retraction_map

#check TopComb.HomCell.nonempty_iso_of_isNClique
/--
info: 'TopComb.HomCell.nonempty_iso_of_isNClique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.nonempty_iso_of_isNClique

#check TopComb.HomCell.sameSimpleHomotopyType_compl_of_isAcyclic
/--
info: 'TopComb.HomCell.sameSimpleHomotopyType_compl_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sameSimpleHomotopyType_compl_of_isAcyclic

#check TopComb.HomCell.nonempty_homotopyEquiv_compl_of_isAcyclic
/--
info: 'TopComb.HomCell.nonempty_homotopyEquiv_compl_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.nonempty_homotopyEquiv_compl_of_isAcyclic

#check TopComb.ElementaryCellCollapse
/--
info: 'TopComb.ElementaryCellCollapse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ElementaryCellCollapse

#check TopComb.ElementaryCellCollapse.cellCollapsesTo
/--
info: 'TopComb.ElementaryCellCollapse.cellCollapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ElementaryCellCollapse.cellCollapsesTo

#check TopComb.cellCollapsesTo_of_reflTransGen
/--
info: 'TopComb.cellCollapsesTo_of_reflTransGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCollapsesTo_of_reflTransGen

#check TopComb.ProductComplex.addElement
/--
info: 'TopComb.ProductComplex.addElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.addElement

#check TopComb.ProductComplex.coe_addElement_self
/--
info: 'TopComb.ProductComplex.coe_addElement_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coe_addElement_self

#check TopComb.ProductComplex.addElement_of_ne
/--
info: 'TopComb.ProductComplex.addElement_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.addElement_of_ne

#check TopComb.ProductComplex.le_addElement
/--
info: 'TopComb.ProductComplex.le_addElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.le_addElement

#check TopComb.ProductComplex.exists_addElement_eq
/--
info: 'TopComb.ProductComplex.exists_addElement_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_addElement_eq

#check TopComb.ProductComplex.covBy_addElement
/--
info: 'TopComb.ProductComplex.covBy_addElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.covBy_addElement

#check TopComb.reflTransGen_elementaryCellCollapse_of_insert
/--
info: 'TopComb.reflTransGen_elementaryCellCollapse_of_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflTransGen_elementaryCellCollapse_of_insert

#check TopComb.IsFold.reflTransGen_elementaryCellCollapse_homCells
/--
info: 'TopComb.IsFold.reflTransGen_elementaryCellCollapse_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.reflTransGen_elementaryCellCollapse_homCells

#check TopComb.IsFold.cellCollapsesTo_homCells
/--
info: 'TopComb.IsFold.cellCollapsesTo_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFold.cellCollapsesTo_homCells

#check TopComb.setOf_forall_subset_homCells
/--
info: 'TopComb.setOf_forall_subset_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_forall_subset_homCells

#check TopComb.setOf_forall_notMem_homCells
/--
info: 'TopComb.setOf_forall_notMem_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_forall_notMem_homCells

#check TopComb.IsProductCell.map
/--
info: 'TopComb.IsProductCell.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductCell.map

#check TopComb.productFlagCellCongr
/--
info: 'TopComb.productFlagCellCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productFlagCellCongr

#check TopComb.coe_productFlagCellCongr
/--
info: 'TopComb.coe_productFlagCellCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_productFlagCellCongr

#check TopComb.ProductComplex.exists_lt_dim_add_one
/--
info: 'TopComb.ProductComplex.exists_lt_dim_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_lt_dim_add_one

#check TopComb.ProductComplex.dim_orderIso
/--
info: 'TopComb.ProductComplex.dim_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_orderIso

#check TopComb.morphismComplexCongr
/--
info: 'TopComb.morphismComplexCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.morphismComplexCongr

#check TopComb.cellVertices_morphismComplexCongr
/--
info: 'TopComb.cellVertices_morphismComplexCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellVertices_morphismComplexCongr

#check TopComb.nonempty_skeleton_iso
/--
info: 'TopComb.nonempty_skeleton_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_skeleton_iso

#check TopComb.exists_triangle_or_square_hammingGraph
/--
info: 'TopComb.exists_triangle_or_square_hammingGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_triangle_or_square_hammingGraph

#check TopComb.isProductCell_cycleGraph_five_iff
/--
info: 'TopComb.isProductCell_cycleGraph_five_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProductCell_cycleGraph_five_iff

#check TopComb.isEmpty_skeleton_iso_cycleGraph_five
/--
info: 'TopComb.isEmpty_skeleton_iso_cycleGraph_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_skeleton_iso_cycleGraph_five

#check TopComb.isEmpty_morphismComplex_iso_pentagon
/--
info: 'TopComb.isEmpty_morphismComplex_iso_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_morphismComplex_iso_pentagon

#check TopComb.loopedSquare
/--
info: 'TopComb.loopedSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopedSquare

#check TopComb.isEmpty_homCells_loopRel_iso_productFlagCell
/--
info: 'TopComb.isEmpty_homCells_loopRel_iso_productFlagCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_homCells_loopRel_iso_productFlagCell
