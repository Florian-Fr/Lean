module

import TopComb.Graph.LoopGraphCat
import TopComb.Hom.Configuration
import TopComb.Hom.Neighborhood
import TopComb.Hom.ProductFlag
import TopComb.Hom.Support
import TopComb.Simplicial.CategoricalProduct

/-!
# Axiom audit for graphs with loops and the cells of Hom complexes

`Graph/LoopGraph.lean`, `Graph/LoopGraphCat.lean`: graphs with loops, products, power graphs and the
category of graphs. `Hom/ProductComplex.lean`, `Hom/Cells.lean`, `Hom/Neighborhood.lean`,
`Hom/Support.lean`, `Hom/Configuration.lean`, `Hom/ProductFlag.lean`: complexes of products of
simplices, the posets of cells of Hom complexes, neighbourhood complexes, the cells of the points of
the space `HomSp`, discrete configuration spaces and prodsimplicial flag complexes.
`Simplicial/CategoricalProduct.lean`: the category of abstract simplicial complexes. Every guarded
axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.prodRel.irrefl_left
/--
info: 'TopComb.prodRel.irrefl_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRel.irrefl_left

#check TopComb.prodRel.irrefl_right
/--
info: 'TopComb.prodRel.irrefl_right' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRel.irrefl_right

#check TopComb.prodRel.hom_ext
/--
info: 'TopComb.prodRel.hom_ext' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRel.hom_ext

#check TopComb.prodRel.homEquiv
/--
info: 'TopComb.prodRel.homEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRel.homEquiv

#check TopComb.loopRelHomEquiv
/--
info: 'TopComb.loopRelHomEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopRelHomEquiv

#check TopComb.prodLoopRelIso
/--
info: 'TopComb.prodLoopRelIso' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodLoopRelIso

#check TopComb.powRel.self_iff
/--
info: 'TopComb.powRel.self_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powRel.self_iff

#check TopComb.powRel.curry
/--
info: 'TopComb.powRel.curry' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powRel.curry

#check TopComb.powRel.eval_comp_map_curry
/--
info: 'TopComb.powRel.eval_comp_map_curry' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powRel.eval_comp_map_curry

#check TopComb.LoopGraph.adj_comm
/--
info: 'TopComb.LoopGraph.adj_comm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.adj_comm

#check TopComb.LoopGraph.adj_symm
/--
info: 'TopComb.LoopGraph.adj_symm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.adj_symm

#check TopComb.LoopGraph.adj_injective
/--
info: 'TopComb.LoopGraph.adj_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.adj_injective

#check TopComb.LoopGraph.le_iff
/--
info: 'TopComb.LoopGraph.le_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.le_iff

#check TopComb.LoopGraph.top_adj
/--
info: 'TopComb.LoopGraph.top_adj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.top_adj

#check TopComb.LoopGraph.bot_adj
/--
info: 'TopComb.LoopGraph.bot_adj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.bot_adj

#check TopComb.LoopGraph.exists_hom_iff
/--
info: 'TopComb.LoopGraph.exists_hom_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.exists_hom_iff

#check TopComb.LoopGraph.isLoopless_iff_loops
/--
info: 'TopComb.LoopGraph.isLoopless_iff_loops' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.isLoopless_iff_loops

#check TopComb.LoopGraph.map_loops
/--
info: 'TopComb.LoopGraph.map_loops' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.map_loops

#check TopComb.LoopGraph.IsLoopless.of_hom
/--
info: 'TopComb.LoopGraph.IsLoopless.of_hom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.IsLoopless.of_hom

#check TopComb.LoopGraph.isLoopless_ofSimple
/--
info: 'TopComb.LoopGraph.isLoopless_ofSimple' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.isLoopless_ofSimple

#check TopComb.LoopGraph.toSimple_ofSimple
/--
info: 'TopComb.LoopGraph.toSimple_ofSimple' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.toSimple_ofSimple

#check TopComb.LoopGraph.ofSimple_injective
/--
info: 'TopComb.LoopGraph.ofSimple_injective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.ofSimple_injective

#check TopComb.LoopGraph.ofSimple_le_ofSimple
/--
info: 'TopComb.LoopGraph.ofSimple_le_ofSimple' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.ofSimple_le_ofSimple

#check TopComb.LoopGraph.ofSimple_toSimple_iff
/--
info: 'TopComb.LoopGraph.ofSimple_toSimple_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.ofSimple_toSimple_iff

#check TopComb.LoopGraph.isLoopless_iff_exists
/--
info: 'TopComb.LoopGraph.isLoopless_iff_exists' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.isLoopless_iff_exists

#check TopComb.LoopGraph.complete_adj
/--
info: 'TopComb.LoopGraph.complete_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.complete_adj

#check TopComb.LoopGraph.homCompleteEquiv
/--
info: 'TopComb.LoopGraph.homCompleteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.homCompleteEquiv

#check TopComb.LoopGraph.nonempty_hom_complete_iff
/--
info: 'TopComb.LoopGraph.nonempty_hom_complete_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.nonempty_hom_complete_iff

#check TopComb.LoopGraph.strongCompl_strongCompl
/--
info: 'TopComb.LoopGraph.strongCompl_strongCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.strongCompl_strongCompl

#check TopComb.LoopGraph.strongCompl_complete_adj
/--
info: 'TopComb.LoopGraph.strongCompl_complete_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.strongCompl_complete_adj

#check TopComb.LoopGraph.prod_adj
/--
info: 'TopComb.LoopGraph.prod_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.prod_adj

#check TopComb.LoopGraph.loops_prod
/--
info: 'TopComb.LoopGraph.loops_prod' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.loops_prod

#check TopComb.LoopGraph.pow_adj
/--
info: 'TopComb.LoopGraph.pow_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.pow_adj

#check TopComb.LoopGraph.mem_loops_pow
/--
info: 'TopComb.LoopGraph.mem_loops_pow' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.mem_loops_pow

#check TopComb.LoopGraphCat.hom_ext
/--
info: 'TopComb.LoopGraphCat.hom_ext' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.hom_ext

#check TopComb.LoopGraphCat.isoEquiv
/--
info: 'TopComb.LoopGraphCat.isoEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.isoEquiv

#check TopComb.LoopGraphCat.nonempty_iso_iff
/--
info: 'TopComb.LoopGraphCat.nonempty_iso_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.nonempty_iso_iff

#check TopComb.LoopGraphCat.isTerminalLoop
/--
info: 'TopComb.LoopGraphCat.isTerminalLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.isTerminalLoop

#check TopComb.LoopGraphCat.isInitialEmpty
/--
info: 'TopComb.LoopGraphCat.isInitialEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.isInitialEmpty

#check TopComb.LoopGraphCat.isLimitProd
/--
info: 'TopComb.LoopGraphCat.isLimitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraphCat.isLimitProd

#check TopComb.NonemptyFinset.single_injective
/--
info: 'TopComb.NonemptyFinset.single_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.single_injective

#check TopComb.NonemptyFinset.single_le_iff
/--
info: 'TopComb.NonemptyFinset.single_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.single_le_iff

#check TopComb.NonemptyFinset.le_iff
/--
info: 'TopComb.NonemptyFinset.le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.le_iff

#check TopComb.NonemptyFinset.image_single
/--
info: 'TopComb.NonemptyFinset.image_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.image_single

#check TopComb.NonemptyFinset.image_mono
/--
info: 'TopComb.NonemptyFinset.image_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.image_mono

#check TopComb.ProductComplex.vertexCell_injective
/--
info: 'TopComb.ProductComplex.vertexCell_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.vertexCell_injective

#check TopComb.ProductComplex.vertexCell_le_iff
/--
info: 'TopComb.ProductComplex.vertexCell_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.vertexCell_le_iff

#check TopComb.ProductComplex.sections_vertexCell
/--
info: 'TopComb.ProductComplex.sections_vertexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.sections_vertexCell

#check TopComb.ProductComplex.sections_nonempty
/--
info: 'TopComb.ProductComplex.sections_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.sections_nonempty

#check TopComb.ProductComplex.exists_section
/--
info: 'TopComb.ProductComplex.exists_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_section

#check TopComb.ProductComplex.exists_section₂
/--
info: 'TopComb.ProductComplex.exists_section₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_section₂

#check TopComb.ProductComplex.sections_subset_iff
/--
info: 'TopComb.ProductComplex.sections_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.sections_subset_iff

#check TopComb.ProductComplex.sections_injective
/--
info: 'TopComb.ProductComplex.sections_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.sections_injective

#check TopComb.ProductComplex.sections_subset_vertices
/--
info: 'TopComb.ProductComplex.sections_subset_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.sections_subset_vertices

#check TopComb.ProductComplex.isMin_iff
/--
info: 'TopComb.ProductComplex.isMin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.isMin_iff

#check TopComb.ProductComplex.isEmpty_iff_vertices
/--
info: 'TopComb.ProductComplex.isEmpty_iff_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.isEmpty_iff_vertices

#check TopComb.ProductComplex.power_top
/--
info: 'TopComb.ProductComplex.power_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.power_top

#check TopComb.ProductComplex.dim_mono
/--
info: 'TopComb.ProductComplex.dim_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_mono

#check TopComb.ProductComplex.dim_strictMono
/--
info: 'TopComb.ProductComplex.dim_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_strictMono

#check TopComb.ProductComplex.dim_vertexCell
/--
info: 'TopComb.ProductComplex.dim_vertexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_vertexCell

#check TopComb.ProductComplex.dim_eq_zero_iff
/--
info: 'TopComb.ProductComplex.dim_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_eq_zero_iff

#check TopComb.ProductComplex.mapCell_vertexCell
/--
info: 'TopComb.ProductComplex.mapCell_vertexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapCell_vertexCell

#check TopComb.ProductComplex.comapCell_vertexCell
/--
info: 'TopComb.ProductComplex.comapCell_vertexCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.comapCell_vertexCell

#check TopComb.ProductComplex.mapCell_comapCell
/--
info: 'TopComb.ProductComplex.mapCell_comapCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mapCell_comapCell

#check TopComb.ProductComplex.dim_mapCell
/--
info: 'TopComb.ProductComplex.dim_mapCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_mapCell

#check TopComb.ProductComplex.dim_mapCell_le
/--
info: 'TopComb.ProductComplex.dim_mapCell_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_mapCell_le

#check TopComb.vertices_morphismComplex
/--
info: 'TopComb.vertices_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertices_morphismComplex

#check TopComb.gc_vertices_morphismComplex
/--
info: 'TopComb.gc_vertices_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gc_vertices_morphismComplex

#check TopComb.morphismComplex_mono
/--
info: 'TopComb.morphismComplex_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.morphismComplex_mono

#check TopComb.morphismComplex_injective
/--
info: 'TopComb.morphismComplex_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.morphismComplex_injective

#check TopComb.homCells_mono
/--
info: 'TopComb.homCells_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_mono

#check TopComb.homCells_of_forall_not
/--
info: 'TopComb.homCells_of_forall_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_of_forall_not

#check TopComb.homCells_of_forall
/--
info: 'TopComb.homCells_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_of_forall

#check TopComb.homCells_symmGen
/--
info: 'TopComb.homCells_symmGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_symmGen

#check TopComb.vertices_homCells
/--
info: 'TopComb.vertices_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertices_homCells

#check TopComb.vertexCell_mem_homCells
/--
info: 'TopComb.vertexCell_mem_homCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCell_mem_homCells

#check TopComb.homCells_le_morphismComplex
/--
info: 'TopComb.homCells_le_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_le_morphismComplex

#check TopComb.mem_homCells_iff_forall_section
/--
info: 'TopComb.mem_homCells_iff_forall_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homCells_iff_forall_section

#check TopComb.homCells_eq_morphismComplex
/--
info: 'TopComb.homCells_eq_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_eq_morphismComplex

#check TopComb.homCells_loopRel_ne_morphismComplex
/--
info: 'TopComb.homCells_loopRel_ne_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_loopRel_ne_morphismComplex

#check TopComb.HomCell.ofHom_injective
/--
info: 'TopComb.HomCell.ofHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.ofHom_injective

#check TopComb.HomCell.ofHom_le_iff
/--
info: 'TopComb.HomCell.ofHom_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.ofHom_le_iff

#check TopComb.HomCell.exists_ofHom_le
/--
info: 'TopComb.HomCell.exists_ofHom_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.exists_ofHom_le

#check TopComb.HomCell.isMin_iff
/--
info: 'TopComb.HomCell.isMin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.isMin_iff

#check TopComb.HomCell.homEquiv
/--
info: 'TopComb.HomCell.homEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.homEquiv

#check TopComb.HomCell.nonempty_iff
/--
info: 'TopComb.HomCell.nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.nonempty_iff

#check TopComb.HomCell.disjoint_of_rel
/--
info: 'TopComb.HomCell.disjoint_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.disjoint_of_rel

#check TopComb.HomCell.comap_id
/--
info: 'TopComb.HomCell.comap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comap_id

#check TopComb.HomCell.comap_comp
/--
info: 'TopComb.HomCell.comap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comap_comp

#check TopComb.HomCell.map_id
/--
info: 'TopComb.HomCell.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.map_id

#check TopComb.HomCell.map_comp
/--
info: 'TopComb.HomCell.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.map_comp

#check TopComb.HomCell.map_comap
/--
info: 'TopComb.HomCell.map_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.map_comap

#check TopComb.HomCell.comap_ofHom
/--
info: 'TopComb.HomCell.comap_ofHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comap_ofHom

#check TopComb.HomCell.map_ofHom
/--
info: 'TopComb.HomCell.map_ofHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.map_ofHom

#check TopComb.HomCell.congr
/--
info: 'TopComb.HomCell.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.congr

#check TopComb.HomCell.dim_map
/--
info: 'TopComb.HomCell.dim_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_map

#check TopComb.HomCell.loopRelIso
/--
info: 'TopComb.HomCell.loopRelIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.loopRelIso

#check TopComb.mem_bipCells_iff_prod
/--
info: 'TopComb.mem_bipCells_iff_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_bipCells_iff_prod

#check TopComb.mem_bipCells_iff_subset
/--
info: 'TopComb.mem_bipCells_iff_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_bipCells_iff_subset

#check TopComb.rel_self_of_mem_bipCells
/--
info: 'TopComb.rel_self_of_mem_bipCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rel_self_of_mem_bipCells

#check TopComb.bipFlip
/--
info: 'TopComb.bipFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bipFlip

#check TopComb.not_bipFlip_le
/--
info: 'TopComb.not_bipFlip_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_bipFlip_le

#check TopComb.symmGen_arrowRel
/--
info: 'TopComb.symmGen_arrowRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmGen_arrowRel

#check TopComb.homCells_edge
/--
info: 'TopComb.homCells_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCells_edge

#check TopComb.HomCell.arrowIso
/--
info: 'TopComb.HomCell.arrowIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.arrowIso

#check TopComb.HomCell.edgeIso
/--
info: 'TopComb.HomCell.edgeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.edgeIso

#check TopComb.HomCell.edgeFlip
/--
info: 'TopComb.HomCell.edgeFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.edgeFlip

#check TopComb.HomCell.edgeIso_swap
/--
info: 'TopComb.HomCell.edgeIso_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.edgeIso_swap

#check TopComb.HomCell.edgeIso_map
/--
info: 'TopComb.HomCell.edgeIso_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.edgeIso_map

#check TopComb.mem_relNeighborhoodPre_iff_upperPolar
/--
info: 'TopComb.mem_relNeighborhoodPre_iff_upperPolar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_relNeighborhoodPre_iff_upperPolar

#check TopComb.relNeighborhoodPre_adj
/--
info: 'TopComb.relNeighborhoodPre_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relNeighborhoodPre_adj

#check TopComb.singleton_mem_relNeighborhoodPre
/--
info: 'TopComb.singleton_mem_relNeighborhoodPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_mem_relNeighborhoodPre

#check TopComb.relNeighborhoodPre_mono
/--
info: 'TopComb.relNeighborhoodPre_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relNeighborhoodPre_mono

#check TopComb.neighborhoodMap
/--
info: 'TopComb.neighborhoodMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neighborhoodMap

#check TopComb.bipFst
/--
info: 'TopComb.bipFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bipFst

#check TopComb.bipSnd
/--
info: 'TopComb.bipSnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bipSnd

#check TopComb.bipFst_surjective
/--
info: 'TopComb.bipFst_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bipFst_surjective

#check TopComb.bipSnd_surjective
/--
info: 'TopComb.bipSnd_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bipSnd_surjective

#check TopComb.HomComplex.HomSp.mem_closedCell_iff
/--
info: 'TopComb.HomComplex.HomSp.mem_closedCell_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mem_closedCell_iff

#check TopComb.HomComplex.HomSp.mem_closedCell_cell
/--
info: 'TopComb.HomComplex.HomSp.mem_closedCell_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mem_closedCell_cell

#check TopComb.HomComplex.HomSp.isClosed_closedCell
/--
info: 'TopComb.HomComplex.HomSp.isClosed_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isClosed_closedCell

#check TopComb.HomComplex.HomSp.cell_comap
/--
info: 'TopComb.HomComplex.HomSp.cell_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_comap

#check TopComb.HomComplex.HomSp.cell_map
/--
info: 'TopComb.HomComplex.HomSp.cell_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_map

#check TopComb.HomComplex.mem_homRelSet_iff_exists_cell
/--
info: 'TopComb.HomComplex.mem_homRelSet_iff_exists_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_homRelSet_iff_exists_cell

#check TopComb.HomComplex.HomSp.cell_surjective
/--
info: 'TopComb.HomComplex.HomSp.cell_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_surjective

#check TopComb.HomComplex.exists_mem_bipCells_iff
/--
info: 'TopComb.HomComplex.exists_mem_bipCells_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_mem_bipCells_iff

#check TopComb.mem_homCells_complete
/--
info: 'TopComb.mem_homCells_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homCells_complete

#check TopComb.discreteConfiguration_eq_inf
/--
info: 'TopComb.discreteConfiguration_eq_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteConfiguration_eq_inf

#check TopComb.discreteConfiguration_eq_omegaComplex
/--
info: 'TopComb.discreteConfiguration_eq_omegaComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteConfiguration_eq_omegaComplex

#check TopComb.omegaComplex_top
/--
info: 'TopComb.omegaComplex_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omegaComplex_top

#check TopComb.discreteConfiguration_top
/--
info: 'TopComb.discreteConfiguration_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteConfiguration_top

#check TopComb.configurationCells_eq_omegaCells
/--
info: 'TopComb.configurationCells_eq_omegaCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.configurationCells_eq_omegaCells

#check TopComb.omegaComplexIso
/--
info: 'TopComb.omegaComplexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omegaComplexIso

#check TopComb.mem_nonDegenerateVertices
/--
info: 'TopComb.mem_nonDegenerateVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_nonDegenerateVertices

#check TopComb.mem_nonDegenerateVertices_iff_mem_subcomplex
/--
info: 'TopComb.mem_nonDegenerateVertices_iff_mem_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_nonDegenerateVertices_iff_mem_subcomplex

#check TopComb.disjoint_nonDegenerateVertices_iff
/--
info: 'TopComb.disjoint_nonDegenerateVertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disjoint_nonDegenerateVertices_iff

#check TopComb.hammingGraph_adj
/--
info: 'TopComb.hammingGraph_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hammingGraph_adj

#check TopComb.hammingGraph_adj_update
/--
info: 'TopComb.hammingGraph_adj_update' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hammingGraph_adj_update

#check TopComb.hammingGraphCongr
/--
info: 'TopComb.hammingGraphCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hammingGraphCongr

#check TopComb.mem_range_hammingGraph_embedding_iff
/--
info: 'TopComb.mem_range_hammingGraph_embedding_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_hammingGraph_embedding_iff

#check TopComb.isProductCell_of_iso
/--
info: 'TopComb.isProductCell_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProductCell_of_iso

#check TopComb.IsProductCell.nonempty
/--
info: 'TopComb.IsProductCell.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductCell.nonempty

#check TopComb.isProductCell_singleton
/--
info: 'TopComb.isProductCell_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProductCell_singleton

#check TopComb.isProductCell_pair_iff
/--
info: 'TopComb.isProductCell_pair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProductCell_pair_iff

#check TopComb.inducedBoxIso
/--
info: 'TopComb.inducedBoxIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedBoxIso

#check TopComb.IsProductCell.facesIso
/--
info: 'TopComb.IsProductCell.facesIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductCell.facesIso

#check TopComb.IsProductCell.mem_facesIso
/--
info: 'TopComb.IsProductCell.mem_facesIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductCell.mem_facesIso

#check TopComb.ProductComplex.skeleton_adj
/--
info: 'TopComb.ProductComplex.skeleton_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.skeleton_adj

#check TopComb.skeleton_morphismComplex_adj
/--
info: 'TopComb.skeleton_morphismComplex_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeleton_morphismComplex_adj

#check TopComb.ProductComplex.skeletonCellIso
/--
info: 'TopComb.ProductComplex.skeletonCellIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.skeletonCellIso

#check TopComb.ProductComplex.toProductFlag
/--
info: 'TopComb.ProductComplex.toProductFlag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toProductFlag

#check TopComb.morphismComplexIso
/--
info: 'TopComb.morphismComplexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.morphismComplexIso

#check TopComb.categoricalProduct_top
/--
info: 'TopComb.categoricalProduct_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoricalProduct_top

#check TopComb.existsUnique_simplicialMap_prod
/--
info: 'TopComb.existsUnique_simplicialMap_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_simplicialMap_prod

#check TopComb.SimplicialComplexCat.Map.image_mem
/--
info: 'TopComb.SimplicialComplexCat.Map.image_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.Map.image_mem

#check TopComb.SimplicialComplexCat.image_mem
/--
info: 'TopComb.SimplicialComplexCat.image_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.image_mem

#check TopComb.SimplicialComplexCat.vertexMap_ofMap
/--
info: 'TopComb.SimplicialComplexCat.vertexMap_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.vertexMap_ofMap

#check TopComb.SimplicialComplexCat.vertexMap_id
/--
info: 'TopComb.SimplicialComplexCat.vertexMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.vertexMap_id

#check TopComb.SimplicialComplexCat.vertexMap_comp
/--
info: 'TopComb.SimplicialComplexCat.vertexMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.vertexMap_comp

#check TopComb.SimplicialComplexCat.hom_ext
/--
info: 'TopComb.SimplicialComplexCat.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.hom_ext

#check TopComb.SimplicialComplexCat.nonempty_iso_iff
/--
info: 'TopComb.SimplicialComplexCat.nonempty_iso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.nonempty_iso_iff

#check TopComb.SimplicialComplexCat.isTerminalPoint
/--
info: 'TopComb.SimplicialComplexCat.isTerminalPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.isTerminalPoint

#check TopComb.SimplicialComplexCat.isInitialEmpty
/--
info: 'TopComb.SimplicialComplexCat.isInitialEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.isInitialEmpty

#check TopComb.SimplicialComplexCat.isLimitProd
/--
info: 'TopComb.SimplicialComplexCat.isLimitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.isLimitProd
