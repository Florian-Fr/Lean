module

import TopComb.Nerve.OrderComplexProduct
import TopComb.Hom.Bridge
import TopComb.Hom.Action
import TopComb.Hom.MorphismMaps
import TopComb.Hom.Coproduct
import TopComb.Hom.Composition
import TopComb.Hom.Functor

/-!
# Axiom audit for the spaces of Hom complexes and their functoriality

`Hom/Bridge.lean`: the order complex of the cells and the space of points. `Hom/Action.lean`,
`Hom/MorphismMaps.lean`, `Hom/Functor.lean`: induced maps, functor laws and actions of automorphism
groups. `Hom/Coproduct.lean`, `Hom/Composition.lean`: disjoint unions and compositions.
`Nerve/OrderComplexProduct.lean`: the order complex of a product of posets.
-/

#check TopComb.Nerve.le_of_toLinearExtension_le
/--
info: 'TopComb.Nerve.le_of_toLinearExtension_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.le_of_toLinearExtension_le

#check TopComb.Nerve.orderedProd_orderComplex
/--
info: 'TopComb.Nerve.orderedProd_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderedProd_orderComplex

#check TopComb.Nerve.orderComplexProdMap
/--
info: 'TopComb.Nerve.orderComplexProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdMap

#check TopComb.Nerve.orderComplexProdMap_fst
/--
info: 'TopComb.Nerve.orderComplexProdMap_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdMap_fst

#check TopComb.Nerve.orderComplexProdMap_snd
/--
info: 'TopComb.Nerve.orderComplexProdMap_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdMap_snd

#check TopComb.Nerve.orderComplexProdMap_bijective
/--
info: 'TopComb.Nerve.orderComplexProdMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdMap_bijective

#check TopComb.Nerve.orderComplexProdHomeomorph
/--
info: 'TopComb.Nerve.orderComplexProdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdHomeomorph

#check TopComb.isChain_support_realization
/--
info: 'TopComb.isChain_support_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isChain_support_realization

#check TopComb.support_realization_nonempty
/--
info: 'TopComb.support_realization_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_realization_nonempty

#check TopComb.exists_max_support_realization
/--
info: 'TopComb.exists_max_support_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_max_support_realization

#check TopComb.orderComplexPoint
/--
info: 'TopComb.orderComplexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplexPoint

#check TopComb.orderComplexPoint_val
/--
info: 'TopComb.orderComplexPoint_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplexPoint_val

#check TopComb.realizationMap_orderComplexMap_val
/--
info: 'TopComb.realizationMap_orderComplexMap_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationMap_orderComplexMap_val

#check TopComb.NonemptyFinset.uniform
/--
info: 'TopComb.NonemptyFinset.uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.uniform

#check TopComb.NonemptyFinset.uniform_of_mem
/--
info: 'TopComb.NonemptyFinset.uniform_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.uniform_of_mem

#check TopComb.NonemptyFinset.uniform_of_notMem
/--
info: 'TopComb.NonemptyFinset.uniform_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.uniform_of_notMem

#check TopComb.NonemptyFinset.sum_uniform
/--
info: 'TopComb.NonemptyFinset.sum_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.sum_uniform

#check TopComb.NonemptyFinset.exists_subdivision_point
/--
info: 'TopComb.NonemptyFinset.exists_subdivision_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.exists_subdivision_point

#check TopComb.NonemptyFinset.exists_sum_mul_uniform_eq
/--
info: 'TopComb.NonemptyFinset.exists_sum_mul_uniform_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.exists_sum_mul_uniform_eq

#check TopComb.NonemptyFinset.eq_of_sum_mul_uniform_eq
/--
info: 'TopComb.NonemptyFinset.eq_of_sum_mul_uniform_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.eq_of_sum_mul_uniform_eq

#check TopComb.NonemptyFinset.mixture
/--
info: 'TopComb.NonemptyFinset.mixture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.mixture

#check TopComb.NonemptyFinset.mixture_nonneg
/--
info: 'TopComb.NonemptyFinset.mixture_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.mixture_nonneg

#check TopComb.NonemptyFinset.sum_mixture
/--
info: 'TopComb.NonemptyFinset.sum_mixture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.sum_mixture

#check TopComb.NonemptyFinset.mixture_ne_zero_iff
/--
info: 'TopComb.NonemptyFinset.mixture_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.mixture_ne_zero_iff

#check TopComb.NonemptyFinset.mixture_single
/--
info: 'TopComb.NonemptyFinset.mixture_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.mixture_single

#check TopComb.NonemptyFinset.mixture_mapDomain
/--
info: 'TopComb.NonemptyFinset.mixture_mapDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.mixture_mapDomain

#check TopComb.NonemptyFinset.sum_filter_mixture
/--
info: 'TopComb.NonemptyFinset.sum_filter_mixture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.sum_filter_mixture

#check TopComb.NonemptyFinset.continuous_mixture
/--
info: 'TopComb.NonemptyFinset.continuous_mixture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyFinset.continuous_mixture

#check TopComb.ProductComplex.pointSet
/--
info: 'TopComb.ProductComplex.pointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointSet

#check TopComb.ProductComplex.mem_pointSet
/--
info: 'TopComb.ProductComplex.mem_pointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mem_pointSet

#check TopComb.ProductComplex.mixture_mem_pointSet
/--
info: 'TopComb.ProductComplex.mixture_mem_pointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mixture_mem_pointSet

#check TopComb.ProductComplex.toPointSet
/--
info: 'TopComb.ProductComplex.toPointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet

#check TopComb.ProductComplex.toPointSet_vertex
/--
info: 'TopComb.ProductComplex.toPointSet_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet_vertex

#check TopComb.ProductComplex.toPointSet_injective
/--
info: 'TopComb.ProductComplex.toPointSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet_injective

#check TopComb.ProductComplex.toPointSet_surjective
/--
info: 'TopComb.ProductComplex.toPointSet_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet_surjective

#check TopComb.ProductComplex.realizationHomeomorph
/--
info: 'TopComb.ProductComplex.realizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.realizationHomeomorph

#check TopComb.HomComplex.homRelSet_eq_pointSet
/--
info: 'TopComb.HomComplex.homRelSet_eq_pointSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homRelSet_eq_pointSet

#check TopComb.HomComplex.HomSp.ofRealization
/--
info: 'TopComb.HomComplex.HomSp.ofRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization

#check TopComb.HomComplex.HomSp.pt_ofRealization
/--
info: 'TopComb.HomComplex.HomSp.pt_ofRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_ofRealization

#check TopComb.HomComplex.HomSp.pt_ofRealization_vertex
/--
info: 'TopComb.HomComplex.HomSp.pt_ofRealization_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_ofRealization_vertex

#check TopComb.HomComplex.HomSp.realizationHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.realizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.realizationHomeomorph

#check TopComb.HomComplex.HomSp.mem_cell_ofRealization
/--
info: 'TopComb.HomComplex.HomSp.mem_cell_ofRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mem_cell_ofRealization

#check TopComb.HomComplex.HomSp.isGreatest_cell_ofRealization
/--
info: 'TopComb.HomComplex.HomSp.isGreatest_cell_ofRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isGreatest_cell_ofRealization

#check TopComb.HomComplex.HomSp.ofRealization_mem_closedCell_iff
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_mem_closedCell_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_mem_closedCell_iff

#check TopComb.HomComplex.HomSp.homotopic_of_cell_eq
/--
info: 'TopComb.HomComplex.HomSp.homotopic_of_cell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homotopic_of_cell_eq

#check TopComb.HomComplex.HomSp.ofRealization_comap
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_comap

#check TopComb.HomComplex.HomSp.ofRealization_map
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_map

#check TopComb.HomComplex.HomSp.cell_ofRealization_map
/--
info: 'TopComb.HomComplex.HomSp.cell_ofRealization_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_ofRealization_map

#check TopComb.HomComplex.HomSp.ofRealization_map_homotopic
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_map_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_map_homotopic

#check TopComb.HomComplex.HomSp.not_exists_natural_map
/--
info: 'TopComb.HomComplex.HomSp.not_exists_natural_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.not_exists_natural_map

#check TopComb.HomCell.dim_comap_le
/--
info: 'TopComb.HomCell.dim_comap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_comap_le

#check TopComb.HomCell.comap_ne_self
/--
info: 'TopComb.HomCell.comap_ne_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comap_ne_self

#check TopComb.HomCell.not_comap_le
/--
info: 'TopComb.HomCell.not_comap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.not_comap_le

#check TopComb.HomCell.aut
/--
info: 'TopComb.HomCell.aut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.aut

#check TopComb.HomCell.autLeft
/--
info: 'TopComb.HomCell.autLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.autLeft

#check TopComb.HomCell.autRight
/--
info: 'TopComb.HomCell.autRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.autRight

#check TopComb.HomComplex.HomK.push_id
/--
info: 'TopComb.HomComplex.HomK.push_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.push_id

#check TopComb.HomComplex.HomK.push_comp
/--
info: 'TopComb.HomComplex.HomK.push_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.push_comp

#check TopComb.HomComplex.HomK.push_equiv
/--
info: 'TopComb.HomComplex.HomK.push_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.push_equiv

#check TopComb.HomComplex.HomSp.map_id
/--
info: 'TopComb.HomComplex.HomSp.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map_id

#check TopComb.HomComplex.HomSp.map_comp
/--
info: 'TopComb.HomComplex.HomSp.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map_comp

#check TopComb.HomComplex.HomSp.comap_id
/--
info: 'TopComb.HomComplex.HomSp.comap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comap_id

#check TopComb.HomComplex.HomSp.comap_comp
/--
info: 'TopComb.HomComplex.HomSp.comap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comap_comp

#check TopComb.HomComplex.HomSp.map_comap
/--
info: 'TopComb.HomComplex.HomSp.map_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map_comap

#check TopComb.HomComplex.HomSp.image_map_closedCell
/--
info: 'TopComb.HomComplex.HomSp.image_map_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.image_map_closedCell

#check TopComb.HomComplex.HomSp.mapsTo_comap_closedCell
/--
info: 'TopComb.HomComplex.HomSp.mapsTo_comap_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mapsTo_comap_closedCell

#check TopComb.HomComplex.HomSp.image_comap_closedCell
/--
info: 'TopComb.HomComplex.HomSp.image_comap_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.image_comap_closedCell

#check TopComb.HomComplex.HomSp.IsPolyhedral
/--
info: 'TopComb.HomComplex.HomSp.IsPolyhedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.IsPolyhedral

#check TopComb.HomComplex.HomSp.skeleton
/--
info: 'TopComb.HomComplex.HomSp.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.skeleton

#check TopComb.HomComplex.HomSp.mem_skeleton_iff
/--
info: 'TopComb.HomComplex.HomSp.mem_skeleton_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mem_skeleton_iff

#check TopComb.HomComplex.HomSp.isClosed_skeleton
/--
info: 'TopComb.HomComplex.HomSp.isClosed_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isClosed_skeleton

#check TopComb.HomComplex.HomSp.IsCellular
/--
info: 'TopComb.HomComplex.HomSp.IsCellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.IsCellular

#check TopComb.HomComplex.HomSp.isCellular_iff
/--
info: 'TopComb.HomComplex.HomSp.isCellular_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isCellular_iff

#check TopComb.HomComplex.HomSp.pushLinear
/--
info: 'TopComb.HomComplex.HomSp.pushLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pushLinear

#check TopComb.HomComplex.HomSp.isPolyhedral_map
/--
info: 'TopComb.HomComplex.HomSp.isPolyhedral_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isPolyhedral_map

#check TopComb.HomComplex.HomSp.isCellular_map
/--
info: 'TopComb.HomComplex.HomSp.isCellular_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isCellular_map

#check TopComb.HomComplex.HomSp.isPolyhedral_comap
/--
info: 'TopComb.HomComplex.HomSp.isPolyhedral_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isPolyhedral_comap

#check TopComb.HomComplex.HomSp.isCellular_comap
/--
info: 'TopComb.HomComplex.HomSp.isCellular_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isCellular_comap

#check TopComb.HomComplex.HomSp.congr
/--
info: 'TopComb.HomComplex.HomSp.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.congr

#check TopComb.HomComplex.HomSp.pt_congr
/--
info: 'TopComb.HomComplex.HomSp.pt_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_congr

#check TopComb.HomComplex.HomSp.cell_congr
/--
info: 'TopComb.HomComplex.HomSp.cell_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_congr

#check TopComb.HomComplex.HomSp.ofRealization_congr
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_congr

#check TopComb.HomComplex.HomSp.pt_smul
/--
info: 'TopComb.HomComplex.HomSp.pt_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_smul

#check TopComb.HomComplex.HomSp.cell_smul
/--
info: 'TopComb.HomComplex.HomSp.cell_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_smul

#check TopComb.HomComplex.HomSp.ofRealization_smul
/--
info: 'TopComb.HomComplex.HomSp.ofRealization_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRealization_smul

#check TopComb.HomComplex.HomSp.aut
/--
info: 'TopComb.HomComplex.HomSp.aut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.aut

#check TopComb.HomComplex.HomSp.autLeft
/--
info: 'TopComb.HomComplex.HomSp.autLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.autLeft

#check TopComb.HomComplex.HomSp.autRight
/--
info: 'TopComb.HomComplex.HomSp.autRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.autRight

#check TopComb.HomComplex.HomSp.isPolyhedral_smul
/--
info: 'TopComb.HomComplex.HomSp.isPolyhedral_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isPolyhedral_smul

#check TopComb.HomComplex.HomSp.isCellular_smul
/--
info: 'TopComb.HomComplex.HomSp.isCellular_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isCellular_smul

#check TopComb.HomComplex.HomSp.comap_ne_self
/--
info: 'TopComb.HomComplex.HomSp.comap_ne_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comap_ne_self

#check TopComb.HomComplex.HomInvCells
/--
info: 'TopComb.HomComplex.HomInvCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells

#check TopComb.HomComplex.HomInvCells.toRealization
/--
info: 'TopComb.HomComplex.HomInvCells.toRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.toRealization

#check TopComb.HomComplex.HomInvCells.flip
/--
info: 'TopComb.HomComplex.HomInvCells.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.flip

#check TopComb.HomComplex.HomInvCells.flip_involutive
/--
info: 'TopComb.HomComplex.HomInvCells.flip_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.flip_involutive

#check TopComb.HomComplex.HomInvCells.continuous_flip
/--
info: 'TopComb.HomComplex.HomInvCells.continuous_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.continuous_flip

#check TopComb.HomComplex.HomInvCells.neg_one_smul
/--
info: 'TopComb.HomComplex.HomInvCells.neg_one_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.neg_one_smul

#check TopComb.HomComplex.HomInvCells.ofRealization_flip
/--
info: 'TopComb.HomComplex.HomInvCells.ofRealization_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.ofRealization_flip

#check TopComb.HomComplex.HomInvCells.toHomInv
/--
info: 'TopComb.HomComplex.HomInvCells.toHomInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.toHomInv

#check TopComb.HomComplex.HomInvCells.ofHomInv
/--
info: 'TopComb.HomComplex.HomInvCells.ofHomInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.ofHomInv

#check TopComb.HomComplex.HomInvCells.ofHomInv_toHomInv
/--
info: 'TopComb.HomComplex.HomInvCells.ofHomInv_toHomInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.ofHomInv_toHomInv

#check TopComb.HomComplex.HomInvCells.toHomInv_ofHomInv
/--
info: 'TopComb.HomComplex.HomInvCells.toHomInv_ofHomInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.toHomInv_ofHomInv

#check TopComb.mapCell_mem_morphismComplex
/--
info: 'TopComb.mapCell_mem_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapCell_mem_morphismComplex

#check TopComb.mapMorphismComplex
/--
info: 'TopComb.mapMorphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapMorphismComplex

#check TopComb.mapMorphismComplex_id
/--
info: 'TopComb.mapMorphismComplex_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapMorphismComplex_id

#check TopComb.mapMorphismComplex_comp
/--
info: 'TopComb.mapMorphismComplex_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapMorphismComplex_comp

#check TopComb.comapCell_mem_morphismComplex
/--
info: 'TopComb.comapCell_mem_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapCell_mem_morphismComplex

#check TopComb.comapMorphismComplex
/--
info: 'TopComb.comapMorphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapMorphismComplex

#check TopComb.comapMorphismComplex_id
/--
info: 'TopComb.comapMorphismComplex_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapMorphismComplex_id

#check TopComb.comapMorphismComplex_comp
/--
info: 'TopComb.comapMorphismComplex_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapMorphismComplex_comp

#check TopComb.comapCell_notMem_morphismComplex
/--
info: 'TopComb.comapCell_notMem_morphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapCell_notMem_morphismComplex

#check TopComb.comapMorphismComplex_ne_self
/--
info: 'TopComb.comapMorphismComplex_ne_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comapMorphismComplex_ne_self

#check TopComb.mapMorphismComplex_comap
/--
info: 'TopComb.mapMorphismComplex_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapMorphismComplex_comap

#check TopComb.congrMorphismComplex
/--
info: 'TopComb.congrMorphismComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.congrMorphismComplex

#check TopComb.ProductComplex.pointComap
/--
info: 'TopComb.ProductComplex.pointComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointComap

#check TopComb.ProductComplex.pointMap
/--
info: 'TopComb.ProductComplex.pointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointMap

#check TopComb.ProductComplex.toPointSet_comap
/--
info: 'TopComb.ProductComplex.toPointSet_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet_comap

#check TopComb.ProductComplex.toPointSet_map
/--
info: 'TopComb.ProductComplex.toPointSet_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.toPointSet_map

#check TopComb.sumInl
/--
info: 'TopComb.sumInl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sumInl

#check TopComb.sumInr
/--
info: 'TopComb.sumInr' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sumInr

#check TopComb.LoopGraph.sum
/--
info: 'TopComb.LoopGraph.sum' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.sum

#check TopComb.LoopGraph.sum_ofSimple
/--
info: 'TopComb.LoopGraph.sum_ofSimple' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopGraph.sum_ofSimple

#check TopComb.HomCell.sumIso
/--
info: 'TopComb.HomCell.sumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumIso

#check TopComb.HomCell.dim_sumIso
/--
info: 'TopComb.HomCell.dim_sumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_sumIso

#check TopComb.HomCell.exists_isLeft_eq
/--
info: 'TopComb.HomCell.exists_isLeft_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.exists_isLeft_eq

#check TopComb.HomCell.sumTargetMap
/--
info: 'TopComb.HomCell.sumTargetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetMap

#check TopComb.HomCell.sumTargetMap_le_iff
/--
info: 'TopComb.HomCell.sumTargetMap_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetMap_le_iff

#check TopComb.HomCell.sumTargetMap_surjective
/--
info: 'TopComb.HomCell.sumTargetMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetMap_surjective

#check TopComb.HomCell.sumTargetIso
/--
info: 'TopComb.HomCell.sumTargetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetIso

#check TopComb.HomCell.sumTargetIso_inl
/--
info: 'TopComb.HomCell.sumTargetIso_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetIso_inl

#check TopComb.HomCell.sumTargetIso_inr
/--
info: 'TopComb.HomCell.sumTargetIso_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sumTargetIso_inr

#check TopComb.HomComplex.HomSp.sumHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.sumHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumHomeomorph

#check TopComb.HomComplex.HomSp.cell_sumHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.cell_sumHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_sumHomeomorph

#check TopComb.HomComplex.HomSp.sumTargetMap
/--
info: 'TopComb.HomComplex.HomSp.sumTargetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetMap

#check TopComb.HomComplex.HomSp.sumTargetMap_injective
/--
info: 'TopComb.HomComplex.HomSp.sumTargetMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetMap_injective

#check TopComb.HomComplex.HomSp.sumTargetMap_surjective
/--
info: 'TopComb.HomComplex.HomSp.sumTargetMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetMap_surjective

#check TopComb.HomComplex.HomSp.sumTargetHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.sumTargetHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetHomeomorph

#check TopComb.HomComplex.HomSp.sumTargetHomeomorph_inl
/--
info: 'TopComb.HomComplex.HomSp.sumTargetHomeomorph_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetHomeomorph_inl

#check TopComb.HomComplex.HomSp.sumTargetHomeomorph_inr
/--
info: 'TopComb.HomComplex.HomSp.sumTargetHomeomorph_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sumTargetHomeomorph_inr

#check TopComb.HomCell.comp
/--
info: 'TopComb.HomCell.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comp

#check TopComb.HomCell.mem_comp
/--
info: 'TopComb.HomCell.mem_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mem_comp

#check TopComb.HomCell.comp_comp
/--
info: 'TopComb.HomCell.comp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comp_comp

#check TopComb.HomCell.comp_ofHom
/--
info: 'TopComb.HomCell.comp_ofHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.comp_ofHom

#check TopComb.HomCell.ofHom_comp
/--
info: 'TopComb.HomCell.ofHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.ofHom_comp

#check TopComb.HomComplex.HomSp.sum_mul_ne_zero_iff
/--
info: 'TopComb.HomComplex.HomSp.sum_mul_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.sum_mul_ne_zero_iff

#check TopComb.HomComplex.HomSp.comp
/--
info: 'TopComb.HomComplex.HomSp.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comp

#check TopComb.HomComplex.HomSp.pt_comp
/--
info: 'TopComb.HomComplex.HomSp.pt_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_comp

#check TopComb.HomComplex.HomSp.cell_comp
/--
info: 'TopComb.HomComplex.HomSp.cell_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_comp

#check TopComb.HomComplex.HomSp.comp_comp
/--
info: 'TopComb.HomComplex.HomSp.comp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comp_comp

#check TopComb.HomComplex.HomSp.compRealization
/--
info: 'TopComb.HomComplex.HomSp.compRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.compRealization

#check TopComb.HomComplex.HomSp.cell_ofRealization_orderComplexMap
/--
info: 'TopComb.HomComplex.HomSp.cell_ofRealization_orderComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cell_ofRealization_orderComplexMap

#check TopComb.HomComplex.HomSp.compRealization_homotopic_comp
/--
info: 'TopComb.HomComplex.HomSp.compRealization_homotopic_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.compRealization_homotopic_comp

#check TopComb.HomCell.bifunctor
/--
info: 'TopComb.HomCell.bifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.bifunctor

#check TopComb.FinLoopGraphCat
/--
info: 'TopComb.FinLoopGraphCat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinLoopGraphCat

#check TopComb.FinLoopGraphCat.of
/--
info: 'TopComb.FinLoopGraphCat.of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinLoopGraphCat.of

#check TopComb.HomComplex.HomSp.bifunctor
/--
info: 'TopComb.HomComplex.HomSp.bifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.bifunctor

#check TopComb.HomComplex.HomSp.map_injective
/--
info: 'TopComb.HomComplex.HomSp.map_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map_injective

#check TopComb.HomComplex.HomSp.range_map
/--
info: 'TopComb.HomComplex.HomSp.range_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.range_map

#check TopComb.HomComplex.HomSp.isClosedEmbedding_map
/--
info: 'TopComb.HomComplex.HomSp.isClosedEmbedding_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isClosedEmbedding_map
