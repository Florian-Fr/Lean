module

import TopComb.Simplicial.SimpleHomotopy
import TopComb.Simplicial.IteratedStellar
import TopComb.Simplicial.WedgeComplex
import TopComb.Simplicial.Pullback
import TopComb.Nerve.ClosureCollapse
import TopComb.Nerve.SimpleFiber
import TopComb.Nerve.CellCollapse

/-! Collapses, simple homotopy type, stellar and barycentric subdivision, wedge and pullback of simplicial
complexes, closure operators and fibers of maps of finite posets, collapses of cells. -/

#check TopComb.collapsesTo_deletion_of_insert_mem
/--
info: 'TopComb.collapsesTo_deletion_of_insert_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_deletion_of_insert_mem

#check TopComb.collapsesTo_deletion_of_forall_subset
/--
info: 'TopComb.collapsesTo_deletion_of_forall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_deletion_of_forall_subset

#check TopComb.FormalDeformation
/--
info: 'TopComb.FormalDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation

#check TopComb.FormalDeformation.refl
/--
info: 'TopComb.FormalDeformation.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.refl

#check TopComb.FormalDeformation.symm
/--
info: 'TopComb.FormalDeformation.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.symm

#check TopComb.FormalDeformation.trans
/--
info: 'TopComb.FormalDeformation.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.trans

#check TopComb.FormalDeformation.of_collapsesTo
/--
info: 'TopComb.FormalDeformation.of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.of_collapsesTo

#check TopComb.FormalDeformation.finite_faces
/--
info: 'TopComb.FormalDeformation.finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.finite_faces

#check TopComb.FormalDeformation.map
/--
info: 'TopComb.FormalDeformation.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.map

#check TopComb.deletion_sup_coneOn_closedStar
/--
info: 'TopComb.deletion_sup_coneOn_closedStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletion_sup_coneOn_closedStar

#check TopComb.formalDeformation_stellarSubdivision
/--
info: 'TopComb.formalDeformation_stellarSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.formalDeformation_stellarSubdivision

#check TopComb.finite_faces_map
/--
info: 'TopComb.finite_faces_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_faces_map

#check TopComb.finite_vertices_of_finite_faces
/--
info: 'TopComb.finite_vertices_of_finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_vertices_of_finite_faces

#check TopComb.stellarSubdivision_singleton_eq_map
/--
info: 'TopComb.stellarSubdivision_singleton_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarSubdivision_singleton_eq_map

#check TopComb.formalDeformation_map_of_fresh
/--
info: 'TopComb.formalDeformation_map_of_fresh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.formalDeformation_map_of_fresh

#check TopComb.exists_injOn_notMem
/--
info: 'TopComb.exists_injOn_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injOn_notMem

#check TopComb.formalDeformation_map
/--
info: 'TopComb.formalDeformation_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.formalDeformation_map

#check TopComb.collapsesTo_map_of_injOn
/--
info: 'TopComb.collapsesTo_map_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_map_of_injOn

#check TopComb.nonempty_homeomorph_map
/--
info: 'TopComb.nonempty_homeomorph_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_map

#check TopComb.exists_retraction_realization_of_collapsesTo
/--
info: 'TopComb.exists_retraction_realization_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retraction_realization_of_collapsesTo

#check TopComb.nonempty_homotopyEquiv_of_collapsesTo
/--
info: 'TopComb.nonempty_homotopyEquiv_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_of_collapsesTo

#check TopComb.FormalDeformation.nonempty_homotopyEquiv
/--
info: 'TopComb.FormalDeformation.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FormalDeformation.nonempty_homotopyEquiv

#check TopComb.SameSimpleHomotopyType
/--
info: 'TopComb.SameSimpleHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType

#check TopComb.SameSimpleHomotopyType.finite_left
/--
info: 'TopComb.SameSimpleHomotopyType.finite_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.finite_left

#check TopComb.SameSimpleHomotopyType.finite_right
/--
info: 'TopComb.SameSimpleHomotopyType.finite_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.finite_right

#check TopComb.SameSimpleHomotopyType.refl
/--
info: 'TopComb.SameSimpleHomotopyType.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.refl

#check TopComb.SameSimpleHomotopyType.symm
/--
info: 'TopComb.SameSimpleHomotopyType.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.symm

#check TopComb.SameSimpleHomotopyType.trans
/--
info: 'TopComb.SameSimpleHomotopyType.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.trans

#check TopComb.SameSimpleHomotopyType.of_collapsesTo
/--
info: 'TopComb.SameSimpleHomotopyType.of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.of_collapsesTo

#check TopComb.SameSimpleHomotopyType.of_formalDeformation
/--
info: 'TopComb.SameSimpleHomotopyType.of_formalDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.of_formalDeformation

#check TopComb.SameSimpleHomotopyType.map_of_injOn
/--
info: 'TopComb.SameSimpleHomotopyType.map_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.map_of_injOn

#check TopComb.SameSimpleHomotopyType.map
/--
info: 'TopComb.SameSimpleHomotopyType.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.map

#check TopComb.SameSimpleHomotopyType.of_collapsible
/--
info: 'TopComb.SameSimpleHomotopyType.of_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.of_collapsible

#check TopComb.SameSimpleHomotopyType.nonempty_homotopyEquiv
/--
info: 'TopComb.SameSimpleHomotopyType.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSimpleHomotopyType.nonempty_homotopyEquiv

#check TopComb.sameSimpleHomotopyType_iff_formalDeformation
/--
info: 'TopComb.sameSimpleHomotopyType_iff_formalDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_iff_formalDeformation

#check TopComb.partialBarycentric
/--
info: 'TopComb.partialBarycentric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialBarycentric

#check TopComb.mem_partialBarycentric_iff
/--
info: 'TopComb.mem_partialBarycentric_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_partialBarycentric_iff

#check TopComb.singleton_inl_mem_partialBarycentric
/--
info: 'TopComb.singleton_inl_mem_partialBarycentric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_inl_mem_partialBarycentric

#check TopComb.singleton_inr_mem_partialBarycentric
/--
info: 'TopComb.singleton_inr_mem_partialBarycentric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_inr_mem_partialBarycentric

#check TopComb.partialBarycentric_empty
/--
info: 'TopComb.partialBarycentric_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialBarycentric_empty

#check TopComb.partialBarycentric_of_forall_mem
/--
info: 'TopComb.partialBarycentric_of_forall_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialBarycentric_of_forall_mem

#check TopComb.stellarSubdivision_partialBarycentric
/--
info: 'TopComb.stellarSubdivision_partialBarycentric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarSubdivision_partialBarycentric

#check TopComb.foldl_stellarSubdivision_eq_partialBarycentric
/--
info: 'TopComb.foldl_stellarSubdivision_eq_partialBarycentric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldl_stellarSubdivision_eq_partialBarycentric

#check TopComb.foldl_stellarSubdivision_eq_map_barycentricSubdivision
/--
info: 'TopComb.foldl_stellarSubdivision_eq_map_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldl_stellarSubdivision_eq_map_barycentricSubdivision

#check TopComb.stellarVertex
/--
info: 'TopComb.stellarVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarVertex

#check TopComb.stellarVertex_singleton
/--
info: 'TopComb.stellarVertex_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarVertex_singleton

#check TopComb.stellarVertex_of_forall_ne
/--
info: 'TopComb.stellarVertex_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarVertex_of_forall_ne

#check TopComb.stellarVertex_injective
/--
info: 'TopComb.stellarVertex_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarVertex_injective

#check TopComb.stellarSubdivision_singleton_self
/--
info: 'TopComb.stellarSubdivision_singleton_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stellarSubdivision_singleton_self

#check TopComb.foldl_stellarSubdivision_stellarVertex
/--
info: 'TopComb.foldl_stellarSubdivision_stellarVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldl_stellarSubdivision_stellarVertex

#check TopComb.exists_list_faces
/--
info: 'TopComb.exists_list_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_list_faces

#check TopComb.sameSimpleHomotopyType_barycentricSubdivision
/--
info: 'TopComb.sameSimpleHomotopyType_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSimpleHomotopyType_barycentricSubdivision

#check TopComb.wedgeInr
/--
info: 'TopComb.wedgeInr' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeInr

#check TopComb.wedgeInr_self
/--
info: 'TopComb.wedgeInr_self' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeInr_self

#check TopComb.wedgeInr_of_ne
/--
info: 'TopComb.wedgeInr_of_ne' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeInr_of_ne

#check TopComb.wedgeInr_eq_inl_iff
/--
info: 'TopComb.wedgeInr_eq_inl_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeInr_eq_inl_iff

#check TopComb.wedgeComplex
/--
info: 'TopComb.wedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeComplex

#check TopComb.mem_wedgeComplex_iff
/--
info: 'TopComb.mem_wedgeComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_wedgeComplex_iff

#check TopComb.singleton_inl_mem_wedgeComplex
/--
info: 'TopComb.singleton_inl_mem_wedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_inl_mem_wedgeComplex

#check TopComb.singleton_inr_mem_wedgeComplex
/--
info: 'TopComb.singleton_inr_mem_wedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_inr_mem_wedgeComplex

#check TopComb.map_inl_inf_map_wedgeInr
/--
info: 'TopComb.map_inl_inf_map_wedgeInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_inl_inf_map_wedgeInr

#check TopComb.map_wedgeComplex_comm
/--
info: 'TopComb.map_wedgeComplex_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_wedgeComplex_comm

#check TopComb.injOn_wedgeComplex_comm
/--
info: 'TopComb.injOn_wedgeComplex_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_wedgeComplex_comm

#check TopComb.isClosedEmbedding_polyInclusion
/--
info: 'TopComb.isClosedEmbedding_polyInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_polyInclusion

#check TopComb.eq_vertex_of_support_eq_singleton
/--
info: 'TopComb.eq_vertex_of_support_eq_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_vertex_of_support_eq_singleton

#check TopComb.polyVertex
/--
info: 'TopComb.polyVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polyVertex

#check TopComb.exists_isClosedEmbedding_wedgeComplex
/--
info: 'TopComb.exists_isClosedEmbedding_wedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClosedEmbedding_wedgeComplex

#check PreAbstractSimplicialComplex.le_comap_iff
/--
info: 'PreAbstractSimplicialComplex.le_comap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.le_comap_iff

#check PreAbstractSimplicialComplex.map_le_iff_le_comap
/--
info: 'PreAbstractSimplicialComplex.map_le_iff_le_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.map_le_iff_le_comap

#check PreAbstractSimplicialComplex.gc_map_comap
/--
info: 'PreAbstractSimplicialComplex.gc_map_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.gc_map_comap

#check PreAbstractSimplicialComplex.map_comap_of_surjective
/--
info: 'PreAbstractSimplicialComplex.map_comap_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.map_comap_of_surjective

#check PreAbstractSimplicialComplex.comap_map_of_injective
/--
info: 'PreAbstractSimplicialComplex.comap_map_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.comap_map_of_injective

#check TopComb.Nerve.collapsesTo_deletion_singleton_of_collapsible_link
/--
info: 'TopComb.Nerve.collapsesTo_deletion_singleton_of_collapsible_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_deletion_singleton_of_collapsible_link

#check TopComb.Nerve.finite_faces_fullSub
/--
info: 'TopComb.Nerve.finite_faces_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.finite_faces_fullSub

#check TopComb.Nerve.finite_faces_orderComplex
/--
info: 'TopComb.Nerve.finite_faces_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.finite_faces_orderComplex

#check TopComb.Nerve.collapsesTo_fullSub_diff_singleton
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_diff_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_diff_singleton

#check TopComb.Nerve.collapsible_fullSub_of_comparable
/--
info: 'TopComb.Nerve.collapsible_fullSub_of_comparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_fullSub_of_comparable

#check TopComb.Nerve.collapsesTo_fullSub_diff_singleton_of_dominated
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_diff_singleton_of_dominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_diff_singleton_of_dominated

#check TopComb.Nerve.collapsesTo_fullSub_of_exists_dominated
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_exists_dominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_exists_dominated

#check TopComb.Nerve.collapsesTo_fullSub_of_descending
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_descending' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_descending

#check TopComb.Nerve.collapsesTo_fullSub_of_ascending
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_ascending' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_ascending

#check TopComb.Nerve.collapsible_fullSub_union
/--
info: 'TopComb.Nerve.collapsible_fullSub_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_fullSub_union

#check TopComb.Nerve.sameSimpleHomotopyType_orderComplex_fullSub
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_orderComplex_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_orderComplex_fullSub

#check TopComb.Nerve.map_orderIso_orderComplex
/--
info: 'TopComb.Nerve.map_orderIso_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_orderIso_orderComplex

#check TopComb.Nerve.map_toDual_orderComplex
/--
info: 'TopComb.Nerve.map_toDual_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_toDual_orderComplex

#check TopComb.Nerve.sameSimpleHomotopyType_orderComplex_of_orderIso
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_orderComplex_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_orderComplex_of_orderIso

#check TopComb.Nerve.sameSimpleHomotopyType_orderComplex_orderDual
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_orderComplex_orderDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_orderComplex_orderDual

#check TopComb.Nerve.collapsible_orderComplex_congr
/--
info: 'TopComb.Nerve.collapsible_orderComplex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_orderComplex_congr

#check TopComb.Nerve.collapsible_orderComplex_orderDual_iff
/--
info: 'TopComb.Nerve.collapsible_orderComplex_orderDual_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_orderComplex_orderDual_iff

#check TopComb.Nerve.collapsible_fullSub_range_iff
/--
info: 'TopComb.Nerve.collapsible_fullSub_range_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_fullSub_range_iff

#check TopComb.Nerve.collapsesTo_range_of_descending
/--
info: 'TopComb.Nerve.collapsesTo_range_of_descending' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_of_descending

#check TopComb.Nerve.collapsesTo_range_of_ascending
/--
info: 'TopComb.Nerve.collapsesTo_range_of_ascending' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_of_ascending

#check TopComb.Nerve.collapsesTo_isClosed_of_closureOperator
/--
info: 'TopComb.Nerve.collapsesTo_isClosed_of_closureOperator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_isClosed_of_closureOperator

#check TopComb.Nerve.collapsesTo_range_inr
/--
info: 'TopComb.Nerve.collapsesTo_range_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_inr

#check TopComb.Nerve.collapsesTo_range_inl_union
/--
info: 'TopComb.Nerve.collapsesTo_range_inl_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_inl_union

#check TopComb.Nerve.collapsesTo_range_inl
/--
info: 'TopComb.Nerve.collapsesTo_range_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_range_inl

#check TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber

#check TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber_ge
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber_ge

#check TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_preimage
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_preimage

#check TopComb.IsFreeCellPair
/--
info: 'TopComb.IsFreeCellPair' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCellPair

#check TopComb.CellCollapsesTo
/--
info: 'TopComb.CellCollapsesTo' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellCollapsesTo

#check TopComb.isFreeCellPair_iff_forall_maximal
/--
info: 'TopComb.isFreeCellPair_iff_forall_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeCellPair_iff_forall_maximal

#check TopComb.collapsesTo_deletion_of_isFreeCellPair
/--
info: 'TopComb.collapsesTo_deletion_of_isFreeCellPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_deletion_of_isFreeCellPair

#check TopComb.isFreePair_iff_isFreeCellPair_and_card
/--
info: 'TopComb.isFreePair_iff_isFreeCellPair_and_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreePair_iff_isFreeCellPair_and_card

#check TopComb.cellCollapsesTo_faces_iff
/--
info: 'TopComb.cellCollapsesTo_faces_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCollapsesTo_faces_iff

#check TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair

#check TopComb.Nerve.collapsible_fullSub_pi_not_le
/--
info: 'TopComb.Nerve.collapsible_fullSub_pi_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_fullSub_pi_not_le

#check TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_of_orderIso
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_of_orderIso

#check TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_pi
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_pi

#check TopComb.Nerve.collapsesTo_fullSub_of_cellCollapsesTo_pi
/--
info: 'TopComb.Nerve.collapsesTo_fullSub_of_cellCollapsesTo_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_fullSub_of_cellCollapsesTo_pi

#check TopComb.Nerve.sameSimpleHomotopyType_of_cellCollapsesTo_pi
/--
info: 'TopComb.Nerve.sameSimpleHomotopyType_of_cellCollapsesTo_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sameSimpleHomotopyType_of_cellCollapsesTo_pi

/-! The theorem on products of simplices applies to functions with values in one type. -/

open TopComb TopComb.Nerve TauCeti.AbstractSimplicialComplex in
example {V W : Type*} {C D : Set (V → Finset W)} (hC : C.Finite)
    (hne : ∀ c ∈ C, ∀ v, (c v).Nonempty)
    (hlow : ∀ c ∈ C, ∀ d ≤ c, (∀ v, (d v).Nonempty) → d ∈ C) (h : CellCollapsesTo C D) :
    SameSimpleHomotopyType (orderComplex C).toPreAbstractSimplicialComplex
      (orderComplex D).toPreAbstractSimplicialComplex :=
  sameSimpleHomotopyType_of_cellCollapsesTo_pi hC hne hlow h
