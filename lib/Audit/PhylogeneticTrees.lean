module

import TopComb.Combinatorics.LabeledTrees
import TopComb.Combinatorics.LaminarTrees
import TopComb.Combinatorics.TreeContraction
import TopComb.Examples.PhylogeneticTrees

/-!
# Axiom audit: trees with labelled leaves and the complex of phylogenetic trees

The statements of the results on trees with labelled leaves and the complex of phylogenetic trees,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.IsAncestor
/--
info: 'TopComb.IsAncestor' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor

#check TopComb.IsAncestor.iff_of_adj
/--
info: 'TopComb.IsAncestor.iff_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.iff_of_adj

#check TopComb.IsAncestor.or_of_adj
/--
info: 'TopComb.IsAncestor.or_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.or_of_adj

#check TopComb.IsAncestor.induction
/--
info: 'TopComb.IsAncestor.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.induction

#check TopComb.IsAncestor.total
/--
info: 'TopComb.IsAncestor.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.total

#check TopComb.IsAncestor.exists_child
/--
info: 'TopComb.IsAncestor.exists_child' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.exists_child

#check TopComb.IsAncestor.eq_or_eq_of_adj
/--
info: 'TopComb.IsAncestor.eq_or_eq_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.eq_or_eq_of_adj

#check TopComb.IsAncestor.adj_iff
/--
info: 'TopComb.IsAncestor.adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.adj_iff

#check TopComb.IsAncestor.eq_of_adj
/--
info: 'TopComb.IsAncestor.eq_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.eq_of_adj

#check TopComb.IsAncestor.map_iff
/--
info: 'TopComb.IsAncestor.map_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAncestor.map_iff

#check TopComb.LabeledTree
/--
info: 'TopComb.LabeledTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree

#check TopComb.LabeledTree.root
/--
info: 'TopComb.LabeledTree.root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.root

#check TopComb.LabeledTree.IsIsomorphic
/--
info: 'TopComb.LabeledTree.IsIsomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsIsomorphic

#check TopComb.LabeledTree.Anc
/--
info: 'TopComb.LabeledTree.Anc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.Anc

#check TopComb.LabeledTree.eq_leaf_of_anc
/--
info: 'TopComb.LabeledTree.eq_leaf_of_anc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.eq_leaf_of_anc

#check TopComb.LabeledTree.exists_two_children
/--
info: 'TopComb.LabeledTree.exists_two_children' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_two_children

#check TopComb.LabeledTree.exists_anc_leaf
/--
info: 'TopComb.LabeledTree.exists_anc_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_anc_leaf

#check TopComb.LabeledTree.cluster
/--
info: 'TopComb.LabeledTree.cluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster

#check TopComb.LabeledTree.cluster_leaf
/--
info: 'TopComb.LabeledTree.cluster_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_leaf

#check TopComb.LabeledTree.cluster_ssubset_of_adj
/--
info: 'TopComb.LabeledTree.cluster_ssubset_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_ssubset_of_adj

#check TopComb.LabeledTree.cluster_subset_cluster_iff
/--
info: 'TopComb.LabeledTree.cluster_subset_cluster_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_subset_cluster_iff

#check TopComb.LabeledTree.cluster_injective
/--
info: 'TopComb.LabeledTree.cluster_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_injective

#check TopComb.LabeledTree.cluster_nestedOrDisjoint
/--
info: 'TopComb.LabeledTree.cluster_nestedOrDisjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_nestedOrDisjoint

#check TopComb.LabeledTree.adj_iff_cluster
/--
info: 'TopComb.LabeledTree.adj_iff_cluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.adj_iff_cluster

#check TopComb.LabeledTree.cluster_eq_of_iso
/--
info: 'TopComb.LabeledTree.cluster_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_eq_of_iso

#check TopComb.LabeledTree.isIsomorphic_iff
/--
info: 'TopComb.LabeledTree.isIsomorphic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.isIsomorphic_iff

#check TopComb.exists_walk_hasse
/--
info: 'TopComb.exists_walk_hasse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_walk_hasse

#check TopComb.isAncestor_hasse_iff
/--
info: 'TopComb.isAncestor_hasse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAncestor_hasse_iff

#check TopComb.isTree_hasse
/--
info: 'TopComb.isTree_hasse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTree_hasse

#check TopComb.IsLaminarFamily
/--
info: 'TopComb.IsLaminarFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily

#check TopComb.IsLaminarFamily.mono
/--
info: 'TopComb.IsLaminarFamily.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.mono

#check TopComb.allClusters
/--
info: 'TopComb.allClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.allClusters

#check TopComb.LabeledTree.internalClusters
/--
info: 'TopComb.LabeledTree.internalClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.internalClusters

#check TopComb.LabeledTree.isLaminarFamily_internalClusters
/--
info: 'TopComb.LabeledTree.isLaminarFamily_internalClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.isLaminarFamily_internalClusters

#check TopComb.LabeledTree.cluster_eq_erase_of_adj_root
/--
info: 'TopComb.LabeledTree.cluster_eq_erase_of_adj_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_eq_erase_of_adj_root

#check TopComb.LabeledTree.range_cluster
/--
info: 'TopComb.LabeledTree.range_cluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.range_cluster

#check TopComb.LabeledTree.isIsomorphic_iff_internalClusters
/--
info: 'TopComb.LabeledTree.isIsomorphic_iff_internalClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.isIsomorphic_iff_internalClusters

#check TopComb.singletonCluster
/--
info: 'TopComb.singletonCluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singletonCluster

#check TopComb.eraseCluster
/--
info: 'TopComb.eraseCluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eraseCluster

#check TopComb.IsLaminarFamily.nestedOrDisjoint_allClusters
/--
info: 'TopComb.IsLaminarFamily.nestedOrDisjoint_allClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.nestedOrDisjoint_allClusters

#check TopComb.IsLaminarFamily.chain_allClusters
/--
info: 'TopComb.IsLaminarFamily.chain_allClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.chain_allClusters

#check TopComb.IsLaminarFamily.leafCluster
/--
info: 'TopComb.IsLaminarFamily.leafCluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.leafCluster

#check TopComb.IsLaminarFamily.two_lt_ncard_neighborSet
/--
info: 'TopComb.IsLaminarFamily.two_lt_ncard_neighborSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.two_lt_ncard_neighborSet

#check TopComb.IsLaminarFamily.ncard_neighborSet_leafCluster
/--
info: 'TopComb.IsLaminarFamily.ncard_neighborSet_leafCluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.ncard_neighborSet_leafCluster

#check TopComb.IsLaminarFamily.toLabeledTree
/--
info: 'TopComb.IsLaminarFamily.toLabeledTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.toLabeledTree

#check TopComb.IsLaminarFamily.cluster_toLabeledTree
/--
info: 'TopComb.IsLaminarFamily.cluster_toLabeledTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.cluster_toLabeledTree

#check TopComb.IsLaminarFamily.internalClusters_toLabeledTree
/--
info: 'TopComb.IsLaminarFamily.internalClusters_toLabeledTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminarFamily.internalClusters_toLabeledTree

#check TopComb.treeSetoid
/--
info: 'TopComb.treeSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.treeSetoid

#check TopComb.isomorphismClassEquiv
/--
info: 'TopComb.isomorphismClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isomorphismClassEquiv

#check TopComb.LabeledTree.internalEdges
/--
info: 'TopComb.LabeledTree.internalEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.internalEdges

#check TopComb.LabeledTree.two_le_card_cluster
/--
info: 'TopComb.LabeledTree.two_le_card_cluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.two_le_card_cluster

#check TopComb.LabeledTree.cluster_mem_internalClusters
/--
info: 'TopComb.LabeledTree.cluster_mem_internalClusters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.cluster_mem_internalClusters

#check TopComb.LabeledTree.exists_internalEdge
/--
info: 'TopComb.LabeledTree.exists_internalEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_internalEdge

#check TopComb.LabeledTree.exists_equiv_internalEdges
/--
info: 'TopComb.LabeledTree.exists_equiv_internalEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_equiv_internalEdges

#check TopComb.LabeledTree.ncard_compl_range_leaf_add_one_le
/--
info: 'TopComb.LabeledTree.ncard_compl_range_leaf_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.ncard_compl_range_leaf_add_one_le

#check TopComb.LabeledTree.ncard_internalEdges_le
/--
info: 'TopComb.LabeledTree.ncard_internalEdges_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.ncard_internalEdges_le

#check TopComb.LabeledTree.exists_ncard_internalEdges_eq
/--
info: 'TopComb.LabeledTree.exists_ncard_internalEdges_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_ncard_internalEdges_eq

#check TopComb.LabeledTree.IsContraction
/--
info: 'TopComb.LabeledTree.IsContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsContraction

#check TopComb.LabeledTree.IsContraction.exists_iso
/--
info: 'TopComb.LabeledTree.IsContraction.exists_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsContraction.exists_iso

#check TopComb.LabeledTree.mem_allClusters_sdiff_iff
/--
info: 'TopComb.LabeledTree.mem_allClusters_sdiff_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.mem_allClusters_sdiff_iff

#check TopComb.LabeledTree.exists_isContraction
/--
info: 'TopComb.LabeledTree.exists_isContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.exists_isContraction

#check TopComb.LabeledTree.IsContraction.cluster_eq
/--
info: 'TopComb.LabeledTree.IsContraction.cluster_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsContraction.cluster_eq

#check TopComb.LabeledTree.IsContraction.internalClusters_eq
/--
info: 'TopComb.LabeledTree.IsContraction.internalClusters_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsContraction.internalClusters_eq

#check TopComb.LabeledTree.IsContraction.map_internalEdge
/--
info: 'TopComb.LabeledTree.IsContraction.map_internalEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.IsContraction.map_internalEdge

#check TopComb.InternalCluster
/--
info: 'TopComb.InternalCluster' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InternalCluster

#check TopComb.IsLaminar
/--
info: 'TopComb.IsLaminar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLaminar

#check TopComb.phylogeneticSpace
/--
info: 'TopComb.phylogeneticSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phylogeneticSpace

#check TopComb.zero_mem_phylogeneticSpace
/--
info: 'TopComb.zero_mem_phylogeneticSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_mem_phylogeneticSpace

#check TopComb.LabeledTree.internalEdgeEquiv
/--
info: 'TopComb.LabeledTree.internalEdgeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.internalEdgeEquiv

#check TopComb.LabeledTree.treePoint
/--
info: 'TopComb.LabeledTree.treePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.treePoint

#check TopComb.LabeledTree.treePoint_internalEdgeEquiv
/--
info: 'TopComb.LabeledTree.treePoint_internalEdgeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.treePoint_internalEdgeEquiv

#check TopComb.LabeledTree.treePoint_ne_zero_iff
/--
info: 'TopComb.LabeledTree.treePoint_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.treePoint_ne_zero_iff

#check TopComb.LabeledTree.map_mem_internalEdges
/--
info: 'TopComb.LabeledTree.map_mem_internalEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.map_mem_internalEdges

#check TopComb.LabeledTree.treePoint_eq_iff
/--
info: 'TopComb.LabeledTree.treePoint_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.treePoint_eq_iff

#check TopComb.LabeledTree.treePoint_eq_of_isContraction
/--
info: 'TopComb.LabeledTree.treePoint_eq_of_isContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabeledTree.treePoint_eq_of_isContraction

#check TopComb.treeCube
/--
info: 'TopComb.treeCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.treeCube

#check TopComb.iUnion_treeCube
/--
info: 'TopComb.iUnion_treeCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iUnion_treeCube

#check TopComb.treeCube_inter
/--
info: 'TopComb.treeCube_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.treeCube_inter

#check TopComb.isCompact_phylogeneticSpace
/--
info: 'TopComb.isCompact_phylogeneticSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompact_phylogeneticSpace

#check TopComb.treeCubeHomeomorph
/--
info: 'TopComb.treeCubeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.treeCubeHomeomorph

#check TopComb.treeCubeHomeomorphUnitCube
/--
info: 'TopComb.treeCubeHomeomorphUnitCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.treeCubeHomeomorphUnitCube

#check TopComb.openCube
/--
info: 'TopComb.openCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openCube

#check TopComb.existsUnique_mem_openCube
/--
info: 'TopComb.existsUnique_mem_openCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_mem_openCube

#check TopComb.openCubeHomeomorph
/--
info: 'TopComb.openCubeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openCubeHomeomorph

#check TopComb.range_treePoint
/--
info: 'TopComb.range_treePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_treePoint

#check TopComb.exists_treePoint_eq
/--
info: 'TopComb.exists_treePoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_treePoint_eq

#check TopComb.compatibilityGraph
/--
info: 'TopComb.compatibilityGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compatibilityGraph

#check TopComb.originLink
/--
info: 'TopComb.originLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originLink

#check TopComb.card_le_of_mem_originLink
/--
info: 'TopComb.card_le_of_mem_originLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_mem_originLink

#check TopComb.exists_homeomorph_originLink
/--
info: 'TopComb.exists_homeomorph_originLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_originLink

#check TopComb.card_internalCluster_three
/--
info: 'TopComb.card_internalCluster_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_internalCluster_three

#check TopComb.mem_phylogeneticSpace_three_iff
/--
info: 'TopComb.mem_phylogeneticSpace_three_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_phylogeneticSpace_three_iff

#check TopComb.twoElementSide
/--
info: 'TopComb.twoElementSide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoElementSide

#check TopComb.exists_iso_petersen
/--
info: 'TopComb.exists_iso_petersen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iso_petersen
