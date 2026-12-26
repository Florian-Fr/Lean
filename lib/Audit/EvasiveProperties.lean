module

import TopComb.EvasiveProperties.Overview

/-! # Axiom audit of the library: evasive monotone properties

Prints the statements of `TopComb/EvasiveProperties` (unions of orbits in families that are not
evasive, monotone properties of bipartite graphs, monotone graph properties on six vertices) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/EvasiveProperties.lean`. -/

#check @TopComb.EvasiveProperties.decidedWithin_compl_iff
/--
info: 'TopComb.EvasiveProperties.decidedWithin_compl_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.decidedWithin_compl_iff

#check @TopComb.EvasiveProperties.isEvasiveProblem_compl_iff
/--
info: 'TopComb.EvasiveProperties.isEvasiveProblem_compl_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveProblem_compl_iff

#check @TopComb.EvasiveProperties.mem_orbitUnion
/--
info: 'TopComb.EvasiveProperties.mem_orbitUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.mem_orbitUnion

#check @TopComb.EvasiveProperties.orbitUnion_empty
/--
info: 'TopComb.EvasiveProperties.orbitUnion_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.orbitUnion_empty

#check @TopComb.EvasiveProperties.orbitUnion_univ
/--
info: 'TopComb.EvasiveProperties.orbitUnion_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.orbitUnion_univ

#check @TopComb.EvasiveProperties.orbitUnion_nonempty_iff
/--
info: 'TopComb.EvasiveProperties.orbitUnion_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.orbitUnion_nonempty_iff

#check @TopComb.EvasiveProperties.orbitUnion_injective
/--
info: 'TopComb.EvasiveProperties.orbitUnion_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.orbitUnion_injective

#check @TopComb.EvasiveProperties.sum_orbitUnion_eq_zero_of_collapsible
/--
info: 'TopComb.EvasiveProperties.sum_orbitUnion_eq_zero_of_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.sum_orbitUnion_eq_zero_of_collapsible

#check @TopComb.EvasiveProperties.mem_familyComplex
/--
info: 'TopComb.EvasiveProperties.mem_familyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.mem_familyComplex

#check @TopComb.EvasiveProperties.simplexFamily_familyComplex
/--
info: 'TopComb.EvasiveProperties.simplexFamily_familyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.simplexFamily_familyComplex

#check @TopComb.EvasiveProperties.isInvariant_familyComplex
/--
info: 'TopComb.EvasiveProperties.isInvariant_familyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isInvariant_familyComplex

#check @TopComb.EvasiveProperties.sum_orbitUnion_eq_zero
/--
info: 'TopComb.EvasiveProperties.sum_orbitUnion_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.sum_orbitUnion_eq_zero

#check @TopComb.EvasiveProperties.isNonevasive_link_of_isPretransitive
/--
info: 'TopComb.EvasiveProperties.isNonevasive_link_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isNonevasive_link_of_isPretransitive

#check @TopComb.EvasiveProperties.sum_orbitUnion_link_eq_zero
/--
info: 'TopComb.EvasiveProperties.sum_orbitUnion_link_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.sum_orbitUnion_link_eq_zero

#check @TopComb.EvasiveProperties.exists_perm_map_eq
/--
info: 'TopComb.EvasiveProperties.exists_perm_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.exists_perm_map_eq

#check @TopComb.EvasiveProperties.univ_mem_of_sum_eq_zero
/--
info: 'TopComb.EvasiveProperties.univ_mem_of_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.univ_mem_of_sum_eq_zero

#check @TopComb.EvasiveProperties.univ_mem_of_not_isEvasiveFamily_prod
/--
info: 'TopComb.EvasiveProperties.univ_mem_of_not_isEvasiveFamily_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.univ_mem_of_not_isEvasiveFamily_prod

#check @TopComb.EvasiveProperties.BipartiteGraph.mem_crossOracle
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.mem_crossOracle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.mem_crossOracle

#check @TopComb.EvasiveProperties.BipartiteGraph.crossOracle_ofPairs
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.crossOracle_ofPairs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.crossOracle_ofPairs

#check @TopComb.EvasiveProperties.BipartiteGraph.not_adj_inl
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.not_adj_inl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.not_adj_inl

#check @TopComb.EvasiveProperties.BipartiteGraph.not_adj_inr
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.not_adj_inr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.not_adj_inr

#check @TopComb.EvasiveProperties.BipartiteGraph.le_iff
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.le_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.le_iff

#check @TopComb.EvasiveProperties.BipartiteGraph.ofPairs_crossOracle
/--
info: 'TopComb.EvasiveProperties.BipartiteGraph.ofPairs_crossOracle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.BipartiteGraph.ofPairs_crossOracle

#check @TopComb.EvasiveProperties.isBipartiteGraphProperty_iff_perm
/--
info: 'TopComb.EvasiveProperties.isBipartiteGraphProperty_iff_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isBipartiteGraphProperty_iff_perm

#check @TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty
/--
info: 'TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty

#check @TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_iff
/--
info: 'TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_iff

#check @TopComb.EvasiveProperties.mem_of_injective
/--
info: 'TopComb.EvasiveProperties.mem_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.mem_of_injective

#check @TopComb.EvasiveProperties.colorGraph_adj
/--
info: 'TopComb.EvasiveProperties.colorGraph_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.colorGraph_adj

#check @TopComb.EvasiveProperties.colorGraph_mono
/--
info: 'TopComb.EvasiveProperties.colorGraph_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.colorGraph_mono

#check @TopComb.EvasiveProperties.colorGraph_empty
/--
info: 'TopComb.EvasiveProperties.colorGraph_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.colorGraph_empty

#check @TopComb.EvasiveProperties.colorGraph_univ
/--
info: 'TopComb.EvasiveProperties.colorGraph_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.colorGraph_univ

#check @TopComb.EvasiveProperties.colorGraph_comap
/--
info: 'TopComb.EvasiveProperties.colorGraph_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.colorGraph_comap

#check @TopComb.EvasiveProperties.edgeColor_potentialEdge
/--
info: 'TopComb.EvasiveProperties.edgeColor_potentialEdge' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.edgeColor_potentialEdge

#check @TopComb.EvasiveProperties.graphOfEdges_orbitUnion
/--
info: 'TopComb.EvasiveProperties.graphOfEdges_orbitUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.graphOfEdges_orbitUnion

#check @TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_surjective
/--
info: 'TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_surjective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_surjective

#check @TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_eq_iff
/--
info: 'TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.IsOrbitColoring.edgeColor_eq_iff

#check @TopComb.EvasiveProperties.sum_colorGraph_eq_zero
/--
info: 'TopComb.EvasiveProperties.sum_colorGraph_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.sum_colorGraph_eq_zero

#check @TopComb.EvasiveProperties.sum_colorGraph_link_eq_zero
/--
info: 'TopComb.EvasiveProperties.sum_colorGraph_link_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.sum_colorGraph_link_eq_zero

#check @TopComb.EvasiveProperties.isPGroup_ker_rightHom
/--
info: 'TopComb.EvasiveProperties.isPGroup_ker_rightHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isPGroup_ker_rightHom

#check @TopComb.EvasiveProperties.SixVertices.isOrbitColoring_wreathColor
/--
info: 'TopComb.EvasiveProperties.SixVertices.isOrbitColoring_wreathColor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.isOrbitColoring_wreathColor

#check @TopComb.EvasiveProperties.SixVertices.isOrbitColoring_cyclicColor
/--
info: 'TopComb.EvasiveProperties.SixVertices.isOrbitColoring_cyclicColor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.isOrbitColoring_cyclicColor

#check @TopComb.EvasiveProperties.SixVertices.isOrbitColoring_sumColor
/--
info: 'TopComb.EvasiveProperties.SixVertices.isOrbitColoring_sumColor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.isOrbitColoring_sumColor

#check @TopComb.EvasiveProperties.SixVertices.isOrbitColoring_edgeSumColor
/--
info: 'TopComb.EvasiveProperties.SixVertices.isOrbitColoring_edgeSumColor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.isOrbitColoring_edgeSumColor

#check @TopComb.EvasiveProperties.SixVertices.sum_finset_fin_two
/--
info: 'TopComb.EvasiveProperties.SixVertices.sum_finset_fin_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.sum_finset_fin_two

#check @TopComb.EvasiveProperties.SixVertices.sum_finset_fin_three
/--
info: 'TopComb.EvasiveProperties.SixVertices.sum_finset_fin_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.sum_finset_fin_three

#check @TopComb.EvasiveProperties.SixVertices.sum_finset_fin_four
/--
info: 'TopComb.EvasiveProperties.SixVertices.sum_finset_fin_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.sum_finset_fin_four

#check @TopComb.EvasiveProperties.SixVertices.colorGraph_mem_transferProperty_iff
/--
info: 'TopComb.EvasiveProperties.SixVertices.colorGraph_mem_transferProperty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.colorGraph_mem_transferProperty_iff

#check @TopComb.EvasiveProperties.SixVertices.sum_transfer_eq_zero
/--
info: 'TopComb.EvasiveProperties.SixVertices.sum_transfer_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.sum_transfer_eq_zero

#check @TopComb.EvasiveProperties.SixVertices.sum_transfer_link_eq_zero
/--
info: 'TopComb.EvasiveProperties.SixVertices.sum_transfer_link_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.sum_transfer_link_eq_zero

#check @TopComb.EvasiveProperties.SixVertices.isEvasiveGraphProperty_fin_six
/--
info: 'TopComb.EvasiveProperties.SixVertices.isEvasiveGraphProperty_fin_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.SixVertices.isEvasiveGraphProperty_fin_six

#check @TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_eq_six
/--
info: 'TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_eq_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_eq_six

#check @TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_le_nine
/--
info: 'TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_le_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_le_nine

#check @TopComb.EvasiveProperties.isEvasiveGraphProperty_iff_of_card_le_nine
/--
info: 'TopComb.EvasiveProperties.isEvasiveGraphProperty_iff_of_card_le_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveGraphProperty_iff_of_card_le_nine

#check @TopComb.EvasiveProperties.isEvasiveGraphProperty_cliqueFree_three
/--
info: 'TopComb.EvasiveProperties.isEvasiveGraphProperty_cliqueFree_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveGraphProperty_cliqueFree_three

#check @TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_subsingleton
/--
info: 'TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EvasiveProperties.isEvasiveBipartiteGraphProperty_subsingleton
