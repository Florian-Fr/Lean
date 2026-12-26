module

import TopComb.GraphBraid.DiscretizedCubes
import TopComb.GraphBraid.Overview

/-! # Axiom audit of the library: braid groups of graphs

Prints the main results of the folder `TopComb.GraphBraid` (cube complexes with flag links,
asphericity of configuration spaces of graphs, graph braid groups, vertices of degree two, the
homology of tree braid groups, and two points on the two minimal nonplanar graphs), and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/GraphBraid.lean`.
-/

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.contractibleSpace_universalPoset
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.contractibleSpace_universalPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.contractibleSpace_universalPoset

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.isAspherical
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.isAspherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.isAspherical

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.subsingleton_homotopyGroup
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.subsingleton_homotopyGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.subsingleton_homotopyGroup

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_forall_smul_eq
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_forall_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_forall_smul_eq

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_homeomorph_pathComponent
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_homeomorph_pathComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_homeomorph_pathComponent

#check TopComb.Multigraph.BraidGroup
/-- info: 'TopComb.Multigraph.BraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.BraidGroup

#check TopComb.Multigraph.PureBraidGroup
/-- info: 'TopComb.Multigraph.PureBraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.PureBraidGroup

#check TopComb.Multigraph.pureToBraid
/-- info: 'TopComb.Multigraph.pureToBraid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pureToBraid

#check TopComb.Multigraph.braidPerm
/-- info: 'TopComb.Multigraph.braidPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.braidPerm

#check TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder
/-- info: 'TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder

#check TopComb.Multigraph.pureToBraid_injective
/-- info: 'TopComb.Multigraph.pureToBraid_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pureToBraid_injective

#check TopComb.Multigraph.range_pureToBraid
/-- info: 'TopComb.Multigraph.range_pureToBraid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.range_pureToBraid

#check TopComb.Multigraph.braidPerm_surjective
/-- info: 'TopComb.Multigraph.braidPerm_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.braidPerm_surjective

#check TopComb.Multigraph.nonempty_homology_iso_pureBraidGroup
/-- info: 'TopComb.Multigraph.nonempty_homology_iso_pureBraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homology_iso_pureBraidGroup

#check TopComb.Multigraph.nonempty_homology_iso_braidGroup
/-- info: 'TopComb.Multigraph.nonempty_homology_iso_braidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homology_iso_braidGroup

#check TopComb.Multigraph.exists_cubicalComplex_configuration
/-- info: 'TopComb.Multigraph.exists_cubicalComplex_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_cubicalComplex_configuration

#check TopComb.Multigraph.subsingleton_homotopyGroup_configuration
/-- info: 'TopComb.Multigraph.subsingleton_homotopyGroup_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.subsingleton_homotopyGroup_configuration

#check TopComb.Multigraph.subsingleton_homotopyGroup_unordered
/-- info: 'TopComb.Multigraph.subsingleton_homotopyGroup_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.subsingleton_homotopyGroup_unordered

#check TopComb.Multigraph.isAspherical_configuration
/-- info: 'TopComb.Multigraph.isAspherical_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isAspherical_configuration

#check TopComb.Multigraph.isAspherical_unordered
/-- info: 'TopComb.Multigraph.isAspherical_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isAspherical_unordered

#check TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder
/-- info: 'TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder

#check TopComb.Multigraph.pathConnectedSpace_unorderedPoints
/-- info: 'TopComb.Multigraph.pathConnectedSpace_unorderedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pathConnectedSpace_unorderedPoints

#check TopComb.Multigraph.pathConnectedSpace_orderedPoints
/-- info: 'TopComb.Multigraph.pathConnectedSpace_orderedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.pathConnectedSpace_orderedPoints

#check TopComb.Multigraph.braidPerm_surjective_of_degree
/-- info: 'TopComb.Multigraph.braidPerm_surjective_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.braidPerm_surjective_of_degree

#check TopComb.CubeComplexes.CubicalComplex.covering
/-- info: 'TopComb.CubeComplexes.CubicalComplex.covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.covering

#check TopComb.CubeComplexes.CubicalComplex.coveringCellEquiv
/-- info: 'TopComb.CubeComplexes.CubicalComplex.coveringCellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.coveringCellEquiv

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.covering
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.covering

#check TopComb.isPosetCovering_universalPoset
/-- info: 'TopComb.isPosetCovering_universalPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPosetCovering_universalPoset

#check TopComb.Multigraph.congrHomeomorph
/-- info: 'TopComb.Multigraph.congrHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.congrHomeomorph

#check TopComb.Multigraph.removeVertex
/-- info: 'TopComb.Multigraph.removeVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.removeVertex

#check TopComb.Multigraph.nonempty_homeomorph_removeVertex
/-- info: 'TopComb.Multigraph.nonempty_homeomorph_removeVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homeomorph_removeVertex

#check TopComb.Multigraph.exists_homeomorph_degree_ne_two
/-- info: 'TopComb.Multigraph.exists_homeomorph_degree_ne_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homeomorph_degree_ne_two

#check TopComb.Multigraph.isZero_singularHomology_configuration_of_degree
/-- info: 'TopComb.Multigraph.isZero_singularHomology_configuration_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_singularHomology_configuration_of_degree

#check TopComb.Multigraph.DiscreteCell
/-- info: 'TopComb.Multigraph.DiscreteCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.DiscreteCell

#check TopComb.Multigraph.discreteComplex
/-- info: 'TopComb.Multigraph.discreteComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discreteComplex

#check TopComb.Multigraph.discreteCellEquiv
/-- info: 'TopComb.Multigraph.discreteCellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discreteCellEquiv

#check TopComb.Multigraph.hasFlagLinks_discreteComplex
/-- info: 'TopComb.Multigraph.hasFlagLinks_discreteComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasFlagLinks_discreteComplex

#check TopComb.Multigraph.nonempty_homotopyEquiv_discreteComplex
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_discreteComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_discreteComplex

#check TopComb.Multigraph.subsingleton_homotopyGroup_discretized
/-- info: 'TopComb.Multigraph.subsingleton_homotopyGroup_discretized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.subsingleton_homotopyGroup_discretized

#check TopComb.Multigraph.discretized_eq_one_of_isOfFinOrder
/-- info: 'TopComb.Multigraph.discretized_eq_one_of_isOfFinOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discretized_eq_one_of_isOfFinOrder

#check TopComb.Multigraph.Occupancy.total
/-- info: 'TopComb.Multigraph.Occupancy.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.Occupancy.total

#check TopComb.Multigraph.occupancyOrbitIso
/-- info: 'TopComb.Multigraph.occupancyOrbitIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.occupancyOrbitIso

#check TopComb.Multigraph.nonempty_homotopyEquiv_unordered_occupancy
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_unordered_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_unordered_occupancy

#check TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow
/-- info: 'TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow

#check TopComb.nonempty_fundamentalGroup_sphereBouquet_mulEquiv
/-- info: 'TopComb.nonempty_fundamentalGroup_sphereBouquet_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fundamentalGroup_sphereBouquet_mulEquiv

#check TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_unordered
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_unordered

#check TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered
/-- info: 'TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered

#check TopComb.Multigraph.exists_braidGroup_mulEquiv_freeGroup
/-- info: 'TopComb.Multigraph.exists_braidGroup_mulEquiv_freeGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_braidGroup_mulEquiv_freeGroup

#check TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup
/-- info: 'TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup

#check TopComb.Multigraph.nonempty_homotopyEquiv_unordered_star
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_unordered_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_unordered_star

#check TopComb.Multigraph.nonempty_braidGroup_star_mulEquiv
/-- info: 'TopComb.Multigraph.nonempty_braidGroup_star_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_braidGroup_star_mulEquiv

#check TopComb.orderHomology
/-- info: 'TopComb.orderHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomology

#check TopComb.orderHomologyMap
/-- info: 'TopComb.orderHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomologyMap

#check TopComb.orderHomologyPiEquiv
/-- info: 'TopComb.orderHomologyPiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomologyPiEquiv

#check TopComb.orderHomologyMap_eq_of_le
/-- info: 'TopComb.orderHomologyMap_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomologyMap_eq_of_le

#check TopComb.orderHomology_mayerVietoris
/-- info: 'TopComb.orderHomology_mayerVietoris' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomology_mayerVietoris

#check TopComb.orderHomology_zero_eq_add
/-- info: 'TopComb.orderHomology_zero_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderHomology_zero_eq_add

#check TopComb.Multigraph.isZero_singularHomology_unordered_of_degree
/-- info: 'TopComb.Multigraph.isZero_singularHomology_unordered_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_singularHomology_unordered_of_degree

#check TopComb.Multigraph.braidPoincareSeries_of_tree
/-- info: 'TopComb.Multigraph.braidPoincareSeries_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.braidPoincareSeries_of_tree

#check TopComb.Multigraph.discreteComplex_completeFive
/-- info: 'TopComb.Multigraph.discreteComplex_completeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discreteComplex_completeFive

#check TopComb.Multigraph.discreteComplex_completeBipartiteThree
/-- info: 'TopComb.Multigraph.discreteComplex_completeBipartiteThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.discreteComplex_completeBipartiteThree

#check TopComb.Multigraph.finrank_homology_two_points_of_tree
/-- info: 'TopComb.Multigraph.finrank_homology_two_points_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_homology_two_points_of_tree

#check TopComb.Multigraph.finrank_homology_four_points_treeH
/-- info: 'TopComb.Multigraph.finrank_homology_four_points_treeH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_homology_four_points_treeH

#check TopComb.Multigraph.patternComplex
/-- info: 'TopComb.Multigraph.patternComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.patternComplex

#check TopComb.Multigraph.patternCellEquiv
/-- info: 'TopComb.Multigraph.patternCellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.patternCellEquiv

#check TopComb.Multigraph.hasFlagLinks_patternComplex
/-- info: 'TopComb.Multigraph.hasFlagLinks_patternComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasFlagLinks_patternComplex

#check TopComb.exists_homeomorph_pathComponent
/-- info: 'TopComb.exists_homeomorph_pathComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_pathComponent

#check TopComb.subsingleton_homotopyGroup_pathComponent_iff
/-- info: 'TopComb.subsingleton_homotopyGroup_pathComponent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_pathComponent_iff

#check TopComb.exists_isPosetCovering_lift
/-- info: 'TopComb.exists_isPosetCovering_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPosetCovering_lift

#check TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder_quotient
/-- info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder_quotient

#check TopComb.fundamentalFunctor
/-- info: 'TopComb.fundamentalFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalFunctor

#check TopComb.UniversalPoset
/-- info: 'TopComb.UniversalPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalPoset

#check TopComb.isQuotientCoveringMap_universalPoset
/-- info: 'TopComb.isQuotientCoveringMap_universalPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_universalPoset

#check TopComb.simplyConnectedSpace_universalPoset
/-- info: 'TopComb.simplyConnectedSpace_universalPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_universalPoset

#check TopComb.Multigraph.subdivideHomeomorph
/-- info: 'TopComb.Multigraph.subdivideHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.subdivideHomeomorph

#check TopComb.Multigraph.degree_subdivide_inl
/-- info: 'TopComb.Multigraph.degree_subdivide_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.degree_subdivide_inl

#check TopComb.Multigraph.degree_subdivide_inr
/-- info: 'TopComb.Multigraph.degree_subdivide_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.degree_subdivide_inr

#check TopComb.Multigraph.finrank_occupancyPart_insert_vertex
/-- info: 'TopComb.Multigraph.finrank_occupancyPart_insert_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_occupancyPart_insert_vertex

#check TopComb.Multigraph.braidPoincareSeries
/-- info: 'TopComb.Multigraph.braidPoincareSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.braidPoincareSeries

#check TopComb.Multigraph.starSeries
/-- info: 'TopComb.Multigraph.starSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.starSeries

#check TopComb.Multigraph.free_homology_unordered_of_tree
/-- info: 'TopComb.Multigraph.free_homology_unordered_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.free_homology_unordered_of_tree

#check TopComb.Multigraph.mk_finrank_homology_unordered_of_tree
/-- info: 'TopComb.Multigraph.mk_finrank_homology_unordered_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.mk_finrank_homology_unordered_of_tree

#check TopComb.Multigraph.finrank_homology_unordered_eq_of_degree
/-- info: 'TopComb.Multigraph.finrank_homology_unordered_eq_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_homology_unordered_eq_of_degree

#check TopComb.CubeComplexes.CubicalComplex.IsCycleLink
/-- info: 'TopComb.CubeComplexes.CubicalComplex.IsCycleLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.IsCycleLink

#check TopComb.Multigraph.HasOrientedSquares
/-- info: 'TopComb.Multigraph.HasOrientedSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.HasOrientedSquares

#check TopComb.Multigraph.connectedSpace_of_reflTransGen
/-- info: 'TopComb.Multigraph.connectedSpace_of_reflTransGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.connectedSpace_of_reflTransGen

#check TopComb.Multigraph.nonempty_homotopyEquiv_unordered_leafFreeOrbit
/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_unordered_leafFreeOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_unordered_leafFreeOrbit

#check TopComb.Multigraph.isZero_singularHomology_unordered
/-- info: 'TopComb.Multigraph.isZero_singularHomology_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_singularHomology_unordered

#check TopComb.Multigraph.isZero_groupHomology_braidGroup
/-- info: 'TopComb.Multigraph.isZero_groupHomology_braidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_groupHomology_braidGroup

#check TopComb.IsVertexExpansion.exists_exact
/-- info: 'TopComb.IsVertexExpansion.exists_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexExpansion.exists_exact

#check TopComb.exists_coker_expansionMap
/-- info: 'TopComb.exists_coker_expansionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coker_expansionMap

#check TopComb.IsVertexExpansion.free_and_finrank
/-- info: 'TopComb.IsVertexExpansion.free_and_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexExpansion.free_and_finrank

#check TopComb.Multigraph.occupancyPart
/-- info: 'TopComb.Multigraph.occupancyPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.occupancyPart

#check TopComb.Multigraph.IsUntouched
/-- info: 'TopComb.Multigraph.IsUntouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.IsUntouched

#check TopComb.Multigraph.finrank_occupancyPart_insert_edge
/-- info: 'TopComb.Multigraph.finrank_occupancyPart_insert_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_occupancyPart_insert_edge

#check TopComb.exists_orderHomology_δ
/-- info: 'TopComb.exists_orderHomology_δ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orderHomology_δ

#check TopComb.Multigraph.IsFreePart.insert
/-- info: 'TopComb.Multigraph.IsFreePart.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.IsFreePart.insert

#check TopComb.Multigraph.tree_induction
/-- info: 'TopComb.Multigraph.tree_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.tree_induction

#check TopComb.Multigraph.free_groupHomology_braidGroup_of_tree
/-- info: 'TopComb.Multigraph.free_groupHomology_braidGroup_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.free_groupHomology_braidGroup_of_tree

#check TopComb.Multigraph.coeff_starSeries
/-- info: 'TopComb.Multigraph.coeff_starSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.coeff_starSeries

#check TopComb.Multigraph.hasOrientedSquares_completeFive
/-- info: 'TopComb.Multigraph.hasOrientedSquares_completeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasOrientedSquares_completeFive

#check TopComb.Multigraph.hasOrientedSquares_completeBipartiteThree
/-- info: 'TopComb.Multigraph.hasOrientedSquares_completeBipartiteThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasOrientedSquares_completeBipartiteThree

#check TopComb.Multigraph.isCycleLink_completeFive
/-- info: 'TopComb.Multigraph.isCycleLink_completeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isCycleLink_completeFive

#check TopComb.Multigraph.isCycleLink_completeBipartiteThree
/-- info: 'TopComb.Multigraph.isCycleLink_completeBipartiteThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isCycleLink_completeBipartiteThree

#check TopComb.Multigraph.isZero_groupHomology_pureBraidGroup
/-- info: 'TopComb.Multigraph.isZero_groupHomology_pureBraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isZero_groupHomology_pureBraidGroup
