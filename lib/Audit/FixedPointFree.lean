module

import TopComb.TransformationGroups.FixedPointFree.JoinMaps
import TopComb.TransformationGroups.FixedPointFree.EquivariantTelescope
import TopComb.TransformationGroups.FixedPointFree.PeriodicHomeomorphisms
import TopComb.TransformationGroups.FixedPointFree.DegreeZeroMaps
import TopComb.TransformationGroups.FixedPointFree.ConnectedLieGroups
import TopComb.TransformationGroups.FixedPointFree.DiskActions
import TopComb.TransformationGroups.FixedPointFree.PentagonComplex
import TopComb.TransformationGroups.FixedPointFree.IcosahedralGroup

/-! # Axiom audit of the library: actions on euclidean spaces and disks with given fixed point set

Prints the statements of the modules `TopComb.TransformationGroups.FixedPointFree.*` and checks that
none depends on axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/FixedPointFree.lean`.

Theorems I.8.1, I.8.3 and I.8.4 of Bredon's *Introduction to Compact Transformation Groups*. -/

#check TopComb.unitDirection
/-- info: 'TopComb.unitDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitDirection

#check TopComb.sphereConeFun
/-- info: 'TopComb.sphereConeFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeFun

#check TopComb.sphereConeFun_zero
/-- info: 'TopComb.sphereConeFun_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeFun_zero

#check TopComb.sphereConeFun_of_ne
/-- info: 'TopComb.sphereConeFun_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeFun_of_ne

#check TopComb.norm_sphereConeFun
/-- info: 'TopComb.norm_sphereConeFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereConeFun

#check TopComb.sphereConeFun_ne_zero
/-- info: 'TopComb.sphereConeFun_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeFun_ne_zero

#check TopComb.continuous_sphereConeFun
/-- info: 'TopComb.continuous_sphereConeFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sphereConeFun

#check TopComb.sphereCone
/-- info: 'TopComb.sphereCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCone

#check TopComb.norm_sphereCone
/-- info: 'TopComb.norm_sphereCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereCone

#check TopComb.sphereCone_zero
/-- info: 'TopComb.sphereCone_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCone_zero

#check TopComb.sphereCone_ne_zero
/-- info: 'TopComb.sphereCone_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCone_ne_zero

#check TopComb.sphereCone_of_ne
/-- info: 'TopComb.sphereCone_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCone_of_ne

#check TopComb.sphereCone_equivariant
/-- info: 'TopComb.sphereCone_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCone_equivariant

#check TopComb.joinOpen
/-- info: 'TopComb.joinOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinOpen

#check TopComb.isOpen_joinOpen
/-- info: 'TopComb.isOpen_joinOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_joinOpen

#check TopComb.zero_mem_joinOpen
/-- info: 'TopComb.zero_mem_joinOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_mem_joinOpen

#check TopComb.joinOpenMap
/-- info: 'TopComb.joinOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinOpenMap

#check TopComb.nullhomotopic_joinOpenMap
/-- info: 'TopComb.nullhomotopic_joinOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_joinOpenMap

#check TopComb.ballSquash_isometry
/-- info: 'TopComb.ballSquash_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballSquash_isometry

#check TopComb.exists_mulAction_telescope
/-- info: 'TopComb.exists_mulAction_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_telescope

#check TopComb.prodTrivial
/-- info: 'TopComb.prodTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodTrivial

#check TopComb.prodTrivial_apply
/-- info: 'TopComb.prodTrivial_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodTrivial_apply

#check TopComb.ballSquash_zero_prod
/-- info: 'TopComb.ballSquash_zero_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballSquash_zero_prod

#check TopComb.exists_mulAction_of_nullhomotopic
/-- info: 'TopComb.exists_mulAction_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_of_nullhomotopic

#check TopComb.exists_mulAction_euclideanSpace
/-- info: 'TopComb.exists_mulAction_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_euclideanSpace

#check TopComb.equivariantIsometries
/-- info: 'TopComb.equivariantIsometries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantIsometries

#check TopComb.exists_periodic_homeomorph
/-- info: 'TopComb.exists_periodic_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_periodic_homeomorph

#check TopComb.exists_periodic_homeomorph_fixedPointFree
/-- info: 'TopComb.exists_periodic_homeomorph_fixedPointFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_periodic_homeomorph_fixedPointFree

#check TopComb.UnitaryRep.finsum_degreeNumber_self
/-- info: 'TopComb.UnitaryRep.finsum_degreeNumber_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finsum_degreeNumber_self

#check TopComb.UnitaryRep.satisfiesCongruence_one_sub
/-- info: 'TopComb.UnitaryRep.satisfiesCongruence_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_one_sub

#check TopComb.UnitaryRep.exists_fixedDegree_eq_one_sub
/-- info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_one_sub

#check TopComb.UnitaryRep.exists_degree_eq_zero
/-- info: 'TopComb.UnitaryRep.exists_degree_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_degree_eq_zero

#check TopComb.UnitaryRep.movingRep
/-- info: 'TopComb.UnitaryRep.movingRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.movingRep

#check TopComb.UnitaryRep.coe_movingRep
/-- info: 'TopComb.UnitaryRep.coe_movingRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coe_movingRep

#check TopComb.UnitaryRep.exists_unitaryRep_stabilizer_eq
/-- info: 'TopComb.UnitaryRep.exists_unitaryRep_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_unitaryRep_stabilizer_eq

#check TopComb.UnitaryRep.normalizer_maximalTorus_ne_top
/-- info: 'TopComb.UnitaryRep.normalizer_maximalTorus_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.normalizer_maximalTorus_ne_top

#check TopComb.UnitaryRep.exists_equivariantMap_nullhomotopic
/-- info: 'TopComb.UnitaryRep.exists_equivariantMap_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_equivariantMap_nullhomotopic

#check TopComb.exists_mulAction_euclideanSpace_of_connected
/-- info: 'TopComb.exists_mulAction_euclideanSpace_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_euclideanSpace_of_connected

#check TopComb.exists_mulAction_euclideanSpace_fixedPointFree_of_connected
/-- info: 'TopComb.exists_mulAction_euclideanSpace_fixedPointFree_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_euclideanSpace_fixedPointFree_of_connected

#check TopComb.Gauge.stable
/-- info: 'TopComb.Gauge.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.stable

#check TopComb.Gauge.flow_mem_stable
/-- info: 'TopComb.Gauge.flow_mem_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.flow_mem_stable

#check TopComb.Gauge.nonempty_stable_homotopyEquiv
/-- info: 'TopComb.Gauge.nonempty_stable_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gauge.nonempty_stable_homotopyEquiv

#check TopComb.sameOrbit
/-- info: 'TopComb.sameOrbit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameOrbit

#check TopComb.argmaxSet_comp_perm
/-- info: 'TopComb.argmaxSet_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.argmaxSet_comp_perm

#check TopComb.linkAction
/-- info: 'TopComb.linkAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkAction

#check TopComb.exists_mulAction_closedBall
/-- info: 'TopComb.exists_mulAction_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_closedBall

#check TopComb.pentagon
/-- info: 'TopComb.pentagon' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagon

#check TopComb.pentagonIndex
/-- info: 'TopComb.pentagonIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonIndex

#check TopComb.pentagon_pentagonIndex
/-- info: 'TopComb.pentagon_pentagonIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagon_pentagonIndex

#check TopComb.PentagonAdj
/-- info: 'TopComb.PentagonAdj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PentagonAdj

#check TopComb.pentagonComplex
/-- info: 'TopComb.pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonComplex

#check TopComb.mem_pentagonComplex
/-- info: 'TopComb.mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pentagonComplex

#check TopComb.letters_mem_pentagonComplex
/-- info: 'TopComb.letters_mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.letters_mem_pentagonComplex

#check TopComb.mixed_mem_pentagonComplex
/-- info: 'TopComb.mixed_mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mixed_mem_pentagonComplex

#check TopComb.triangle_mem_pentagonComplex
/-- info: 'TopComb.triangle_mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.triangle_mem_pentagonComplex

#check TopComb.isConnBelow_one_pentagonComplex
/-- info: 'TopComb.isConnBelow_one_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_one_pentagonComplex

#check TopComb.augBoundary_triangle
/-- info: 'TopComb.augBoundary_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augBoundary_triangle

#check TopComb.letterEdge
/-- info: 'TopComb.letterEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.letterEdge

#check TopComb.mixedEdge
/-- info: 'TopComb.mixedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mixedEdge

#check TopComb.letterEdge_of_lt
/-- info: 'TopComb.letterEdge_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.letterEdge_of_lt

#check TopComb.letterEdge_symm
/-- info: 'TopComb.letterEdge_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.letterEdge_symm

#check TopComb.augBoundary_letterEdge
/-- info: 'TopComb.augBoundary_letterEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augBoundary_letterEdge

#check TopComb.augBoundary_mixedEdge
/-- info: 'TopComb.augBoundary_mixedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augBoundary_mixedEdge

#check TopComb.pentagonTriangle
/-- info: 'TopComb.pentagonTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonTriangle

#check TopComb.augBoundary_pentagonTriangle
/-- info: 'TopComb.augBoundary_pentagonTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augBoundary_pentagonTriangle

#check TopComb.single_eq_edge
/-- info: 'TopComb.single_eq_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.single_eq_edge

#check TopComb.eq_sub_of_pentagon_sum
/-- info: 'TopComb.eq_sub_of_pentagon_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_sub_of_pentagon_sum

#check TopComb.pentagon_ne
/-- info: 'TopComb.pentagon_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagon_ne

#check TopComb.pentagonAdj_succ
/-- info: 'TopComb.pentagonAdj_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonAdj_succ

#check TopComb.PentagonAdj.symm
/-- info: 'TopComb.PentagonAdj.symm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PentagonAdj.symm

#check TopComb.pentagon_relation_mem_range
/-- info: 'TopComb.pentagon_relation_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagon_relation_mem_range

#check TopComb.exists_augBoundary_eq_of_edges
/-- info: 'TopComb.exists_augBoundary_eq_of_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_augBoundary_eq_of_edges

#check TopComb.pentagonCoeff
/-- info: 'TopComb.pentagonCoeff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonCoeff

#check TopComb.arcCoeff
/-- info: 'TopComb.arcCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcCoeff

#check TopComb.pentagonCoeff_relation
/-- info: 'TopComb.pentagonCoeff_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonCoeff_relation

#check TopComb.pentagonCoeff_symm
/-- info: 'TopComb.pentagonCoeff_symm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonCoeff_symm

#check TopComb.edgeCoeff
/-- info: 'TopComb.edgeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeCoeff

#check TopComb.edgeCoeff_letters
/-- info: 'TopComb.edgeCoeff_letters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeCoeff_letters

#check TopComb.edgeCoeff_mixed
/-- info: 'TopComb.edgeCoeff_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeCoeff_mixed

#check TopComb.edgeForm
/-- info: 'TopComb.edgeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeForm

#check TopComb.edgeForm_letterEdge
/-- info: 'TopComb.edgeForm_letterEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeForm_letterEdge

#check TopComb.edgeForm_mixedEdge
/-- info: 'TopComb.edgeForm_mixedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeForm_mixedEdge

#check TopComb.arcTriangle
/-- info: 'TopComb.arcTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcTriangle

#check TopComb.arcTriangle_injective
/-- info: 'TopComb.arcTriangle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcTriangle_injective

#check TopComb.exists_eq_arcTriangle
/-- info: 'TopComb.exists_eq_arcTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_arcTriangle

#check TopComb.eq_zero_of_augBoundary_eq_zero
/-- info: 'TopComb.eq_zero_of_augBoundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_augBoundary_eq_zero

#check TopComb.card_le_three_of_mem_pentagonComplex
/-- info: 'TopComb.card_le_three_of_mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_three_of_mem_pentagonComplex

#check TopComb.isZero_pentagonComplex_homology
/-- info: 'TopComb.isZero_pentagonComplex_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_pentagonComplex_homology

#check TopComb.contractibleSpace_join
/-- info: 'TopComb.contractibleSpace_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_join

#check TopComb.map_sumCongr_mem_join
/-- info: 'TopComb.map_sumCongr_mem_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_sumCongr_mem_join

#check TopComb.mem_bot_complex_iff
/-- info: 'TopComb.mem_bot_complex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_bot_complex_iff

#check TopComb.map_mem_bot_complex
/-- info: 'TopComb.map_mem_bot_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_bot_complex

#check TopComb.pentagon_unique
/-- info: 'TopComb.pentagon_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagon_unique

#check TopComb.exists_pentagon_perm
/-- info: 'TopComb.exists_pentagon_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pentagon_perm

#check TopComb.pentagonImage
/-- info: 'TopComb.pentagonImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonImage

#check TopComb.pentagonAdj_image
/-- info: 'TopComb.pentagonAdj_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonAdj_image

#check TopComb.pentagonAction
/-- info: 'TopComb.pentagonAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonAction

#check TopComb.exists_pentagonImage_ne
/-- info: 'TopComb.exists_pentagonImage_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pentagonImage_ne

#check TopComb.pentagonHom
/-- info: 'TopComb.pentagonHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonHom

#check TopComb.pentagonHom_apply
/-- info: 'TopComb.pentagonHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pentagonHom_apply

#check TopComb.map_mem_pentagonComplex
/-- info: 'TopComb.map_mem_pentagonComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_pentagonComplex

#check TopComb.icosahedralJoin
/-- info: 'TopComb.icosahedralJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.icosahedralJoin

#check TopComb.icosahedralHom
/-- info: 'TopComb.icosahedralHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.icosahedralHom

#check TopComb.map_mem_icosahedralJoin
/-- info: 'TopComb.map_mem_icosahedralJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_icosahedralJoin

#check TopComb.mem_icosahedralJoin
/-- info: 'TopComb.mem_icosahedralJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_icosahedralJoin

#check TopComb.fixedPolyhedronHomeomorph
/-- info: 'TopComb.fixedPolyhedronHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPolyhedronHomeomorph

#check TopComb.exists_mulAction_alternatingGroup_closedBall
/-- info: 'TopComb.exists_mulAction_alternatingGroup_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_alternatingGroup_closedBall

#check TopComb.exists_mulAction_alternatingGroup_closedBall_fixedPointFree
/-- info: 'TopComb.exists_mulAction_alternatingGroup_closedBall_fixedPointFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_alternatingGroup_closedBall_fixedPointFree
