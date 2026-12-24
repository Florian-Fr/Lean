module

import TopComb.Nerve.FacetWedge
import TopComb.Nerve.DominatedVertices
import TopComb.Hom.FoldSpace
import TopComb.Hom.PentagonTriangle
import TopComb.Hom.PentagonConnected
import TopComb.Hom.HomologyTestExamples
import TopComb.Hom.TetrahedronPath
import TopComb.Hom.TetrahedronPathCells
import TopComb.Hom.LayeredGraph
import TopComb.Hom.LayeredGraphPaths

/-!
# Axiom audit: examples of homology tests

The Hom complexes of an edge, a triangle and a pentagon in three graphs, wedges of spheres from
removed facets, and dominated vertices (D. Kozlov, *Combinatorial Algebraic Topology*, Section
19.3.4, Examples 1–3).
-/

#check TopComb.CellPoset.removedSubcomplex
/--
info: 'TopComb.CellPoset.removedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.removedSubcomplex

#check TopComb.CellPoset.mem_cells_removedSubcomplex
/--
info: 'TopComb.CellPoset.mem_cells_removedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.mem_cells_removedSubcomplex

#check TopComb.CellPoset.nonempty_homotopyEquiv_sphereWedge_of_removed
/--
info: 'TopComb.CellPoset.nonempty_homotopyEquiv_sphereWedge_of_removed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.nonempty_homotopyEquiv_sphereWedge_of_removed

#check TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removed_facets
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removed_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removed_facets

#check TopComb.Nerve.removeFacets
/--
info: 'TopComb.Nerve.removeFacets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.removeFacets

#check TopComb.Nerve.mem_removeFacets
/--
info: 'TopComb.Nerve.mem_removeFacets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_removeFacets

#check TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets

#check TopComb.Nerve.avoiding
/--
info: 'TopComb.Nerve.avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.avoiding

#check TopComb.Nerve.mem_avoiding
/--
info: 'TopComb.Nerve.mem_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_avoiding

#check TopComb.Nerve.avoiding_empty
/--
info: 'TopComb.Nerve.avoiding_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.avoiding_empty

#check TopComb.Nerve.deletion_avoiding
/--
info: 'TopComb.Nerve.deletion_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.deletion_avoiding

#check TopComb.Nerve.contractibleSpace_avoiding_of_dominated
/--
info: 'TopComb.Nerve.contractibleSpace_avoiding_of_dominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_avoiding_of_dominated

#check TopComb.Nerve.contractibleSpace_avoiding_of_cone
/--
info: 'TopComb.Nerve.contractibleSpace_avoiding_of_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_avoiding_of_cone

#check TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_foldRetraction
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_foldRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_foldRetraction

#check TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_neighborhood
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_neighborhood

#check TopComb.intInterpolate
/--
info: 'TopComb.intInterpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intInterpolate

#check TopComb.intInterpolate_add
/--
info: 'TopComb.intInterpolate_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intInterpolate_add

#check TopComb.continuous_intInterpolate
/--
info: 'TopComb.continuous_intInterpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_intInterpolate

#check TopComb.intInterpolate_periodic
/--
info: 'TopComb.intInterpolate_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intInterpolate_periodic

#check TopComb.HomComplex.pentagonTriangle
/--
info: 'TopComb.HomComplex.pentagonTriangle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangle

#check TopComb.HomComplex.pentagonTrianglePt
/--
info: 'TopComb.HomComplex.pentagonTrianglePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTrianglePt

#check TopComb.HomComplex.pentagonTrianglePath
/--
info: 'TopComb.HomComplex.pentagonTrianglePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTrianglePath

#check TopComb.HomComplex.pt_pentagonTrianglePath
/--
info: 'TopComb.HomComplex.pt_pentagonTrianglePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pt_pentagonTrianglePath

#check TopComb.HomComplex.continuous_pentagonTrianglePath
/--
info: 'TopComb.HomComplex.continuous_pentagonTrianglePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.continuous_pentagonTrianglePath

#check TopComb.HomComplex.periodic_pentagonTrianglePath
/--
info: 'TopComb.HomComplex.periodic_pentagonTrianglePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.periodic_pentagonTrianglePath

#check TopComb.HomComplex.pentagonTriangleMap
/--
info: 'TopComb.HomComplex.pentagonTriangleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleMap

#check TopComb.HomComplex.pentagonTriangleMap_injective
/--
info: 'TopComb.HomComplex.pentagonTriangleMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleMap_injective

#check TopComb.HomComplex.pentagonTriangleMap_surjective
/--
info: 'TopComb.HomComplex.pentagonTriangleMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleMap_surjective

#check TopComb.HomComplex.pentagonTriangleHomeomorph
/--
info: 'TopComb.HomComplex.pentagonTriangleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleHomeomorph

#check TopComb.HomComplex.not_pathConnectedSpace_pentagonTriangle
/--
info: 'TopComb.HomComplex.not_pathConnectedSpace_pentagonTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_pathConnectedSpace_pentagonTriangle

#check TopComb.HomComplex.pentagonHom
/--
info: 'TopComb.HomComplex.pentagonHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonHom

#check TopComb.HomComplex.exists_pentagonHom
/--
info: 'TopComb.HomComplex.exists_pentagonHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_pentagonHom

#check TopComb.HomComplex.pentagonTriangleHom
/--
info: 'TopComb.HomComplex.pentagonTriangleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleHom

#check TopComb.HomComplex.exists_joined_pentagonTriangleHom
/--
info: 'TopComb.HomComplex.exists_joined_pentagonTriangleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_joined_pentagonTriangleHom

#check TopComb.HomComplex.firstTriangleHom
/--
info: 'TopComb.HomComplex.firstTriangleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.firstTriangleHom

#check TopComb.HomComplex.PentagonStep
/--
info: 'TopComb.HomComplex.PentagonStep' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.PentagonStep

#check TopComb.HomComplex.pathConnectedSpace_pentagon
/--
info: 'TopComb.HomComplex.pathConnectedSpace_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pathConnectedSpace_pentagon

#check TopComb.HomComplex.pathConnectedSpace_pentagon_complete_four
/--
info: 'TopComb.HomComplex.pathConnectedSpace_pentagon_complete_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pathConnectedSpace_pentagon_complete_four

#check TopComb.HomComplex.homologyTestBound_pentagon_complete_four
/--
info: 'TopComb.HomComplex.homologyTestBound_pentagon_complete_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_pentagon_complete_four

#check TopComb.HomComplex.homologyTestBound_complete
/--
info: 'TopComb.HomComplex.homologyTestBound_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_complete

#check TopComb.HomComplex.chromaticNumber_pentagon
/--
info: 'TopComb.HomComplex.chromaticNumber_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.chromaticNumber_pentagon

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_pentagon
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_pentagon

#check TopComb.HomComplex.homologyTestBound_pentagon_triangle
/--
info: 'TopComb.HomComplex.homologyTestBound_pentagon_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_pentagon_triangle

#check TopComb.HomComplex.edgeTriangle
/--
info: 'TopComb.HomComplex.edgeTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.edgeTriangle

#check TopComb.HomComplex.two_lt_chromaticNumber_triangle
/--
info: 'TopComb.HomComplex.two_lt_chromaticNumber_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.two_lt_chromaticNumber_triangle

#check TopComb.HomComplex.two_lt_chromaticNumber_pentagon
/--
info: 'TopComb.HomComplex.two_lt_chromaticNumber_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.two_lt_chromaticNumber_pentagon

#check TopComb.HomComplex.chromaticNumber_edgeTriangle
/--
info: 'TopComb.HomComplex.chromaticNumber_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.chromaticNumber_edgeTriangle

#check TopComb.HomComplex.nonempty_homeomorph_edge_edgeTriangle
/--
info: 'TopComb.HomComplex.nonempty_homeomorph_edge_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homeomorph_edge_edgeTriangle

#check TopComb.HomComplex.nonempty_homeomorph_triangle_edgeTriangle
/--
info: 'TopComb.HomComplex.nonempty_homeomorph_triangle_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homeomorph_triangle_edgeTriangle

#check TopComb.HomComplex.pentagonEdgeTriangleHomeomorph
/--
info: 'TopComb.HomComplex.pentagonEdgeTriangleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonEdgeTriangleHomeomorph

#check TopComb.HomComplex.finrank_reducedHomology_edge_edgeTriangle
/--
info: 'TopComb.HomComplex.finrank_reducedHomology_edge_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_reducedHomology_edge_edgeTriangle

#check TopComb.HomComplex.finrank_reducedHomology_triangle_edgeTriangle
/--
info: 'TopComb.HomComplex.finrank_reducedHomology_triangle_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_reducedHomology_triangle_edgeTriangle

#check TopComb.HomComplex.homologyTestBound_edge_edgeTriangle
/--
info: 'TopComb.HomComplex.homologyTestBound_edge_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_edge_edgeTriangle

#check TopComb.HomComplex.homologyTestBound_triangle_edgeTriangle
/--
info: 'TopComb.HomComplex.homologyTestBound_triangle_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_triangle_edgeTriangle

#check TopComb.HomComplex.homologyTestBound_pentagon_edgeTriangle
/--
info: 'TopComb.HomComplex.homologyTestBound_pentagon_edgeTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_pentagon_edgeTriangle

#check TopComb.HomComplex.tetrahedronPath
/--
info: 'TopComb.HomComplex.tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronPath

#check TopComb.HomComplex.tetrahedronPath_adj
/--
info: 'TopComb.HomComplex.tetrahedronPath_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronPath_adj

#check TopComb.HomComplex.tetrahedronVertex
/--
info: 'TopComb.HomComplex.tetrahedronVertex' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronVertex

#check TopComb.HomComplex.tetrahedronVertex_injective
/--
info: 'TopComb.HomComplex.tetrahedronVertex_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronVertex_injective

#check TopComb.HomComplex.tetrahedronHom
/--
info: 'TopComb.HomComplex.tetrahedronHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronHom

#check TopComb.HomComplex.chromaticNumber_tetrahedronPath
/--
info: 'TopComb.HomComplex.chromaticNumber_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.chromaticNumber_tetrahedronPath

#check TopComb.HomComplex.mem_range_of_triangle
/--
info: 'TopComb.HomComplex.mem_range_of_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_range_of_triangle

#check TopComb.HomComplex.triangleTetrahedronPathHomeomorph
/--
info: 'TopComb.HomComplex.triangleTetrahedronPathHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.triangleTetrahedronPathHomeomorph

#check TopComb.HomComplex.homologyTestBound_triangle_tetrahedronPath
/--
info: 'TopComb.HomComplex.homologyTestBound_triangle_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_triangle_tetrahedronPath

#check TopComb.HomComplex.pathConnectedSpace_triangle_tetrahedronPath
/--
info: 'TopComb.HomComplex.pathConnectedSpace_triangle_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pathConnectedSpace_triangle_tetrahedronPath

#check TopComb.HomComplex.tetrahedronTwoEdges
/--
info: 'TopComb.HomComplex.tetrahedronTwoEdges' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronTwoEdges

#check TopComb.HomComplex.nonempty_homotopyEquiv_tetrahedronTwoEdges
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_tetrahedronTwoEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_tetrahedronTwoEdges

#check TopComb.HomComplex.tetrahedronTwoEdgesVertex
/--
info: 'TopComb.HomComplex.tetrahedronTwoEdgesVertex' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronTwoEdgesVertex

#check TopComb.HomComplex.tetrahedronTwoEdgesVertex_injective
/--
info: 'TopComb.HomComplex.tetrahedronTwoEdgesVertex_injective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronTwoEdgesVertex_injective

#check TopComb.HomComplex.tetrahedronTwoEdges_adj_iff
/--
info: 'TopComb.HomComplex.tetrahedronTwoEdges_adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronTwoEdges_adj_iff

#check TopComb.HomComplex.mem_range_of_pentagon
/--
info: 'TopComb.HomComplex.mem_range_of_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_range_of_pentagon

#check TopComb.HomComplex.pentagonTetrahedronPathHomeomorph
/--
info: 'TopComb.HomComplex.pentagonTetrahedronPathHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTetrahedronPathHomeomorph

#check TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_tetrahedronPath
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_tetrahedronPath

#check TopComb.HomComplex.pathConnectedSpace_pentagon_tetrahedronPath
/--
info: 'TopComb.HomComplex.pathConnectedSpace_pentagon_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pathConnectedSpace_pentagon_tetrahedronPath

#check TopComb.HomComplex.homologyTestBound_pentagon_tetrahedronPath
/--
info: 'TopComb.HomComplex.homologyTestBound_pentagon_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_pentagon_tetrahedronPath

#check TopComb.HomComplex.tetrahedronPathFacet
/--
info: 'TopComb.HomComplex.tetrahedronPathFacet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronPathFacet

#check TopComb.HomComplex.nonempty_homotopyEquiv_edge_tetrahedronPath
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_edge_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_edge_tetrahedronPath

#check TopComb.HomComplex.isZero_reducedHomology_edge_tetrahedronPath
/--
info: 'TopComb.HomComplex.isZero_reducedHomology_edge_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isZero_reducedHomology_edge_tetrahedronPath

#check TopComb.HomComplex.finrank_reducedHomology_edge_tetrahedronPath
/--
info: 'TopComb.HomComplex.finrank_reducedHomology_edge_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_reducedHomology_edge_tetrahedronPath

#check TopComb.HomComplex.homologyTestBound_edge_tetrahedronPath
/--
info: 'TopComb.HomComplex.homologyTestBound_edge_tetrahedronPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_edge_tetrahedronPath

#check TopComb.isMax_bipCells_iff_forall
/--
info: 'TopComb.isMax_bipCells_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMax_bipCells_iff_forall

#check TopComb.HomComplex.tetrahedronPathNeighbors
/--
info: 'TopComb.HomComplex.tetrahedronPathNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.tetrahedronPathNeighbors

#check TopComb.HomComplex.mem_tetrahedronPathNeighbors
/--
info: 'TopComb.HomComplex.mem_tetrahedronPathNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_tetrahedronPathNeighbors

#check TopComb.HomComplex.mem_tetrahedronPathNeighbors_zero
/--
info: 'TopComb.HomComplex.mem_tetrahedronPathNeighbors_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_tetrahedronPathNeighbors_zero

#check TopComb.HomComplex.mem_tetrahedronPathNeighbors_last
/--
info: 'TopComb.HomComplex.mem_tetrahedronPathNeighbors_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_tetrahedronPathNeighbors_last

#check TopComb.HomComplex.mem_tetrahedronPathNeighbors_inner
/--
info: 'TopComb.HomComplex.mem_tetrahedronPathNeighbors_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_tetrahedronPathNeighbors_inner

#check TopComb.HomComplex.isMax_bipCells_tetrahedronPath_iff
/--
info: 'TopComb.HomComplex.isMax_bipCells_tetrahedronPath_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isMax_bipCells_tetrahedronPath_iff

#check TopComb.HomComplex.layeredGraph
/--
info: 'TopComb.HomComplex.layeredGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredGraph

#check TopComb.HomComplex.layeredGraphEdge
/--
info: 'TopComb.HomComplex.layeredGraphEdge' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredGraphEdge

#check TopComb.HomComplex.layeredGraphEdge_eq
/--
info: 'TopComb.HomComplex.layeredGraphEdge_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredGraphEdge_eq

#check TopComb.HomComplex.twoLayers
/--
info: 'TopComb.HomComplex.twoLayers' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.twoLayers

#check TopComb.HomComplex.nonempty_homotopyEquiv_layeredGraph
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_layeredGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_layeredGraph

#check TopComb.HomComplex.layeredCoreVertex
/--
info: 'TopComb.HomComplex.layeredCoreVertex' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredCoreVertex

#check TopComb.HomComplex.layeredCore
/--
info: 'TopComb.HomComplex.layeredCore' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredCore

#check TopComb.HomComplex.nonempty_homotopyEquiv_layeredCore
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_layeredCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_layeredCore

#check TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_layeredGraph
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_layeredGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_pentagon_layeredGraph

#check TopComb.HomComplex.pathConnectedSpace_pentagon_layeredGraphEdge
/--
info: 'TopComb.HomComplex.pathConnectedSpace_pentagon_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pathConnectedSpace_pentagon_layeredGraphEdge

#check TopComb.HomComplex.chromaticNumber_layeredGraph
/--
info: 'TopComb.HomComplex.chromaticNumber_layeredGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.chromaticNumber_layeredGraph

#check TopComb.HomComplex.chromaticNumber_layeredGraphEdge
/--
info: 'TopComb.HomComplex.chromaticNumber_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.chromaticNumber_layeredGraphEdge

#check TopComb.HomComplex.homologyTestBound_pentagon_layeredGraphEdge
/--
info: 'TopComb.HomComplex.homologyTestBound_pentagon_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_pentagon_layeredGraphEdge

#check TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraphEdge
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraphEdge

#check TopComb.HomComplex.simplyConnectedSpace_edge_layeredGraphEdge
/--
info: 'TopComb.HomComplex.simplyConnectedSpace_edge_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.simplyConnectedSpace_edge_layeredGraphEdge

#check TopComb.HomComplex.isZero_reducedHomology_edge_layeredGraphEdge
/--
info: 'TopComb.HomComplex.isZero_reducedHomology_edge_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isZero_reducedHomology_edge_layeredGraphEdge

#check TopComb.HomComplex.finrank_reducedHomology_edge_layeredGraphEdge
/--
info: 'TopComb.HomComplex.finrank_reducedHomology_edge_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_reducedHomology_edge_layeredGraphEdge

#check TopComb.HomComplex.homologyTestBound_edge_layeredGraphEdge
/--
info: 'TopComb.HomComplex.homologyTestBound_edge_layeredGraphEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_edge_layeredGraphEdge

#check TopComb.HomComplex.pentagonTriangleHomAt
/--
info: 'TopComb.HomComplex.pentagonTriangleHomAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.pentagonTriangleHomAt

#check TopComb.HomComplex.not_joined_pentagonTriangle
/--
info: 'TopComb.HomComplex.not_joined_pentagonTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_joined_pentagonTriangle

#check TopComb.HomComplex.layeredColor
/--
info: 'TopComb.HomComplex.layeredColor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredColor

#check TopComb.HomComplex.layeredIncl
/--
info: 'TopComb.HomComplex.layeredIncl' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredIncl

#check TopComb.HomComplex.layeredWalkFst
/--
info: 'TopComb.HomComplex.layeredWalkFst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredWalkFst

#check TopComb.HomComplex.layeredWalkSnd
/--
info: 'TopComb.HomComplex.layeredWalkSnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredWalkSnd

#check TopComb.HomComplex.layeredWalkMid
/--
info: 'TopComb.HomComplex.layeredWalkMid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.layeredWalkMid

#check TopComb.HomComplex.not_joined_layeredWalk
/--
info: 'TopComb.HomComplex.not_joined_layeredWalk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_joined_layeredWalk

#check TopComb.HomComplex.joined_layeredWalk
/--
info: 'TopComb.HomComplex.joined_layeredWalk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.joined_layeredWalk

#check TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraph
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_edge_layeredGraph

#check TopComb.HomComplex.mem_bipCells_layeredGraphEdge_iff
/--
info: 'TopComb.HomComplex.mem_bipCells_layeredGraphEdge_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.mem_bipCells_layeredGraphEdge_iff
