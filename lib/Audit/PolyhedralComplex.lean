import TopComb.Polytope.PolyhedralComplex

/-! Axioms of the library module on polyhedral complexes. -/

/--
info: 'TopComb.CellUnion.incl_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.incl_injective

/--
info: 'TopComb.CellUnion.isOpen_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.isOpen_iff

/--
info: 'TopComb.CellUnion.isClosed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.isClosed_iff

/--
info: 'TopComb.CellUnion.continuous_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.continuous_incl

/--
info: 'TopComb.CellUnion.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.continuous_iff

/--
info: 'TopComb.CellUnion.continuous_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.continuous_coe

/--
info: 'TopComb.CellUnion.isClosedEmbedding_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.isClosedEmbedding_coe

/--
info: 'TopComb.CellUnion.isClosedEmbedding_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellUnion.isClosedEmbedding_inclusion

/--
info: 'TopComb.mem_intrinsicInterior_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_intrinsicInterior_iff

/--
info: 'TopComb.GeometricPolyhedralComplex.isClosedEmbedding_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometricPolyhedralComplex.isClosedEmbedding_inclusion

/--
info: 'TopComb.PolyhedralComplex.exists_isFaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.exists_isFaceMap

/--
info: 'TopComb.PolyhedralComplex.exists_isFaceMap_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.exists_isFaceMap_of_mem

/--
info: 'TopComb.PolyhedralComplex.exists_common_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.exists_common_face

/--
info: 'TopComb.PolyhedralComplex.isClosedEmbedding_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosedEmbedding_map

/--
info: 'TopComb.PolyhedralComplex.mem_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.mem_carrier

/--
info: 'TopComb.PolyhedralComplex.isClosed_of_subset_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_of_subset_carrier

/--
info: 'TopComb.PolyhedralComplex.closedCell_subset_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.closedCell_subset_carrier

/--
info: 'TopComb.PolyhedralComplex.isClosed_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_carrier

/--
info: 'TopComb.PolyhedralComplex.isClosed_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_skeletonLT

/--
info: 'TopComb.PolyhedralComplex.preimage_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.preimage_skeletonLT

/--
info: 'TopComb.PolyhedralComplex.mem_skeletonLT_succ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.mem_skeletonLT_succ_iff

/--
info: 'TopComb.PolyhedralComplex.isClosed_iff_of_subset_skeletonLT_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_iff_of_subset_skeletonLT_succ

/--
info: 'TopComb.PolyhedralComplex.isClosed_iff_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_iff_skeletonLT

/--
info: 'TopComb.PolyhedralComplex.iUnion_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.iUnion_skeletonLT

/--
info: 'TopComb.PolyhedralComplex.isClosed_of_subset_skeletonLT_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.isClosed_of_subset_skeletonLT_one

/--
info: 'TopComb.PolyhedralComplex.vertexSet_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralComplex.vertexSet_mono

/--
info: 'TopComb.IsGeometricCube.isProductOfSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGeometricCube.isProductOfSimplices

/--
info: 'TopComb.IsGeometricSimplex.isProductOfSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGeometricSimplex.isProductOfSimplices

/--
info: 'TopComb.eq_of_convexHull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_convexHull_eq

/--
info: 'TopComb.isGeometricSimplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGeometricSimplex_iff

/--
info: 'TopComb.sUnion_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sUnion_simplices

/--
info: 'TopComb.simplices_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplices_mono

/--
info: 'TopComb.isClosedEmbedding_inclusion_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_inclusion_simplices
