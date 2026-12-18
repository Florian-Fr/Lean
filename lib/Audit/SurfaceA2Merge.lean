module

import TopComb.Manifold.Surface.A2Merge

/-!
# Axiom audit: merging discs and the normal form of polygon complexes

`Manifold/Surface/A2Merge.lean` (half A2 of the normal form of closed surfaces): two discs of a
polygon complex glued along an edge form one disc, and a connected polygon complex without free
edges, with at least two edges on each disc, is homeomorphic to a polygon model `Polygon w`.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.PolyComplex.MergeData

#check @TopComb.Surface.PolyComplex.MergeData.toComplex

#check @TopComb.Surface.PolyComplex.MergeData.mergeHomeomorph

#check @TopComb.Surface.PolyComplex.MergeData.mergeHomeomorph_proj

/--
info: 'TopComb.Surface.PolyComplex.MergeData.mergeHomeomorph_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.MergeData.mergeHomeomorph_proj

#check @TopComb.Surface.PolyComplex.exists_mergeData

/--
info: 'TopComb.Surface.PolyComplex.exists_mergeData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_mergeData

#check @TopComb.Surface.PolyComplex.exists_cross_edge

/--
info: 'TopComb.Surface.PolyComplex.exists_cross_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_cross_edge

#check @TopComb.Surface.PolyComplex.exists_homeomorph_polygon_of_forall_eq

/--
info: 'TopComb.Surface.PolyComplex.exists_homeomorph_polygon_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_homeomorph_polygon_of_forall_eq

#check @TopComb.Surface.PolyComplex.exists_homeomorph_polygon

/--
info: 'TopComb.Surface.PolyComplex.exists_homeomorph_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_homeomorph_polygon
