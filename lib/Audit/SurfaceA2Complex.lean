module

import TopComb.Manifold.Surface.A2Complex

/-!
# Axiom audit: polygon complexes

`Manifold/Surface/A2Complex.lean` (half A2 of the normal form of closed surfaces): polygon
complexes (finitely many discs with paired and free edges), their spaces, homeomorphisms induced by
maps of the discs, and the rotations and reflections of discs.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.edgeDisk

#check @TopComb.Surface.edgePointDisk_eq_edgeDisk

/--
info: 'TopComb.Surface.edgePointDisk_eq_edgeDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.edgePointDisk_eq_edgeDisk

#check @TopComb.Surface.PolyComplex

#check @TopComb.Surface.PolyComplex.Rel

#check @TopComb.Surface.PolyComplex.Space

#check @TopComb.Surface.PolyComplex.proj

#check @TopComb.Surface.PolyComplex.proj_point_pair

/--
info: 'TopComb.Surface.PolyComplex.proj_point_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.proj_point_pair

#check @TopComb.Surface.PolyComplex.freeBoundary

#check @TopComb.Surface.PolyComplex.IsClosed

#check @TopComb.Surface.PolyComplex.homeomorphOfMap

#check @TopComb.Surface.PolyComplex.homeomorphOfMap_proj

/--
info: 'TopComb.Surface.PolyComplex.homeomorphOfMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.homeomorphOfMap_proj

#check @TopComb.Surface.PolyComplex.homeomorphOfEdgeMap

#check @TopComb.Surface.PolyComplex.rotate

#check @TopComb.Surface.PolyComplex.rotateHomeomorph

#check @TopComb.Surface.PolyComplex.rotateHomeomorph_proj_point

/--
info: 'TopComb.Surface.PolyComplex.rotateHomeomorph_proj_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.rotateHomeomorph_proj_point

#check @TopComb.Surface.PolyComplex.reflect

#check @TopComb.Surface.PolyComplex.reflectHomeomorph
