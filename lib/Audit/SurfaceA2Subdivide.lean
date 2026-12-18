module

import TopComb.Manifold.Surface.A2Subdivide

/-!
# Axiom audit: subdividing a free edge of a polygon complex

`Manifold/Surface/A2Subdivide.lean` (half A2 of the normal form of closed surfaces): a free edge
of a polygon complex divided at an interior parameter becomes two free edges, by a homeomorphism.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.PolyComplex.SubdivData

#check @TopComb.Surface.PolyComplex.SubdivData.toComplex

#check @TopComb.Surface.PolyComplex.SubdivData.homeomorph

#check @TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_first

/--
info: 'TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_first

#check @TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_second

/--
info: 'TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_second

#check @TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_point

/--
info: 'TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.SubdivData.homeomorph_proj_point

#check @TopComb.Surface.PolyComplex.SubdivData.toComplex_pair_half

/--
info: 'TopComb.Surface.PolyComplex.SubdivData.toComplex_pair_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.SubdivData.toComplex_pair_half
