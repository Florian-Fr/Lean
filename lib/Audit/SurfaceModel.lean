module

import TopComb.Manifold.Surface.Model

/-!
# Axiom audit for the polygon models of closed surfaces

`Manifold/Surface/Model.lean`: the polygon models `Polygon w` (the closed unit disc with its
`2 n` boundary edges identified in pairs by `w : EdgePairing n`), the two halves
`SurfaceNormalFormStatement` and `ModelInjectsStatement` of the continuous injection of closed
surfaces into `ℝ⁴` (the case `p = 2` of Theorem 1.7(b) of arXiv:2107.09816), and the theorem that
they imply `ClosedSurfaceInjectsStatement`. Definitions are guarded with `#check`; every guarded
axiom list is `[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.EdgePairing

#check @TopComb.Surface.edgePoint

#check @TopComb.Surface.norm_edgePoint

/--
info: 'TopComb.Surface.norm_edgePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.norm_edgePoint

#check @TopComb.Surface.PolygonRel

#check @TopComb.Surface.Polygon

#check @TopComb.Surface.Polygon.continuous_mk

/--
info: 'TopComb.Surface.Polygon.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Polygon.continuous_mk

#check @TopComb.Surface.Polygon.surjective_mk

/--
info: 'TopComb.Surface.Polygon.surjective_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Polygon.surjective_mk

#check @TopComb.Surface.Polygon.mk_edgePointDisk

/--
info: 'TopComb.Surface.Polygon.mk_edgePointDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Polygon.mk_edgePointDisk

#check @TopComb.Surface.Polygon.continuous_lift

/--
info: 'TopComb.Surface.Polygon.continuous_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Polygon.continuous_lift

#check @TopComb.Surface.EdgePairing.sphere

#check @TopComb.Surface.EdgePairing.projectivePlane

#check @TopComb.Surface.SurfaceNormalFormStatement

#check @TopComb.Surface.ModelInjectsStatement

#check @TopComb.Surface.ClosedSurfaceInjectsStatement

#check @TopComb.Surface.exists_continuous_injective_of_forall_connectedComponent

/--
info: 'TopComb.Surface.exists_continuous_injective_of_forall_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_continuous_injective_of_forall_connectedComponent

#check @TopComb.Surface.closedSurfaceInjectsStatement_of_statements

/--
info: 'TopComb.Surface.closedSurfaceInjectsStatement_of_statements' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.closedSurfaceInjectsStatement_of_statements
