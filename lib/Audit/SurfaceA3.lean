module

import TopComb.Manifold.Surface.A3NormalForm

/-!
# Axiom audit for half A3 of the normal form of closed surfaces

`Manifold/Surface/A3*.lean`: embedded circles and arcs, boundary cycles of polygon complexes,
the handle steps (`exists_model_zero`, `exists_model_one`, `exists_model_two`) and the proof of
`SurfaceNormalFormStatement` (`surfaceNormalFormStatement`, track SF of Theorem 1.7(b) of
arXiv:2107.09816). Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]`.
-/
#check @TopComb.Surface.coneHomeomorph

#check @TopComb.Surface.PolyComplex.Bdry

#check @TopComb.Surface.PolyComplex.curve

#check @TopComb.Surface.Model

#check @TopComb.Surface.HasModel

#check @TopComb.Surface.PolyComplex.GlueData.ofArcs

#check @TopComb.Surface.exists_lift_arc

/--
info: 'TopComb.Surface.exists_lift_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_lift_arc

#check @TopComb.Surface.surjective_of_injective_circle

/--
info: 'TopComb.Surface.surjective_of_injective_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.surjective_of_injective_circle

#check @TopComb.Surface.exists_homeomorph_of_range_subset

/--
info: 'TopComb.Surface.exists_homeomorph_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_of_range_subset

#check @TopComb.Surface.exists_lift_of_range_subset

/--
info: 'TopComb.Surface.exists_lift_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_lift_of_range_subset

#check @TopComb.Surface.PolyComplex.eq_point_of_proj_eq

/--
info: 'TopComb.Surface.PolyComplex.eq_point_of_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.eq_point_of_proj_eq

#check @TopComb.Surface.PolyComplex.Bdry.curve_inj

/--
info: 'TopComb.Surface.PolyComplex.Bdry.curve_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.Bdry.curve_inj

#check @TopComb.Surface.PolyComplex.exists_isStart

/--
info: 'TopComb.Surface.PolyComplex.exists_isStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_isStart

#check @TopComb.Surface.exists_homeomorph_glue

/--
info: 'TopComb.Surface.exists_homeomorph_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_glue

#check @TopComb.Surface.SqData.exists_squareHomeomorph

/--
info: 'TopComb.Surface.SqData.exists_squareHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.SqData.exists_squareHomeomorph

#check @TopComb.Surface.PolyComplex.Bdry.normalize_arc

/--
info: 'TopComb.Surface.PolyComplex.Bdry.normalize_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.Bdry.normalize_arc

#check @TopComb.Surface.exists_model_zero

/--
info: 'TopComb.Surface.exists_model_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_model_zero

#check @TopComb.Surface.exists_model_two

/--
info: 'TopComb.Surface.exists_model_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_model_two

#check @TopComb.Surface.exists_model_one

/--
info: 'TopComb.Surface.exists_model_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_model_one

#check @TopComb.Surface.singleHandleClosed_hasModel

/--
info: 'TopComb.Surface.singleHandleClosed_hasModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.singleHandleClosed_hasModel

#check @TopComb.Surface.singleHandleModelStatement

/--
info: 'TopComb.Surface.singleHandleModelStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.singleHandleModelStatement

#check @TopComb.Surface.surfaceNormalFormStatement

/--
info: 'TopComb.Surface.surfaceNormalFormStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.surfaceNormalFormStatement
