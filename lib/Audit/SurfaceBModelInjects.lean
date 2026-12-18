module

import TopComb.Manifold.Surface.BModelInjects

/-!
# Axiom audit for the injections of the polygon models into `ℝ⁴`

`Manifold/Surface/BModelInjects.lean`: `ModelInjectsStatement` (every polygon model `Polygon w`
admits a continuous injection into `ℝ⁴`) is proved, through segments with endpoints on the moment
curve, the closed polygons `C_s` on the boundary walk and polar coordinates on the disc; with
`SurfaceNormalFormStatement` it gives `ClosedSurfaceInjectsStatement` (the case `p = 2` of the
injections in the proof of Theorem 1.7(b) of arXiv:2107.09816). Definitions are guarded with
`#check`; every guarded axiom list is `[propext, Classical.choice, Quot.sound]`.
-/
#check @TopComb.Surface.ModelInjects.code

#check @TopComb.Surface.ModelInjects.wcoord

#check @TopComb.Surface.ModelInjects.walkMap

#check @TopComb.Surface.segment_moment

/--
info: 'TopComb.Surface.segment_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.segment_moment

#check @TopComb.Surface.ModelInjects.plCurve_eq

/--
info: 'TopComb.Surface.ModelInjects.plCurve_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.plCurve_eq

#check @TopComb.Surface.ModelInjects.mk_bpt_eq_of_code_eq

/--
info: 'TopComb.Surface.ModelInjects.mk_bpt_eq_of_code_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.mk_bpt_eq_of_code_eq

#check @TopComb.Surface.ModelInjects.mk_bpt_eq_of_wcoord_eq

/--
info: 'TopComb.Surface.ModelInjects.mk_bpt_eq_of_wcoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.mk_bpt_eq_of_wcoord_eq

#check @TopComb.Surface.ModelInjects.eq_of_wcoord_eq

/--
info: 'TopComb.Surface.ModelInjects.eq_of_wcoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.eq_of_wcoord_eq

#check @TopComb.Surface.ModelInjects.wcoord_pair

/--
info: 'TopComb.Surface.ModelInjects.wcoord_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.wcoord_pair

#check @TopComb.Surface.ModelInjects.polR_surjective

/--
info: 'TopComb.Surface.ModelInjects.polR_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.polR_surjective

#check @TopComb.Surface.ModelInjects.pol_eq_pol

/--
info: 'TopComb.Surface.ModelInjects.pol_eq_pol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.pol_eq_pol

#check @TopComb.Surface.ModelInjects.exists_continuous_injective

/--
info: 'TopComb.Surface.ModelInjects.exists_continuous_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelInjects.exists_continuous_injective

#check @TopComb.Surface.modelInjectsStatement

/--
info: 'TopComb.Surface.modelInjectsStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.modelInjectsStatement

#check @TopComb.Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement

/--
info: 'TopComb.Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement
