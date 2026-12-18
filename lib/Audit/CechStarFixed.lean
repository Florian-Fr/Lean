module

import TopComb.Cech.StarFixed

/-!
# Axiom audit for star refinements adapted to fixed points

`Cech/StarFixed.lean`: compositions of projections with star projections and the star refinements
whose invariant members meet the fixed set (Bredon, *Introduction to Compact Transformation
Groups*, pp. 139–140). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.GCovering.IsStarProjection.comp_isProjection

/--
info: 'TopComb.Cech.GCovering.IsStarProjection.comp_isProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.comp_isProjection

#check @TopComb.Cech.GCovering.exists_isStarProjection_fixedMeets

/--
info: 'TopComb.Cech.GCovering.exists_isStarProjection_fixedMeets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_isStarProjection_fixedMeets
