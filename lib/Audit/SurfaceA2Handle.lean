module

import TopComb.Manifold.Surface.A2Handle

/-!
# Axiom audit: attaching a disc to a polygon complex

`Manifold/Surface/A2Handle.lean` (half A2 of the normal form of closed surfaces): the 0-, 1- and
2-handle operations as one operation, a new disc glued along some of its edges to free edges of a
polygon complex, and the homeomorphism from the adjunction space to the space of the new complex.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.quotHomeomorphOfNoRel

#check @TopComb.Surface.quotHomeomorphOfNoRel_mk

/--
info: 'TopComb.Surface.quotHomeomorphOfNoRel_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.quotHomeomorphOfNoRel_mk

#check @TopComb.Surface.PolyComplex.GlueData

#check @TopComb.Surface.PolyComplex.GlueData.Rel

#check @TopComb.Surface.PolyComplex.GlueData.toComplex

#check @TopComb.Surface.PolyComplex.GlueData.isQuotientMap_split

/--
info: 'TopComb.Surface.PolyComplex.GlueData.isQuotientMap_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.GlueData.isQuotientMap_split

#check @TopComb.Surface.PolyComplex.GlueData.glueHomeomorph

#check @TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inl

/--
info: 'TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inl

#check @TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inr

/--
info: 'TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.GlueData.glueHomeomorph_inr

#check @TopComb.Surface.PolyComplex.GlueData.toComplex_pair_eq_self_iff

/--
info: 'TopComb.Surface.PolyComplex.GlueData.toComplex_pair_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.GlueData.toComplex_pair_eq_self_iff

#check @TopComb.Surface.PolyComplex.GlueData.freeBoundary_toComplex

/--
info: 'TopComb.Surface.PolyComplex.GlueData.freeBoundary_toComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.GlueData.freeBoundary_toComplex
