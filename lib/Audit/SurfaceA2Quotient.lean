module

import TopComb.Manifold.Surface.A2Quotient

/-!
# Axiom audit: homeomorphisms between quotients from their fibres

`Manifold/Surface/A2Quotient.lean` (half A2 of the normal form of closed surfaces, case `p = 2`
of Theorem 1.7(b) of arXiv:2107.09816): homeomorphisms between quotient spaces from quotient
maps with the same fibres, and from maps of the underlying spaces matching the relations.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.homeomorphOfFibers

#check @TopComb.Surface.homeomorphOfFibers_apply

/--
info: 'TopComb.Surface.homeomorphOfFibers_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.homeomorphOfFibers_apply

#check @TopComb.Surface.eqvGen_comap_iff

/--
info: 'TopComb.Surface.eqvGen_comap_iff' depends on axioms: [Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eqvGen_comap_iff

#check @TopComb.Surface.quotHomeomorphOfMap

#check @TopComb.Surface.quotHomeomorphOfMap_mk

/--
info: 'TopComb.Surface.quotHomeomorphOfMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.quotHomeomorphOfMap_mk
