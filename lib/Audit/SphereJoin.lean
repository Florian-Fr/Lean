module

import TopComb.Spaces.SphereJoin

/-! Axiom audits for the joins of homeomorphic spaces (`TopComb/Spaces/QuotientJoinTopology.lean`)
and the join of two spheres (`TopComb/Spaces/SphereJoin.lean`). -/

#check TopComb.QuotientJoin.map
/-- info: 'TopComb.QuotientJoin.map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.map

#check TopComb.QuotientJoin.congr
/-- info: 'TopComb.QuotientJoin.congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.congr

#check TopComb.QuotientJoin.toSphere_injective
/-- info: 'TopComb.QuotientJoin.toSphere_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.toSphere_injective

#check TopComb.QuotientJoin.sphereHomeomorph
/-- info: 'TopComb.QuotientJoin.sphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.sphereHomeomorph

#check TopComb.QuotientJoin.sphereHomeomorph_mk
/-- info: 'TopComb.QuotientJoin.sphereHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.sphereHomeomorph_mk
