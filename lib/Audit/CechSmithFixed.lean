module

import TopComb.Cech.SmithFixed

/-!
# Axiom audit for the cohomology Smith sequence with the fixed term `Ȟ(X^G, A^G)`

`Cech/SmithFixed.lean`: the sequence (7.5) of Bredon, *Introduction to Compact Transformation
Groups* (p. 143), with the fixed term identified by Theorem III.6.6. Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.fixedPointsCohomology

/--
info: 'TopComb.Cech.fixedPointsCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsCohomology

#check @TopComb.Cech.smithFixedProdEquiv

/--
info: 'TopComb.Cech.smithFixedProdEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithFixedProdEquiv

#check @TopComb.Cech.smithCohomologyFixedInclusion

/--
info: 'TopComb.Cech.smithCohomologyFixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedInclusion

#check @TopComb.Cech.smithCohomologyFixedConnecting

/--
info: 'TopComb.Cech.smithCohomologyFixedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedConnecting

#check @TopComb.Cech.exact_smithCohomologyProjection_fixedInclusion

/--
info: 'TopComb.Cech.exact_smithCohomologyProjection_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyProjection_fixedInclusion

#check @TopComb.Cech.exact_smithCohomologyFixedInclusion_connecting

/--
info: 'TopComb.Cech.exact_smithCohomologyFixedInclusion_connecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyFixedInclusion_connecting

#check @TopComb.Cech.exact_smithCohomologyFixedConnecting_projection

/--
info: 'TopComb.Cech.exact_smithCohomologyFixedConnecting_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyFixedConnecting_projection
