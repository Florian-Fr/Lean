module

import TopComb.TransformationGroups.BrieskornQuotients.FixedSetCohomology

/-! # Axiom audit of the library: orbit spaces of Brieskorn varieties

Prints the main statements on the orbit space `X = (W_{p,q}^{4n+1} - U)/S¹` and the fixed set of
`ℤ_p` on it (Bredon, *Introduction to Compact Transformation Groups*, pp. 391-392) and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/BrieskornQuotients.lean`. -/

#check TopComb.Cech.CircleQuotient.groupMap_euler
/-- info: 'TopComb.Cech.CircleQuotient.groupMap_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.groupMap_euler

#check TopComb.Cech.CircleQuotient.isTruncatedGenerator_euler
/-- info: 'TopComb.Cech.CircleQuotient.isTruncatedGenerator_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.isTruncatedGenerator_euler

#check TopComb.Cech.CircleQuotient.exists_generator
/-- info: 'TopComb.Cech.CircleQuotient.exists_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.exists_generator

#check TopComb.Cech.CircleQuotient.exists_algEquiv
/-- info: 'TopComb.Cech.CircleQuotient.exists_algEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.exists_algEquiv

#check TopComb.Cech.CircleQuotient.exists_restriction_degree
/-- info: 'TopComb.Cech.CircleQuotient.exists_restriction_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.exists_restriction_degree

#check TopComb.Cech.CircleQuotient.exists_algEquiv_of_restriction
/-- info: 'TopComb.Cech.CircleQuotient.exists_algEquiv_of_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.exists_algEquiv_of_restriction

#check TopComb.Cech.CircleQuotient.bijective_restriction
/-- info: 'TopComb.Cech.CircleQuotient.bijective_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleQuotient.bijective_restriction

#check TopComb.exists_algEquiv_brieskornIdeal
/-- info: 'TopComb.exists_algEquiv_brieskornIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_algEquiv_brieskornIdeal

#check TopComb.Cech.isIntCohomologySphere_compl_tube
/-- info: 'TopComb.Cech.isIntCohomologySphere_compl_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_compl_tube

#check TopComb.Cech.subsingleton_modCohomology_of_divisible
/-- info: 'TopComb.Cech.subsingleton_modCohomology_of_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCohomology_of_divisible

#check TopComb.cohomology_brieskorn_of_even
/-- info: 'TopComb.cohomology_brieskorn_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_brieskorn_of_even

#check TopComb.isIntCohomologySphere_brieskorn_of_odd
/-- info: 'TopComb.isIntCohomologySphere_brieskorn_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_brieskorn_of_odd

#check TopComb.RotVariety.smul_eq_self_iff
/-- info: 'TopComb.RotVariety.smul_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.smul_eq_self_iff

#check TopComb.RotVariety.isIntCohomologySphere
/-- info: 'TopComb.RotVariety.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.isIntCohomologySphere

#check TopComb.RotVariety.cohomology_groups
/-- info: 'TopComb.RotVariety.cohomology_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.cohomology_groups

#check TopComb.RotVariety.exists_tubeHomeomorph
/-- info: 'TopComb.RotVariety.exists_tubeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.exists_tubeHomeomorph

#check TopComb.RotVariety.nonempty_fixedCircle_homeomorph
/-- info: 'TopComb.RotVariety.nonempty_fixedCircle_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.nonempty_fixedCircle_homeomorph

#check TopComb.RotVariety.fixedPoints_roots
/-- info: 'TopComb.RotVariety.fixedPoints_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.fixedPoints_roots

#check TopComb.RotVariety.exists_isInvariantTube
/-- info: 'TopComb.RotVariety.exists_isInvariantTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.exists_isInvariantTube

#check TopComb.RotVariety.fixedHomeomorph
/-- info: 'TopComb.RotVariety.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.fixedHomeomorph

#check TopComb.RotVariety.isIntCohomologySphere_compl
/-- info: 'TopComb.RotVariety.isIntCohomologySphere_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.isIntCohomologySphere_compl

#check TopComb.RotVariety.exists_integral_rings
/-- info: 'TopComb.RotVariety.exists_integral_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.exists_integral_rings

#check TopComb.RotVariety.exists_restriction_eq
/-- info: 'TopComb.RotVariety.exists_restriction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.exists_restriction_eq

#check TopComb.RotVariety.exists_restriction_eq_mul
/-- info: 'TopComb.RotVariety.exists_restriction_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.exists_restriction_eq_mul

#check TopComb.RotVariety.restriction_eq_mul_or_neg
/-- info: 'TopComb.RotVariety.restriction_eq_mul_or_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.restriction_eq_mul_or_neg

#check TopComb.RotVariety.bijective_restriction_mod
/-- info: 'TopComb.RotVariety.bijective_restriction_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.bijective_restriction_mod

#check TopComb.RotVariety.isCohomologyProjectiveSpace_mod
/-- info: 'TopComb.RotVariety.isCohomologyProjectiveSpace_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotVariety.isCohomologyProjectiveSpace_mod
