module

import TopComb.ConstructibleComplexes.Overview

/-! # Axiom audit of the library: constructible complexes and coefficients

Prints the principal statements of `TopComb/ConstructibleComplexes` (the topology of constructible
complexes, and acyclicity and the Cohen–Macaulay property for different coefficients) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ConstructibleComplexes.lean`. -/

#check TopComb.ConstructibleComplexes.isConnBelow_poly_sup_of_small
/--
info: 'TopComb.ConstructibleComplexes.isConnBelow_poly_sup_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.isConnBelow_poly_sup_of_small

#check TopComb.IsConstructible.isConnBelow_poly
/--
info: 'TopComb.IsConstructible.isConnBelow_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isConnBelow_poly

#check TopComb.IsConstructible.link
/--
info: 'TopComb.IsConstructible.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.link

#check TopComb.IsConstructible.isHomotopyCohenMacaulay
/--
info: 'TopComb.IsConstructible.isHomotopyCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isHomotopyCohenMacaulay

#check TopComb.IsConstructible.isCohenMacaulay
/--
info: 'TopComb.IsConstructible.isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCohenMacaulay

#check TopComb.IsConstructible.isAcyclicBelow
/--
info: 'TopComb.IsConstructible.isAcyclicBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isAcyclicBelow

#check TopComb.ConstructibleComplexes.isConstructible_comap
/--
info: 'TopComb.ConstructibleComplexes.isConstructible_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.isConstructible_comap

#check TopComb.ConstructibleComplexes.isConstructible_map_iff
/--
info: 'TopComb.ConstructibleComplexes.isConstructible_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.isConstructible_map_iff

#check TopComb.isConstructible_one_iff
/--
info: 'TopComb.isConstructible_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConstructible_one_iff

#check TopComb.IsConstructible.nonempty_homotopyEquiv_sphereBouquet
/--
info: 'TopComb.IsConstructible.nonempty_homotopyEquiv_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.nonempty_homotopyEquiv_sphereBouquet

#check TopComb.IsConstructible.isCombinatorialBall_or_isCombinatorialSphere
/--
info: 'TopComb.IsConstructible.isCombinatorialBall_or_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCombinatorialBall_or_isCombinatorialSphere

#check TopComb.IsConstructible.isCombinatorialSphere
/--
info: 'TopComb.IsConstructible.isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCombinatorialSphere

#check TopComb.IsConstructible.isCombinatorialBall
/--
info: 'TopComb.IsConstructible.isCombinatorialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCombinatorialBall

#check TopComb.IsConstructible.isCombinatorialSphere_iff
/--
info: 'TopComb.IsConstructible.isCombinatorialSphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCombinatorialSphere_iff

#check TopComb.IsConstructible.isCombinatorialSphere_of_isClosedWeakPseudomanifold
/--
info: 'TopComb.IsConstructible.isCombinatorialSphere_of_isClosedWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isCombinatorialSphere_of_isClosedWeakPseudomanifold

#check TopComb.IsConstructible.isPLSphere
/--
info: 'TopComb.IsConstructible.isPLSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isPLSphere

#check TopComb.IsConstructible.isPLBall
/--
info: 'TopComb.IsConstructible.isPLBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isPLBall

#check TopComb.IsConstructible.nonempty_homeomorph_sphere
/--
info: 'TopComb.IsConstructible.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.nonempty_homeomorph_sphere

#check TopComb.IsConstructible.nonempty_homeomorph_closedBall
/--
info: 'TopComb.IsConstructible.nonempty_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.nonempty_homeomorph_closedBall

#check TopComb.ConstructibleComplexes.nonempty_homeomorph_sphere_Ioo
/--
info: 'TopComb.ConstructibleComplexes.nonempty_homeomorph_sphere_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.nonempty_homeomorph_sphere_Ioo

#check TopComb.ConstructibleComplexes.exists_regular_sphereWedge_of_isThinPoset
/--
info: 'TopComb.ConstructibleComplexes.exists_regular_sphereWedge_of_isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.exists_regular_sphereWedge_of_isThinPoset

#check TopComb.ConstructibleComplexes.exists_regular_sphere_of_isThinPoset
/--
info: 'TopComb.ConstructibleComplexes.exists_regular_sphere_of_isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConstructibleComplexes.exists_regular_sphere_of_isThinPoset

#check TopComb.Coefficients.exists_smul_eq_bd
/--
info: 'TopComb.Coefficients.exists_smul_eq_bd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.exists_smul_eq_bd

#check TopComb.Coefficients.acyc_fractionRing
/--
info: 'TopComb.Coefficients.acyc_fractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.acyc_fractionRing

#check TopComb.Coefficients.acyc_of_forall_isMaximal
/--
info: 'TopComb.Coefficients.acyc_of_forall_isMaximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.acyc_of_forall_isMaximal

#check TopComb.Coefficients.isAcyclicBelow_iff_of_algebra
/--
info: 'TopComb.Coefficients.isAcyclicBelow_iff_of_algebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_iff_of_algebra

#check TopComb.Coefficients.isAcyclicBelow_iff_of_charP
/--
info: 'TopComb.Coefficients.isAcyclicBelow_iff_of_charP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_iff_of_charP

#check TopComb.Coefficients.isAcyclicBelow_iff_forall_isMaximal
/--
info: 'TopComb.Coefficients.isAcyclicBelow_iff_forall_isMaximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_iff_forall_isMaximal

#check TopComb.Coefficients.isAcyclicBelow_int_iff
/--
info: 'TopComb.Coefficients.isAcyclicBelow_int_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_int_iff

#check TopComb.IsAcyclicBelow.of_field
/--
info: 'TopComb.IsAcyclicBelow.of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.of_field

#check TopComb.Coefficients.isCohenMacaulay_iff_of_algebra
/--
info: 'TopComb.Coefficients.isCohenMacaulay_iff_of_algebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_iff_of_algebra

#check TopComb.Coefficients.isCohenMacaulay_iff_of_charP
/--
info: 'TopComb.Coefficients.isCohenMacaulay_iff_of_charP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_iff_of_charP

#check TopComb.Coefficients.isCohenMacaulay_iff_forall_isMaximal
/--
info: 'TopComb.Coefficients.isCohenMacaulay_iff_forall_isMaximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_iff_forall_isMaximal

#check TopComb.Coefficients.isCohenMacaulay_int_iff
/--
info: 'TopComb.Coefficients.isCohenMacaulay_int_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_int_iff

#check TopComb.IsCohenMacaulay.of_field
/--
info: 'TopComb.IsCohenMacaulay.of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.of_field

#check TopComb.Coefficients.isCohenMacaulay_iff_of_homologyManifold
/--
info: 'TopComb.Coefficients.isCohenMacaulay_iff_of_homologyManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_iff_of_homologyManifold

#check TopComb.Coefficients.isHomologyAcyclicBelow_realProjectiveSpace_iff
/--
info: 'TopComb.Coefficients.isHomologyAcyclicBelow_realProjectiveSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isHomologyAcyclicBelow_realProjectiveSpace_iff

#check TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace

#check TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even
/--
info: 'TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even

#check TopComb.Coefficients.isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace

#check TopComb.Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace

#check TopComb.Coefficients.not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace

#check TopComb.Coefficients.not_isConstructible_of_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.not_isConstructible_of_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.not_isConstructible_of_homeomorph_realProjectiveSpace

#check TopComb.Coefficients.nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace
/--
info: 'TopComb.Coefficients.nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coefficients.nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace
