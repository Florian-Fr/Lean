module

import TopComb.Cohomology.BorelEulerCone
import TopComb.Cohomology.BorelEulerCompact

/-! Axiom audit for cohomology spheres, Euler classes and degrees in tom Dieck,
*Transformation Groups*, Chapter III, Section 4. -/

#check @TopComb.BorelEuler.IsSphere.nonempty
/--
info: 'TopComb.BorelEuler.IsSphere.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.nonempty

#check @TopComb.BorelEuler.IsSphere.finite
/--
info: 'TopComb.BorelEuler.IsSphere.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.finite

#check @TopComb.BorelEuler.IsSphere.betti
/--
info: 'TopComb.BorelEuler.IsSphere.betti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.betti

#check @TopComb.BorelEuler.IsSphere.rank_reduced
/--
info: 'TopComb.BorelEuler.IsSphere.rank_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.rank_reduced

#check @TopComb.BorelEuler.IsSphere.exists_orientation
/--
info: 'TopComb.BorelEuler.IsSphere.exists_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.exists_orientation

#check @TopComb.BorelEuler.IsSphere.orientation
/--
info: 'TopComb.BorelEuler.IsSphere.orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.orientation

#check @TopComb.BorelEuler.fiber_baseClass
/--
info: 'TopComb.BorelEuler.fiber_baseClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.fiber_baseClass

#check @TopComb.BorelEuler.reducedFiber_apply
/--
info: 'TopComb.BorelEuler.reducedFiber_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.reducedFiber_apply

#check @TopComb.BorelEuler.ordinaryPull_unit
/--
info: 'TopComb.BorelEuler.ordinaryPull_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.ordinaryPull_unit

#check @TopComb.BorelEuler.borelPull_baseClass
/--
info: 'TopComb.BorelEuler.borelPull_baseClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.borelPull_baseClass

#check @TopComb.BorelEuler.fiber_borelPull
/--
info: 'TopComb.BorelEuler.fiber_borelPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.fiber_borelPull

#check @TopComb.BorelEuler.reducedPull_apply
/--
info: 'TopComb.BorelEuler.reducedPull_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.reducedPull_apply

#check @TopComb.BorelEuler.reducedBorelPull_apply
/--
info: 'TopComb.BorelEuler.reducedBorelPull_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.reducedBorelPull_apply

#check @TopComb.BorelEuler.reducedFiber_natural
/--
info: 'TopComb.BorelEuler.reducedFiber_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.reducedFiber_natural

#check @TopComb.BorelEuler.reducedBorelPull_comp
/--
info: 'TopComb.BorelEuler.reducedBorelPull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.reducedBorelPull_comp

#check @TopComb.BorelEuler.degree_spec
/--
info: 'TopComb.BorelEuler.degree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_spec

#check @TopComb.BorelEuler.rank_reducedBorel
/--
info: 'TopComb.BorelEuler.rank_reducedBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.rank_reducedBorel

#check @TopComb.BorelEuler.SphereAction.le
/--
info: 'TopComb.BorelEuler.SphereAction.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.le

#check @TopComb.BorelEuler.SphereAction.betti_eq
/--
info: 'TopComb.BorelEuler.SphereAction.betti_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.betti_eq

#check @TopComb.BorelEuler.SphereAction.fiber_surjective
/--
info: 'TopComb.BorelEuler.SphereAction.fiber_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.fiber_surjective

#check @TopComb.BorelEuler.SphereAction.rankBorel
/--
info: 'TopComb.BorelEuler.SphereAction.rankBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.rankBorel

#check @TopComb.BorelEuler.SphereAction.rankFixedBorel
/--
info: 'TopComb.BorelEuler.SphereAction.rankFixedBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.rankFixedBorel

#check @TopComb.BorelEuler.SphereAction.rankReducedBorel
/--
info: 'TopComb.BorelEuler.SphereAction.rankReducedBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.rankReducedBorel

#check @TopComb.BorelEuler.SphereAction.rankFixedReducedBorel
/--
info: 'TopComb.BorelEuler.SphereAction.rankFixedReducedBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.rankFixedReducedBorel

#check @TopComb.BorelEuler.SphereAction.reducedFiber_bijective
/--
info: 'TopComb.BorelEuler.SphereAction.reducedFiber_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.reducedFiber_bijective

#check @TopComb.BorelEuler.SphereAction.restriction_bijective
/--
info: 'TopComb.BorelEuler.SphereAction.restriction_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.restriction_bijective

#check @TopComb.BorelEuler.SphereAction.reducedRestriction_bijective
/--
info: 'TopComb.BorelEuler.SphereAction.reducedRestriction_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.reducedRestriction_bijective

#check @TopComb.BorelEuler.SphereAction.thom_spec
/--
info: 'TopComb.BorelEuler.SphereAction.thom_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.thom_spec

#check @TopComb.BorelEuler.fiber_fromFiber
/--
info: 'TopComb.BorelEuler.fiber_fromFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.fiber_fromFiber

#check @TopComb.BorelEuler.SphereAction.bijective_inclusion
/--
info: 'TopComb.BorelEuler.SphereAction.bijective_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.bijective_inclusion

#check @TopComb.BorelEuler.thom_natural
/--
info: 'TopComb.BorelEuler.thom_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.thom_natural

#check @TopComb.BorelEuler.external_natural
/--
info: 'TopComb.BorelEuler.external_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.external_natural

#check @TopComb.BorelEuler.extract_contract_base
/--
info: 'TopComb.BorelEuler.extract_contract_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.extract_contract_base

#check @TopComb.BorelEuler.injective_externalCoeff
/--
info: 'TopComb.BorelEuler.injective_externalCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.injective_externalCoeff

#check @TopComb.BorelEuler.fixedThomEquiv
/--
info: 'TopComb.BorelEuler.fixedThomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.fixedThomEquiv

#check @TopComb.BorelEuler.euler_spec
/--
info: 'TopComb.BorelEuler.euler_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.euler_spec

#check @TopComb.BorelEuler.euler_unique
/--
info: 'TopComb.BorelEuler.euler_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.euler_unique

#check @TopComb.BorelEuler.euler_ne_zero
/--
info: 'TopComb.BorelEuler.euler_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.euler_ne_zero

#check @TopComb.BorelEuler.restriction_natural
/--
info: 'TopComb.BorelEuler.restriction_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.restriction_natural

#check @TopComb.BorelEuler.degree_formula
/--
info: 'TopComb.BorelEuler.degree_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_formula

#check @TopComb.BorelEuler.degree_ne_zero_iff
/--
info: 'TopComb.BorelEuler.degree_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_ne_zero_iff

#check @TopComb.BorelEuler.degree_eq_of_euler_eq
/--
info: 'TopComb.BorelEuler.degree_eq_of_euler_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_eq_of_euler_eq

#check @TopComb.BorelEuler.degree_eq_two
/--
info: 'TopComb.BorelEuler.degree_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_eq_two

#check @TopComb.BorelEuler.negligible_iff
/--
info: 'TopComb.BorelEuler.negligible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.negligible_iff

#check @TopComb.BorelEuler.IsSphere.negligible_below
/--
info: 'TopComb.BorelEuler.IsSphere.negligible_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.negligible_below

#check @TopComb.BorelEuler.IsSphere.translate_eq
/--
info: 'TopComb.BorelEuler.IsSphere.translate_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.translate_eq

#check @TopComb.BorelEuler.IsSphere.negligible_difference
/--
info: 'TopComb.BorelEuler.IsSphere.negligible_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.negligible_difference

#check @TopComb.BorelEuler.transgresses_iff_connects
/--
info: 'TopComb.BorelEuler.transgresses_iff_connects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgresses_iff_connects

#check @TopComb.BorelEuler.transgresses_zero_iff
/--
info: 'TopComb.BorelEuler.transgresses_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgresses_zero_iff

#check @TopComb.BorelEuler.transgresses.pull
/--
info: 'TopComb.BorelEuler.transgresses.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgresses.pull

#check @TopComb.BorelEuler.IsSphere.exists_tail
/--
info: 'TopComb.BorelEuler.IsSphere.exists_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.exists_tail

#check @TopComb.BorelEuler.IsSphere.tail_eq_zero
/--
info: 'TopComb.BorelEuler.IsSphere.tail_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.tail_eq_zero

#check @TopComb.BorelEuler.IsSphere.has_transgression
/--
info: 'TopComb.BorelEuler.IsSphere.has_transgression' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.has_transgression

#check @TopComb.BorelEuler.Transgression.sub
/--
info: 'TopComb.BorelEuler.Transgression.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Transgression.sub

#check @TopComb.BorelEuler.Transgression.smul
/--
info: 'TopComb.BorelEuler.Transgression.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Transgression.smul

#check @TopComb.BorelEuler.Transgression.pull
/--
info: 'TopComb.BorelEuler.Transgression.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Transgression.pull

#check @TopComb.BorelEuler.transgression_unique
/--
info: 'TopComb.BorelEuler.transgression_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_unique

#check @TopComb.BorelEuler.transgression_spec
/--
info: 'TopComb.BorelEuler.transgression_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_spec

#check @TopComb.BorelEuler.transgression_natural
/--
info: 'TopComb.BorelEuler.transgression_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_natural

#check @TopComb.BorelEuler.transgression_smul
/--
info: 'TopComb.BorelEuler.transgression_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_smul

#check @TopComb.BorelEuler.lift_ordinary_of_transgression_zero
/--
info: 'TopComb.BorelEuler.lift_ordinary_of_transgression_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.lift_ordinary_of_transgression_zero

#check @TopComb.BorelEuler.surjective_of_transgression_zero
/--
info: 'TopComb.BorelEuler.surjective_of_transgression_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.surjective_of_transgression_zero

#check @TopComb.BorelEuler.transgression_ne_zero_of_vanishing
/--
info: 'TopComb.BorelEuler.transgression_ne_zero_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_ne_zero_of_vanishing

#check @TopComb.BorelEuler.vanishing_of_finiteType
/--
info: 'TopComb.BorelEuler.vanishing_of_finiteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.vanishing_of_finiteType

#check @TopComb.BorelEuler.exists_universal_primitive
/--
info: 'TopComb.BorelEuler.exists_universal_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.exists_universal_primitive

#check @TopComb.BorelEuler.exists_universal
/--
info: 'TopComb.BorelEuler.exists_universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.exists_universal

#check @TopComb.BorelEuler.class_zero_of_transgresses_zero
/--
info: 'TopComb.BorelEuler.class_zero_of_transgresses_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.class_zero_of_transgresses_zero

#check @TopComb.BorelEuler.Universal.unique
/--
info: 'TopComb.BorelEuler.Universal.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Universal.unique

#check @TopComb.BorelEuler.Universal.smul
/--
info: 'TopComb.BorelEuler.Universal.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Universal.smul

#check @TopComb.BorelEuler.transgresses_closed_EG
/--
info: 'TopComb.BorelEuler.transgresses_closed_EG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgresses_closed_EG

#check @TopComb.BorelEuler.Universal.ne_zero
/--
info: 'TopComb.BorelEuler.Universal.ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.Universal.ne_zero

#check @TopComb.BorelEuler.universalGenerator_spec
/--
info: 'TopComb.BorelEuler.universalGenerator_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.universalGenerator_spec

#check @TopComb.BorelEuler.universalGenerator_ne_zero
/--
info: 'TopComb.BorelEuler.universalGenerator_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.universalGenerator_ne_zero

#check @TopComb.BorelEuler.freeEuler_spec
/--
info: 'TopComb.BorelEuler.freeEuler_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.freeEuler_spec

#check @TopComb.BorelEuler.baseClass_freeEuler
/--
info: 'TopComb.BorelEuler.baseClass_freeEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.baseClass_freeEuler

#check @TopComb.BorelEuler.freeEuler_ne_zero
/--
info: 'TopComb.BorelEuler.freeEuler_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.freeEuler_ne_zero

#check @TopComb.BorelEuler.freeEuler_degree_formula
/--
info: 'TopComb.BorelEuler.freeEuler_degree_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.freeEuler_degree_formula

#check @TopComb.BorelEuler.degree_ne_zero_free
/--
info: 'TopComb.BorelEuler.degree_ne_zero_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_ne_zero_free

#check @TopComb.BorelEuler.disjoint_neighborhood
/--
info: 'TopComb.BorelEuler.disjoint_neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.disjoint_neighborhood

#check @TopComb.BorelEuler.exists_orbit_neighborhood
/--
info: 'TopComb.BorelEuler.exists_orbit_neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.exists_orbit_neighborhood

#check @TopComb.BorelEuler.finiteType_of_free
/--
info: 'TopComb.BorelEuler.finiteType_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.finiteType_of_free

#check @TopComb.BorelEuler.finiteType_of_empty_fixed
/--
info: 'TopComb.BorelEuler.finiteType_of_empty_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.finiteType_of_empty_fixed

#check @TopComb.BorelEuler.degree_ne_zero_of_empty_fixed
/--
info: 'TopComb.BorelEuler.degree_ne_zero_of_empty_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.degree_ne_zero_of_empty_fixed

#check @TopComb.BorelEuler.coneBase_bijective
/--
info: 'TopComb.BorelEuler.coneBase_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.coneBase_bijective

#check @TopComb.BorelEuler.coneBase_restrict
/--
info: 'TopComb.BorelEuler.coneBase_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.coneBase_restrict

#check @TopComb.BorelEuler.ker_delta
/--
info: 'TopComb.BorelEuler.ker_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.ker_delta

#check @TopComb.BorelEuler.delta_surjective
/--
info: 'TopComb.BorelEuler.delta_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.delta_surjective

#check @TopComb.BorelEuler.suspend_apply
/--
info: 'TopComb.BorelEuler.suspend_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.suspend_apply

#check @TopComb.BorelEuler.suspend_bijective
/--
info: 'TopComb.BorelEuler.suspend_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.suspend_bijective

#check @TopComb.BorelEuler.delta_action
/--
info: 'TopComb.BorelEuler.delta_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.delta_action

#check @TopComb.BorelEuler.suspend_action
/--
info: 'TopComb.BorelEuler.suspend_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.suspend_action

#check @TopComb.BorelEuler.conePull_suspend
/--
info: 'TopComb.BorelEuler.conePull_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.conePull_suspend

#check @TopComb.BorelEuler.suspend_external
/--
info: 'TopComb.BorelEuler.suspend_external' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.suspend_external

#check @TopComb.BorelEuler.relativeThom
/--
info: 'TopComb.BorelEuler.relativeThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.relativeThom

#check @TopComb.BorelEuler.relativeThom_restrict
/--
info: 'TopComb.BorelEuler.relativeThom_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.relativeThom_restrict

#check @TopComb.BorelEuler.relativeThom_degree
/--
info: 'TopComb.BorelEuler.relativeThom_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.relativeThom_degree

#check @TopComb.BorelEuler.freeEuler_relative
/--
info: 'TopComb.BorelEuler.freeEuler_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.freeEuler_relative
