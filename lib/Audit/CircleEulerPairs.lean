module

import TopComb.ClassifyingSpaces.CircleActions.EulerClass
import TopComb.ClassifyingSpaces.CircleActions.EulerComplexes
import TopComb.ClassifyingSpaces.CircleActions.SpecializationModules
import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
import TopComb.ClassifyingSpaces.CircleActions.CirclePairs
import TopComb.ClassifyingSpaces.CircleActions.PairSpecialization

/-! Checks for Euler classes of circle actions and for the Borel cohomology of pairs. -/

/-! ### `TopComb.ClassifyingSpaces.CircleActions.EulerClass` -/

#check @TopComb.CircleEuler.fixedInclusion

/-- info: 'TopComb.CircleEuler.fixedInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.fixedInclusion

#check @TopComb.CircleEuler.borelInduced_fixedInclusion

/-- info: 'TopComb.CircleEuler.borelInduced_fixedInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.borelInduced_fixedInclusion

#check @TopComb.CircleEuler.nonempty_fixedPoints_fixedSet

/-- info: 'TopComb.CircleEuler.nonempty_fixedPoints_fixedSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.nonempty_fixedPoints_fixedSet

#check @TopComb.CircleEuler.nonempty_fixedPoints_of_fixedSet

/-- info: 'TopComb.CircleEuler.nonempty_fixedPoints_of_fixedSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.nonempty_fixedPoints_of_fixedSet

#check @TopComb.CircleEuler.restriction_natural

/-- info: 'TopComb.CircleEuler.restriction_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.restriction_natural

#check @TopComb.CircleEuler.SphereAction

/-- info: 'TopComb.CircleEuler.SphereAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction

#check @TopComb.CircleEuler.SphereAction.nonempty

/-- info: 'TopComb.CircleEuler.SphereAction.nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.nonempty

#check @TopComb.CircleEuler.SphereAction.nonempty_fixed

/-- info: 'TopComb.CircleEuler.SphereAction.nonempty_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.nonempty_fixed

#check @TopComb.CircleEuler.SphereAction.injective_borelPull

/-- info: 'TopComb.CircleEuler.SphereAction.injective_borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.injective_borelPull

#check @TopComb.CircleEuler.SphereAction.injective_reducedBorelPull

/-- info: 'TopComb.CircleEuler.SphereAction.injective_reducedBorelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.injective_reducedBorelPull

#check @TopComb.CircleEuler.SphereAction.le

/-- info: 'TopComb.CircleEuler.SphereAction.le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.le

#check @TopComb.CircleEuler.SphereAction.bijective_restriction

/-- info: 'TopComb.CircleEuler.SphereAction.bijective_restriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.bijective_restriction

#check @TopComb.CircleEuler.SphereAction.thom_fixed_ne_zero

/-- info: 'TopComb.CircleEuler.SphereAction.thom_fixed_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.thom_fixed_ne_zero

#check @TopComb.CircleEuler.euler

/-- info: 'TopComb.CircleEuler.euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.euler

#check @TopComb.CircleEuler.euler_spec

/-- info: 'TopComb.CircleEuler.euler_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.euler_spec

#check @TopComb.CircleEuler.eq_euler

/-- info: 'TopComb.CircleEuler.eq_euler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.eq_euler

#check @TopComb.CircleEuler.euler_ne_zero

/-- info: 'TopComb.CircleEuler.euler_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.euler_ne_zero

#check @TopComb.CircleEuler.SphereAction.even_sub

/-- info: 'TopComb.CircleEuler.SphereAction.even_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.SphereAction.even_sub

#check @TopComb.CircleEuler.degree_formula

/-- info: 'TopComb.CircleEuler.degree_formula' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.degree_formula

#check @TopComb.CircleEuler.degree_ne_zero_iff

/-- info: 'TopComb.CircleEuler.degree_ne_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.degree_ne_zero_iff

#check @TopComb.CircleEuler.exists_baseClass_pow_eq_zero

/-- info: 'TopComb.CircleEuler.exists_baseClass_pow_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exists_baseClass_pow_eq_zero

#check @TopComb.CircleEuler.baseClass_pow_eq_zero_of_map

/-- info: 'TopComb.CircleEuler.baseClass_pow_eq_zero_of_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseClass_pow_eq_zero_of_map

#check @TopComb.CircleEuler.IsSphere.subsingleton_borelGroup

/-- info: 'TopComb.CircleEuler.IsSphere.subsingleton_borelGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.subsingleton_borelGroup

#check @TopComb.CircleEuler.IsSphere.ne_zero

/-- info: 'TopComb.CircleEuler.IsSphere.ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.ne_zero

#check @TopComb.CircleEuler.IsSphere.bijective_gysinDelta

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_gysinDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_gysinDelta

#check @TopComb.CircleEuler.IsSphere.finrank_borelGroup

/-- info: 'TopComb.CircleEuler.IsSphere.finrank_borelGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.finrank_borelGroup

#check @TopComb.CircleEuler.IsSphere.odd

/-- info: 'TopComb.CircleEuler.IsSphere.odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.odd

#check @TopComb.CircleEuler.IsSphere.bijective_basePull

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_basePull

#check @TopComb.CircleEuler.IsSphere.succ_eq

/-- info: 'TopComb.CircleEuler.IsSphere.succ_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.succ_eq

#check @TopComb.CircleEuler.IsSphere.bijective_cupRight_circleChern

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_cupRight_circleChern' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_cupRight_circleChern

#check @TopComb.CircleEuler.IsSphere.freeEuler

/-- info: 'TopComb.CircleEuler.IsSphere.freeEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.freeEuler

#check @TopComb.CircleEuler.IsSphere.freeEuler_spec

/-- info: 'TopComb.CircleEuler.IsSphere.freeEuler_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.freeEuler_spec

#check @TopComb.CircleEuler.IsSphere.basePull_freeEuler

/-- info: 'TopComb.CircleEuler.IsSphere.basePull_freeEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.basePull_freeEuler

#check @TopComb.CircleEuler.IsSphere.freeEuler_ne_zero

/-- info: 'TopComb.CircleEuler.IsSphere.freeEuler_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.freeEuler_ne_zero

#check @TopComb.CircleEuler.IsSphere.freeEuler_natural

/-- info: 'TopComb.CircleEuler.IsSphere.freeEuler_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.freeEuler_natural

#check @TopComb.CircleEuler.IsSphere.freeEuler_degree

/-- info: 'TopComb.CircleEuler.IsSphere.freeEuler_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.freeEuler_degree

#check @TopComb.CircleEuler.IsSphere.degree_ne_zero

/-- info: 'TopComb.CircleEuler.IsSphere.degree_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.degree_ne_zero

/-! ### `TopComb.ClassifyingSpaces.CircleActions.EulerComplexes` -/

#check @TopComb.CircleEuler.sphereAction_of_complex

/-- info: 'TopComb.CircleEuler.sphereAction_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.sphereAction_of_complex

#check @TopComb.CircleEuler.exists_baseClass_pow_eq_zero_of_complex

/-- info: 'TopComb.CircleEuler.exists_baseClass_pow_eq_zero_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exists_baseClass_pow_eq_zero_of_complex

/-! ### `TopComb.ClassifyingSpaces.CircleActions.SpecializationModules` -/

#check @TopComb.PowerLocalIsoAt

/-- info: 'TopComb.PowerLocalIsoAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerLocalIsoAt

#check @TopComb.PowerLocalIso

/-- info: 'TopComb.PowerLocalIso' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerLocalIso

#check @TopComb.PowerLocalIsoAt.mono

/-- info: 'TopComb.PowerLocalIsoAt.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerLocalIsoAt.mono

#check @TopComb.PowerLocalIso.comp_bijective

/-- info: 'TopComb.PowerLocalIso.comp_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerLocalIso.comp_bijective

#check @TopComb.powerLocalIsoAt_zero_iff

/-- info: 'TopComb.powerLocalIsoAt_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerLocalIsoAt_zero_iff

#check @TopComb.exact_mapRange

/-- info: 'TopComb.exact_mapRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_mapRange

#check @TopComb.ExactTriangle

/-- info: 'TopComb.ExactTriangle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTriangle

#check @TopComb.ExactTriangle.powerLocalIsoAt

/-- info: 'TopComb.ExactTriangle.powerLocalIsoAt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTriangle.powerLocalIsoAt

#check @TopComb.ExactTriangle.powerLocalIso

/-- info: 'TopComb.ExactTriangle.powerLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTriangle.powerLocalIso

#check @TopComb.ExactTriangle.bijective

/-- info: 'TopComb.ExactTriangle.bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTriangle.bijective

#check @TopComb.ExactTriangle.finsupp

/-- info: 'TopComb.ExactTriangle.finsupp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTriangle.finsupp

#check @TopComb.powerSum

/-- info: 'TopComb.powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSum

#check @TopComb.powerSum_single

/-- info: 'TopComb.powerSum_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSum_single

#check @TopComb.powerSum_mapRange

/-- info: 'TopComb.powerSum_mapRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSum_mapRange

#check @TopComb.specialize

/-- info: 'TopComb.specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize

#check @TopComb.specialize_smul_apply

/-- info: 'TopComb.specialize_smul_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_smul_apply

#check @TopComb.specialize_apply

/-- info: 'TopComb.specialize_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_apply

#check @TopComb.powerSum_induction

/-- info: 'TopComb.powerSum_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSum_induction

#check @TopComb.specialize_smul

/-- info: 'TopComb.specialize_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_smul

#check @TopComb.exists_eq_add_specialize

/-- info: 'TopComb.exists_eq_add_specialize' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_add_specialize

#check @TopComb.specialize_eq_zero_iff

/-- info: 'TopComb.specialize_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_eq_zero_iff

#check @TopComb.specialize_natural

/-- info: 'TopComb.specialize_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_natural

#check @TopComb.specialize_of_powerLocalIso

/-- info: 'TopComb.specialize_of_powerLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialize_of_powerLocalIso

/-! ### `TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule` -/

#check @TopComb.PairCohomology.Group

/-- info: 'TopComb.PairCohomology.Group' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.Group

#check @TopComb.PairCohomology.Total

/-- info: 'TopComb.PairCohomology.Total' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.Total

#check @TopComb.PairCohomology.of

/-- info: 'TopComb.PairCohomology.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.of

#check @TopComb.PairCohomology.cup

/-- info: 'TopComb.PairCohomology.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.cup

#check @TopComb.PairCohomology.cup_assoc

/-- info: 'TopComb.PairCohomology.cup_assoc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.cup_assoc

#check @TopComb.PairCohomology.cup_one

/-- info: 'TopComb.PairCohomology.cup_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.cup_one

#check @TopComb.PairCohomology.gradedMk_cup

/-- info: 'TopComb.PairCohomology.gradedMk_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.gradedMk_cup

#check @TopComb.PairCohomology.gmodule

/-- info: 'TopComb.PairCohomology.gmodule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.gmodule

#check @TopComb.PairCohomology.cohomologyOf_smul_of

/-- info: 'TopComb.PairCohomology.cohomologyOf_smul_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.cohomologyOf_smul_of

#check @TopComb.PairCohomology.scalarTower

/-- info: 'TopComb.PairCohomology.scalarTower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.scalarTower

#check @TopComb.PairCohomology.smulCommClass

/-- info: 'TopComb.PairCohomology.smulCommClass' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.smulCommClass

#check @TopComb.PairCohomology.forget

/-- info: 'TopComb.PairCohomology.forget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.forget

#check @TopComb.PairCohomology.delta

/-- info: 'TopComb.PairCohomology.delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.delta

#check @TopComb.PairCohomology.forget_of

/-- info: 'TopComb.PairCohomology.forget_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.forget_of

#check @TopComb.PairCohomology.delta_of

/-- info: 'TopComb.PairCohomology.delta_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.delta_of

#check @TopComb.PairCohomology.directSum_ext_apply

/-- info: 'TopComb.PairCohomology.directSum_ext_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.directSum_ext_apply

#check @TopComb.PairCohomology.forget_apply

/-- info: 'TopComb.PairCohomology.forget_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.forget_apply

#check @TopComb.PairCohomology.delta_apply_succ

/-- info: 'TopComb.PairCohomology.delta_apply_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.delta_apply_succ

#check @TopComb.PairCohomology.mem_range_of_components

/-- info: 'TopComb.PairCohomology.mem_range_of_components' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.mem_range_of_components

#check @TopComb.PairCohomology.exact_forget

/-- info: 'TopComb.PairCohomology.exact_forget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.exact_forget

#check @TopComb.PairCohomology.exact_restrict

/-- info: 'TopComb.PairCohomology.exact_restrict' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.exact_restrict

#check @TopComb.PairCohomology.exact_delta

/-- info: 'TopComb.PairCohomology.exact_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.exact_delta

#check @TopComb.PairCohomology.forget_smul

/-- info: 'TopComb.PairCohomology.forget_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.forget_smul

#check @TopComb.PairCohomology.smul_delta_of_even

/-- info: 'TopComb.PairCohomology.smul_delta_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.smul_delta_of_even

#check @TopComb.PairCohomology.smul_delta_of_odd_eq_zero

/-- info: 'TopComb.PairCohomology.smul_delta_of_odd_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.smul_delta_of_odd_eq_zero

#check @TopComb.PairCohomology.map

/-- info: 'TopComb.PairCohomology.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map

#check @TopComb.PairCohomology.map_of

/-- info: 'TopComb.PairCohomology.map_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map_of

#check @TopComb.PairCohomology.map_comp

/-- info: 'TopComb.PairCohomology.map_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map_comp

#check @TopComb.PairCohomology.forget_map

/-- info: 'TopComb.PairCohomology.forget_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.forget_map

#check @TopComb.PairCohomology.map_delta

/-- info: 'TopComb.PairCohomology.map_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map_delta

#check @TopComb.PairCohomology.map_smul_along

/-- info: 'TopComb.PairCohomology.map_smul_along' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map_smul_along

#check @TopComb.PairCohomology.map_smul_over

/-- info: 'TopComb.PairCohomology.map_smul_over' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairCohomology.map_smul_over

/-! ### `TopComb.ClassifyingSpaces.CircleActions.CirclePairs` -/

#check @TopComb.CirclePairs.restrictMap

/-- info: 'TopComb.CirclePairs.restrictMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.restrictMap

#check @TopComb.CirclePairs.underlyingPairMap

/-- info: 'TopComb.CirclePairs.underlyingPairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.underlyingPairMap

#check @TopComb.CirclePairs.borelPairMap

/-- info: 'TopComb.CirclePairs.borelPairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelPairMap

#check @TopComb.CirclePairs.borelPairMap_comp

/-- info: 'TopComb.CirclePairs.borelPairMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelPairMap_comp

#check @TopComb.CirclePairs.projectionPair

/-- info: 'TopComb.CirclePairs.projectionPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.projectionPair

#check @TopComb.CirclePairs.BaseRing

/-- info: 'TopComb.CirclePairs.BaseRing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.BaseRing

#check @TopComb.CirclePairs.chern

/-- info: 'TopComb.CirclePairs.chern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chern

#check @TopComb.CirclePairs.chern_pow_smul

/-- info: 'TopComb.CirclePairs.chern_pow_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chern_pow_smul

#check @TopComb.CirclePairs.chern_smul

/-- info: 'TopComb.CirclePairs.chern_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chern_smul

#check @TopComb.CirclePairs.pairScalar

/-- info: 'TopComb.CirclePairs.pairScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairScalar

#check @TopComb.CirclePairs.baseModule

/-- info: 'TopComb.CirclePairs.baseModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.baseModule

#check @TopComb.CirclePairs.baseModule_smul_def

/-- info: 'TopComb.CirclePairs.baseModule_smul_def' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.baseModule_smul_def

#check @TopComb.CirclePairs.baseModule_smulCommClass

/-- info: 'TopComb.CirclePairs.baseModule_smulCommClass' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.baseModule_smulCommClass

#check @TopComb.CirclePairs.pairForget

/-- info: 'TopComb.CirclePairs.pairForget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairForget

#check @TopComb.CirclePairs.pairDelta

/-- info: 'TopComb.CirclePairs.pairDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairDelta

#check @TopComb.CirclePairs.exact_pairForget

/-- info: 'TopComb.CirclePairs.exact_pairForget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exact_pairForget

#check @TopComb.CirclePairs.exact_pairRestrict

/-- info: 'TopComb.CirclePairs.exact_pairRestrict' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exact_pairRestrict

#check @TopComb.CirclePairs.exact_pairDelta

/-- info: 'TopComb.CirclePairs.exact_pairDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exact_pairDelta

#check @TopComb.CirclePairs.pairForget_smul

/-- info: 'TopComb.CirclePairs.pairForget_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairForget_smul

#check @TopComb.CirclePairs.pairDelta_smul

/-- info: 'TopComb.CirclePairs.pairDelta_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairDelta_smul

#check @TopComb.CirclePairs.cohomologyTriangle

/-- info: 'TopComb.CirclePairs.cohomologyTriangle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.cohomologyTriangle

#check @TopComb.CirclePairs.borelPull

/-- info: 'TopComb.CirclePairs.borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelPull

#check @TopComb.CirclePairs.borelTriangle

/-- info: 'TopComb.CirclePairs.borelTriangle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelTriangle

#check @TopComb.CirclePairs.borelPairMap_smul

/-- info: 'TopComb.CirclePairs.borelPairMap_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelPairMap_smul

#check @TopComb.CirclePairs.borelPairPull

/-- info: 'TopComb.CirclePairs.borelPairPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelPairPull

#check @TopComb.CirclePairs.powerLocalIso_borelPairPull

/-- info: 'TopComb.CirclePairs.powerLocalIso_borelPairPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.powerLocalIso_borelPairPull

#check @TopComb.CirclePairs.fixedInclusion_mem

/-- info: 'TopComb.CirclePairs.fixedInclusion_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fixedInclusion_mem

#check @TopComb.CirclePairs.fixedPairEquiv

/-- info: 'TopComb.CirclePairs.fixedPairEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fixedPairEquiv

#check @TopComb.CirclePairs.fixedPairEquivSymm

/-- info: 'TopComb.CirclePairs.fixedPairEquivSymm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fixedPairEquivSymm

#check @TopComb.CirclePairs.bijective_borelPull_fixedPairEquiv

/-- info: 'TopComb.CirclePairs.bijective_borelPull_fixedPairEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_borelPull_fixedPairEquiv

#check @TopComb.CirclePairs.powerLocalIso_of_isCircleLocalIso

/-- info: 'TopComb.CirclePairs.powerLocalIso_of_isCircleLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.powerLocalIso_of_isCircleLocalIso

#check @TopComb.CirclePairs.powerLocalIso_fixedPair

/-- info: 'TopComb.CirclePairs.powerLocalIso_fixedPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.powerLocalIso_fixedPair

/-! ### `TopComb.ClassifyingSpaces.CircleActions.PairSpecialization` -/

#check @TopComb.CirclePairs.bijective_lsum_monomial

/-- info: 'TopComb.CirclePairs.bijective_lsum_monomial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_lsum_monomial

#check @TopComb.CirclePairs.bijective_powerSum_base

/-- info: 'TopComb.CirclePairs.bijective_powerSum_base' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_powerSum_base

#check @TopComb.CirclePairs.trivialEvaluation_eq_specialize

/-- info: 'TopComb.CirclePairs.trivialEvaluation_eq_specialize' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.trivialEvaluation_eq_specialize

#check @TopComb.CirclePairs.borelTriangleBase

/-- info: 'TopComb.CirclePairs.borelTriangleBase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.borelTriangleBase

#check @TopComb.CirclePairs.bijective_powerSum_pair

/-- info: 'TopComb.CirclePairs.bijective_powerSum_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_powerSum_pair

#check @TopComb.CirclePairs.pairEvaluation

/-- info: 'TopComb.CirclePairs.pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairEvaluation

#check @TopComb.CirclePairs.forget_pairEvaluation

/-- info: 'TopComb.CirclePairs.forget_pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.forget_pairEvaluation

#check @TopComb.CirclePairs.underlyingDelta

/-- info: 'TopComb.CirclePairs.underlyingDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.underlyingDelta

#check @TopComb.CirclePairs.pairDelta_projection

/-- info: 'TopComb.CirclePairs.pairDelta_projection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairDelta_projection

#check @TopComb.CirclePairs.pairEvaluation_delta

/-- info: 'TopComb.CirclePairs.pairEvaluation_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairEvaluation_delta

#check @TopComb.CirclePairs.underlyingModule

/-- info: 'TopComb.CirclePairs.underlyingModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.underlyingModule

#check @TopComb.CirclePairs.pairCup

/-- info: 'TopComb.CirclePairs.pairCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairCup

#check @TopComb.CirclePairs.pairCup_apply

/-- info: 'TopComb.CirclePairs.pairCup_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairCup_apply

#check @TopComb.CirclePairs.pairCup_smul_left

/-- info: 'TopComb.CirclePairs.pairCup_smul_left' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairCup_smul_left

#check @TopComb.CirclePairs.pairCup_smul_right

/-- info: 'TopComb.CirclePairs.pairCup_smul_right' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairCup_smul_right

#check @TopComb.CirclePairs.pairEvaluation_cup

/-- info: 'TopComb.CirclePairs.pairEvaluation_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairEvaluation_cup

#check @TopComb.CirclePairs.parityPart

/-- info: 'TopComb.CirclePairs.parityPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart

#check @TopComb.CirclePairs.parityPart_of_eq

/-- info: 'TopComb.CirclePairs.parityPart_of_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart_of_eq

#check @TopComb.CirclePairs.parityPart_of_ne

/-- info: 'TopComb.CirclePairs.parityPart_of_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart_of_ne

#check @TopComb.CirclePairs.parityPart_apply

/-- info: 'TopComb.CirclePairs.parityPart_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart_apply

#check @TopComb.CirclePairs.parityPart_map

/-- info: 'TopComb.CirclePairs.parityPart_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart_map

#check @TopComb.CirclePairs.parityPart_smul

/-- info: 'TopComb.CirclePairs.parityPart_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.parityPart_smul

#check @TopComb.CirclePairs.pairEvaluation_parity

/-- info: 'TopComb.CirclePairs.pairEvaluation_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairEvaluation_parity

#check @TopComb.CirclePairs.pairSpecialization

/-- info: 'TopComb.CirclePairs.pairSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization

#check @TopComb.CirclePairs.pairSpecialization_apply

/-- info: 'TopComb.CirclePairs.pairSpecialization_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_apply

#check @TopComb.CirclePairs.pairSpecialization_chern_smul

/-- info: 'TopComb.CirclePairs.pairSpecialization_chern_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_chern_smul

#check @TopComb.CirclePairs.pairSpecialization_eq_specialize

/-- info: 'TopComb.CirclePairs.pairSpecialization_eq_specialize' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_eq_specialize

#check @TopComb.CirclePairs.pairSpecialization_of_powerLocalIso

/-- info: 'TopComb.CirclePairs.pairSpecialization_of_powerLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_of_powerLocalIso

#check @TopComb.CirclePairs.pairSpecialization_of_localIso

/-- info: 'TopComb.CirclePairs.pairSpecialization_of_localIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_of_localIso

#check @TopComb.CirclePairs.pairSpecialization_cup

/-- info: 'TopComb.CirclePairs.pairSpecialization_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_cup

#check @TopComb.CirclePairs.pairSpecialization_parity

/-- info: 'TopComb.CirclePairs.pairSpecialization_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_parity

#check @TopComb.CirclePairs.pairSpecialization_forget

/-- info: 'TopComb.CirclePairs.pairSpecialization_forget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_forget

#check @TopComb.CirclePairs.pairSpecialization_relative_cup

/-- info: 'TopComb.CirclePairs.pairSpecialization_relative_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_relative_cup

#check @TopComb.CirclePairs.pairSpecialization_delta

/-- info: 'TopComb.CirclePairs.pairSpecialization_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_delta

#check @TopComb.CirclePairs.pairSpecialization_natural

/-- info: 'TopComb.CirclePairs.pairSpecialization_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_natural

#check @TopComb.CirclePairs.exists_tensorEtaEquiv

/-- info: 'TopComb.CirclePairs.exists_tensorEtaEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exists_tensorEtaEquiv

#check @TopComb.CirclePairs.exists_tensorPairEquiv

/-- info: 'TopComb.CirclePairs.exists_tensorPairEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exists_tensorPairEquiv

#check @TopComb.CirclePairs.isFiniteSubgroupType_of_map

/-- info: 'TopComb.CirclePairs.isFiniteSubgroupType_of_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.isFiniteSubgroupType_of_map

#check @TopComb.CirclePairs.isCircleLocalIso_pair

/-- info: 'TopComb.CirclePairs.isCircleLocalIso_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.isCircleLocalIso_pair

#check @TopComb.CirclePairs.finite_range_stabilizer_subspace

/-- info: 'TopComb.CirclePairs.finite_range_stabilizer_subspace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finite_range_stabilizer_subspace

#check @TopComb.CirclePairs.isCircleLocalIso_pair_of_complex

/-- info: 'TopComb.CirclePairs.isCircleLocalIso_pair_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.isCircleLocalIso_pair_of_complex
