module

import TopComb.EquivariantHomotopy.InductionCategoryLie.AbelianMackeyFunctors

/-! The abelian category of additive functors, and Mackey functors for a compact Lie group with
values in a preadditive or abelian category. Each `#print axioms` is guarded to list at most
Lean's three standard axioms. -/

#check @TopComb.additiveFunctor_isClosedUnderLimitsOfShape
/--
info: 'TopComb.additiveFunctor_isClosedUnderLimitsOfShape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_isClosedUnderLimitsOfShape

#check @TopComb.additiveFunctor_isClosedUnderColimitsOfShape
/--
info: 'TopComb.additiveFunctor_isClosedUnderColimitsOfShape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_isClosedUnderColimitsOfShape

#check @TopComb.additiveFunctor_containsZero
/--
info: 'TopComb.additiveFunctor_containsZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_containsZero

#check @TopComb.additiveFunctor_isClosedUnderKernels
/--
info: 'TopComb.additiveFunctor_isClosedUnderKernels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_isClosedUnderKernels

#check @TopComb.additiveFunctor_isClosedUnderCokernels
/--
info: 'TopComb.additiveFunctor_isClosedUnderCokernels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_isClosedUnderCokernels

#check @TopComb.additiveFunctor_isClosedUnderFiniteProducts
/--
info: 'TopComb.additiveFunctor_isClosedUnderFiniteProducts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_isClosedUnderFiniteProducts

#check @TopComb.additiveEvaluation
/--
info: 'TopComb.additiveEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveEvaluation

#check @TopComb.additiveFunctorAbelian
/--
info: 'TopComb.additiveFunctorAbelian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctorAbelian

#check @TopComb.additiveFunctor_forget_preservesFiniteLimits
/--
info: 'TopComb.additiveFunctor_forget_preservesFiniteLimits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_forget_preservesFiniteLimits

#check @TopComb.additiveFunctor_forget_preservesFiniteColimits
/--
info: 'TopComb.additiveFunctor_forget_preservesFiniteColimits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_forget_preservesFiniteColimits

#check @TopComb.additiveFunctor_exact_iff
/--
info: 'TopComb.additiveFunctor_exact_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_exact_iff

#check @TopComb.additiveFunctor_shortExact_iff
/--
info: 'TopComb.additiveFunctor_shortExact_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additiveFunctor_shortExact_iff

#check @TopComb.OrbitMackeyFunctorIn
/--
info: 'TopComb.OrbitMackeyFunctorIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn

#check @TopComb.OrbitMackeyFunctorIn.value
/--
info: 'TopComb.OrbitMackeyFunctorIn.value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.value

#check @TopComb.OrbitMackeyFunctorIn.act
/--
info: 'TopComb.OrbitMackeyFunctorIn.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act

#check @TopComb.OrbitMackeyFunctorIn.act_id
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_id

#check @TopComb.OrbitMackeyFunctorIn.act_comp
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_comp

#check @TopComb.OrbitMackeyFunctorIn.actHom
/--
info: 'TopComb.OrbitMackeyFunctorIn.actHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.actHom

#check @TopComb.OrbitMackeyFunctorIn.actHom_apply
/--
info: 'TopComb.OrbitMackeyFunctorIn.actHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.actHom_apply

#check @TopComb.OrbitMackeyFunctorIn.act_add
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_add

#check @TopComb.OrbitMackeyFunctorIn.act_zero
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_zero

#check @TopComb.OrbitMackeyFunctorIn.act_neg
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_neg

#check @TopComb.OrbitMackeyFunctorIn.app
/--
info: 'TopComb.OrbitMackeyFunctorIn.app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.app

#check @TopComb.OrbitMackeyFunctorIn.act_app
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_app

#check @TopComb.OrbitMackeyFunctorIn.pull
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull

#check @TopComb.OrbitMackeyFunctorIn.push
/--
info: 'TopComb.OrbitMackeyFunctorIn.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push

#check @TopComb.OrbitMackeyFunctorIn.contravariant
/--
info: 'TopComb.OrbitMackeyFunctorIn.contravariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.contravariant

#check @TopComb.OrbitMackeyFunctorIn.covariant
/--
info: 'TopComb.OrbitMackeyFunctorIn.covariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.covariant

#check @TopComb.OrbitMackeyFunctorIn.contravariant_map
/--
info: 'TopComb.OrbitMackeyFunctorIn.contravariant_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.contravariant_map

#check @TopComb.OrbitMackeyFunctorIn.covariant_map
/--
info: 'TopComb.OrbitMackeyFunctorIn.covariant_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.covariant_map

#check @TopComb.OrbitMackeyFunctorIn.pull_id
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull_id

#check @TopComb.OrbitMackeyFunctorIn.push_id
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_id

#check @TopComb.OrbitMackeyFunctorIn.pull_comp
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull_comp

#check @TopComb.OrbitMackeyFunctorIn.push_comp
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_comp

#check @TopComb.OrbitMackeyFunctorIn.pull_congr
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull_congr

#check @TopComb.OrbitMackeyFunctorIn.push_congr
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_congr

#check @TopComb.OrbitMackeyFunctorIn.act_span
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_span

#check @TopComb.OrbitMackeyFunctorIn.pull_app
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull_app

#check @TopComb.OrbitMackeyFunctorIn.push_app
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_app

#check @TopComb.OrbitMackeyFunctorIn.act_comp_of_pull_push
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_comp_of_pull_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_comp_of_pull_push

#check @TopComb.OrbitMackeyFunctorIn.homOfPullPush
/--
info: 'TopComb.OrbitMackeyFunctorIn.homOfPullPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.homOfPullPush

#check @TopComb.OrbitMackeyFunctorIn.app_homOfPullPush
/--
info: 'TopComb.OrbitMackeyFunctorIn.app_homOfPullPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.app_homOfPullPush

#check @TopComb.OrbitMackeyFunctorIn.classAct
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct

#check @TopComb.OrbitMackeyFunctorIn.classAct_asHom
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_asHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_asHom

#check @TopComb.OrbitMackeyFunctorIn.classAct_transfer_one
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_transfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_transfer_one

#check @TopComb.OrbitMackeyFunctorIn.classAct_comp_pull
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_comp_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_comp_pull

#check @TopComb.OrbitMackeyFunctorIn.push_comp_classAct
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_comp_classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_comp_classAct

#check @TopComb.OrbitMackeyFunctorIn.classAct_transfer
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_transfer

#check @TopComb.OrbitMackeyFunctorIn.classAct_app
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_app

#check @TopComb.OrbitMackeyFunctorIn.mapTarget
/--
info: 'TopComb.OrbitMackeyFunctorIn.mapTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.mapTarget

#check @TopComb.OrbitMackeyFunctorIn.mapTarget_act
/--
info: 'TopComb.OrbitMackeyFunctorIn.mapTarget_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.mapTarget_act

#check @TopComb.OrbitMackeyFunctorIn.mapTarget_classAct
/--
info: 'TopComb.OrbitMackeyFunctorIn.mapTarget_classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.mapTarget_classAct

#check @TopComb.OrbitMackeyFunctorIn.homFrom
/--
info: 'TopComb.OrbitMackeyFunctorIn.homFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.homFrom

#check @TopComb.OrbitMackeyFunctorIn.homFrom_act
/--
info: 'TopComb.OrbitMackeyFunctorIn.homFrom_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.homFrom_act

#check @TopComb.OrbitMackeyFunctorIn.homFrom_classAct
/--
info: 'TopComb.OrbitMackeyFunctorIn.homFrom_classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.homFrom_classAct

#check @TopComb.OrbitMackeyFunctorIn.opposite
/--
info: 'TopComb.OrbitMackeyFunctorIn.opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.opposite

#check @TopComb.OrbitMackeyFunctorIn.opposite_act
/--
info: 'TopComb.OrbitMackeyFunctorIn.opposite_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.opposite_act

#check @TopComb.OrbitMackeyFunctorIn.opposite_pull
/--
info: 'TopComb.OrbitMackeyFunctorIn.opposite_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.opposite_pull

#check @TopComb.OrbitMackeyFunctorIn.opposite_push
/--
info: 'TopComb.OrbitMackeyFunctorIn.opposite_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.opposite_push

#check @TopComb.OrbitMackeyFunctorIn.opposite_classAct
/--
info: 'TopComb.OrbitMackeyFunctorIn.opposite_classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.opposite_classAct

#check @TopComb.OrbitMackeyFunctorIn.ofOpposite
/--
info: 'TopComb.OrbitMackeyFunctorIn.ofOpposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.ofOpposite

#check @TopComb.OrbitMackeyFunctorIn.ofOppositeOpposite
/--
info: 'TopComb.OrbitMackeyFunctorIn.ofOppositeOpposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.ofOppositeOpposite

#check @TopComb.OrbitMackeyFunctorIn.oppositeOfOpposite
/--
info: 'TopComb.OrbitMackeyFunctorIn.oppositeOfOpposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.oppositeOfOpposite

#check @TopComb.OrbitMackeyFunctorIn.oppositeEquivalence
/--
info: 'TopComb.OrbitMackeyFunctorIn.oppositeEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.oppositeEquivalence

#check @TopComb.OrbitMackeyFunctorIn.moduleCat_eq
/--
info: 'TopComb.OrbitMackeyFunctorIn.moduleCat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.moduleCat_eq

#check @TopComb.OrbitMackeyFunctorIn.act_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.act_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.act_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.pull_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.pull_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.pull_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.push_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.push_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.push_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.contravariant_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.contravariant_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.contravariant_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.covariant_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.covariant_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.covariant_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.classAct_moduleCat
/--
info: 'TopComb.OrbitMackeyFunctorIn.classAct_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.classAct_moduleCat

#check @TopComb.OrbitMackeyFunctorIn.abelian
/--
info: 'TopComb.OrbitMackeyFunctorIn.abelian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.abelian

#check @TopComb.OrbitMackeyFunctorIn.exact_iff
/--
info: 'TopComb.OrbitMackeyFunctorIn.exact_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.exact_iff

#check @TopComb.OrbitMackeyFunctorIn.shortExact_iff
/--
info: 'TopComb.OrbitMackeyFunctorIn.shortExact_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctorIn.shortExact_iff
