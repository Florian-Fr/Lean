module

import TopComb.BurnsideRing.PowerOperations.Along
import TopComb.BurnsideRing.PowerOperations.PolynomialMaps
import TopComb.BurnsideRing.PowerOperations.WreathPower
import TopComb.BurnsideRing.PowerOperations.PowerQuotient
import TopComb.BurnsideRing.PowerOperations.SymmetricGroups
import TopComb.BurnsideRing.PowerOperations.Faithful
import TopComb.BurnsideRing.PowerOperations.GradedRing
import TopComb.BurnsideRing.PowerOperations.PermutationPowers
import TopComb.GCW.Lefschetz.CellPermutation
import TopComb.GCW.Lefschetz.Translations
import TopComb.GCW.Lefschetz.EquivariantEuler
import TopComb.GCW.Lefschetz.FiniteOrderDeterminant
import TopComb.GCW.Lefschetz.RepresentationUnits
import TopComb.GCW.Lefschetz.RepresentationSphereClass

/-!
# Axiom audit for operations on Burnside rings, Lefschetz numbers and representation spheres

`BurnsideRing/PowerOperations/`: the symmetric powers `(M × X^r)/S_r` and `X^r/Q` of `G`-sets, the
induced maps of Burnside rings, and the graded ring `⨁ A(S_r)` with its operations.
`GCW/Lefschetz/`: Lefschetz numbers of maps which permute the cells of a finite CW complex,
`L(l_g) = χ(X^g)`, the equivariant Euler characteristic, and the units of `A(G)` given by real
representations (T. tom Dieck, *Transformation Groups*, IV (2.6), (2.7), (2.10), (2.19)–(2.21),
finite groups). Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `BurnsideRing/PowerOperations/Along.lean` -/

#check TopComb.GSetEquiv.ofSameFibres
/--
info: 'TopComb.GSetEquiv.ofSameFibres' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSetEquiv.ofSameFibres

#check TopComb.alongSetoid
/--
info: 'TopComb.alongSetoid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alongSetoid

#check TopComb.AlongGSet
/--
info: 'TopComb.AlongGSet' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet

#check TopComb.AlongGSet.mk
/--
info: 'TopComb.AlongGSet.mk' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.mk

#check TopComb.AlongGSet.mk_surjective
/--
info: 'TopComb.AlongGSet.mk_surjective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.mk_surjective

#check TopComb.AlongGSet.mk_eq_mk
/--
info: 'TopComb.AlongGSet.mk_eq_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.mk_eq_mk

#check TopComb.AlongGSet.mk_mul
/--
info: 'TopComb.AlongGSet.mk_mul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.mk_mul

#check TopComb.AlongGSet.smul_mk
/--
info: 'TopComb.AlongGSet.smul_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.smul_mk

#check TopComb.AlongGSet.congr
/--
info: 'TopComb.AlongGSet.congr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.congr

#check TopComb.AlongGSet.sigmaEquiv
/--
info: 'TopComb.AlongGSet.sigmaEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlongGSet.sigmaEquiv

#check TopComb.firstOrbitsSetoid
/--
info: 'TopComb.firstOrbitsSetoid' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstOrbitsSetoid

#check TopComb.FirstOrbits
/--
info: 'TopComb.FirstOrbits' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits

#check TopComb.FirstOrbits.mk
/--
info: 'TopComb.FirstOrbits.mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits.mk

#check TopComb.FirstOrbits.mk_surjective
/--
info: 'TopComb.FirstOrbits.mk_surjective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits.mk_surjective

#check TopComb.FirstOrbits.mk_eq_mk
/--
info: 'TopComb.FirstOrbits.mk_eq_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits.mk_eq_mk

#check TopComb.FirstOrbits.smul_mk
/--
info: 'TopComb.FirstOrbits.smul_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits.smul_mk

#check TopComb.FirstOrbits.alongEquiv
/--
info: 'TopComb.FirstOrbits.alongEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FirstOrbits.alongEquiv

#check TopComb.BurnsideRing.alongHom
/--
info: 'TopComb.BurnsideRing.alongHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.alongHom

#check TopComb.BurnsideRing.alongHom_classOf
/--
info: 'TopComb.BurnsideRing.alongHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.alongHom_classOf

#check TopComb.BurnsideRing.alongHom_subtype
/--
info: 'TopComb.BurnsideRing.alongHom_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.alongHom_subtype

#check TopComb.BurnsideRing.alongHom_snd_classOf
/--
info: 'TopComb.BurnsideRing.alongHom_snd_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.alongHom_snd_classOf

/-! ### `BurnsideRing/PowerOperations/PolynomialMaps.lean` -/

#check TopComb.groupPolynomialFunctions
/--
info: 'TopComb.groupPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupPolynomialFunctions

#check TopComb.integralPolynomialFunctions
/--
info: 'TopComb.integralPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPolynomialFunctions

#check TopComb.addHom_mem_groupPolynomialFunctions
/--
info: 'TopComb.addHom_mem_groupPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addHom_mem_groupPolynomialFunctions

#check TopComb.addHom_mem_integralPolynomialFunctions
/--
info: 'TopComb.addHom_mem_integralPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addHom_mem_integralPolynomialFunctions

#check TopComb.cast_mem_groupPolynomialFunctions
/--
info: 'TopComb.cast_mem_groupPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cast_mem_groupPolynomialFunctions

#check TopComb.dvd_sub_of_mem_integralPolynomialFunctions
/--
info: 'TopComb.dvd_sub_of_mem_integralPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_sub_of_mem_integralPolynomialFunctions

#check TopComb.exists_polynomial_of_mem
/--
info: 'TopComb.exists_polynomial_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_polynomial_of_mem

#check TopComb.eq_zero_of_forall_nat
/--
info: 'TopComb.eq_zero_of_forall_nat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_forall_nat

#check TopComb.BurnsideRing.mark_mem_integralPolynomialFunctions
/--
info: 'TopComb.BurnsideRing.mark_mem_integralPolynomialFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_mem_integralPolynomialFunctions

#check TopComb.BurnsideRing.classOf_realization_add_nsmul
/--
info: 'TopComb.BurnsideRing.classOf_realization_add_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_realization_add_nsmul

#check TopComb.BurnsideRing.eq_zero_of_forall_realization
/--
info: 'TopComb.BurnsideRing.eq_zero_of_forall_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_zero_of_forall_realization

#check TopComb.BurnsideRing.IsPolynomialMap
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap

#check TopComb.BurnsideRing.IsPolynomialMap.ext
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.ext

#check TopComb.BurnsideRing.exists_eq_sum_mark
/--
info: 'TopComb.BurnsideRing.exists_eq_sum_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eq_sum_mark

#check TopComb.BurnsideRing.IsPolynomialMap.comp_mem
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.comp_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.comp_mem

#check TopComb.BurnsideRing.IsPolynomialMap.comp
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.comp

#check TopComb.BurnsideRing.isPolynomialMap_addHom
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_addHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_addHom

#check TopComb.BurnsideRing.isPolynomialMap_ringHom
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_ringHom

#check TopComb.BurnsideRing.isPolynomialMap_id
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_id

#check TopComb.BurnsideRing.isPolynomialMap_const
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_const

#check TopComb.BurnsideRing.IsPolynomialMap.mul
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.mul

#check TopComb.BurnsideRing.IsPolynomialMap.add
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.add

#check TopComb.BurnsideRing.IsPolynomialMap.pow
/--
info: 'TopComb.BurnsideRing.IsPolynomialMap.pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPolynomialMap.pow

#check TopComb.BurnsideRing.exists_realization_eq_add_smul
/--
info: 'TopComb.BurnsideRing.exists_realization_eq_add_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_realization_eq_add_smul

#check TopComb.BurnsideRing.exists_mark_eq
/--
info: 'TopComb.BurnsideRing.exists_mark_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mark_eq

/-! ### `BurnsideRing/PowerOperations/WreathPower.lean` -/

#check TopComb.wreathSetoid
/--
info: 'TopComb.wreathSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wreathSetoid

#check TopComb.WreathOrbits
/--
info: 'TopComb.WreathOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathOrbits

#check TopComb.WreathOrbits.mk
/--
info: 'TopComb.WreathOrbits.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathOrbits.mk

#check TopComb.WreathOrbits.mk_surjective
/--
info: 'TopComb.WreathOrbits.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathOrbits.mk_surjective

#check TopComb.WreathOrbits.mk_mul_left
/--
info: 'TopComb.WreathOrbits.mk_mul_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathOrbits.mk_mul_left

#check TopComb.WreathOrbits.smul_mk
/--
info: 'TopComb.WreathOrbits.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathOrbits.smul_mk

#check TopComb.wreathFixedEquiv
/--
info: 'TopComb.wreathFixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wreathFixedEquiv

#check TopComb.card_fixedPointsSet_wreath
/--
info: 'TopComb.card_fixedPointsSet_wreath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointsSet_wreath

#check TopComb.BurnsideRing.wreathMark
/--
info: 'TopComb.BurnsideRing.wreathMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathMark

#check TopComb.BurnsideRing.wreathMark_classOf
/--
info: 'TopComb.BurnsideRing.wreathMark_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathMark_classOf

#check TopComb.BurnsideRing.wreathMark_mem
/--
info: 'TopComb.BurnsideRing.wreathMark_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathMark_mem

#check TopComb.BurnsideRing.exists_mark_eq_wreathMark
/--
info: 'TopComb.BurnsideRing.exists_mark_eq_wreathMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mark_eq_wreathMark

#check TopComb.BurnsideRing.wreathPower
/--
info: 'TopComb.BurnsideRing.wreathPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathPower

#check TopComb.BurnsideRing.mark_wreathPower
/--
info: 'TopComb.BurnsideRing.mark_wreathPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_wreathPower

#check TopComb.BurnsideRing.wreathPower_classOf
/--
info: 'TopComb.BurnsideRing.wreathPower_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathPower_classOf

#check TopComb.BurnsideRing.isPolynomialMap_wreathPower
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_wreathPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_wreathPower

#check TopComb.BurnsideRing.wreathPower_mul
/--
info: 'TopComb.BurnsideRing.wreathPower_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathPower_mul

#check TopComb.BurnsideRing.wreathPower_one
/--
info: 'TopComb.BurnsideRing.wreathPower_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.wreathPower_one

/-! ### `BurnsideRing/PowerOperations/PowerQuotient.lean` -/

#check TopComb.powerSetoid
/--
info: 'TopComb.powerSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSetoid

#check TopComb.PowerQuotient
/--
info: 'TopComb.PowerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient

#check TopComb.PowerQuotient.mk
/--
info: 'TopComb.PowerQuotient.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.mk

#check TopComb.PowerQuotient.mk_surjective
/--
info: 'TopComb.PowerQuotient.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.mk_surjective

#check TopComb.PowerQuotient.mk_eq_mk
/--
info: 'TopComb.PowerQuotient.mk_eq_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.mk_eq_mk

#check TopComb.PowerQuotient.mk_smul
/--
info: 'TopComb.PowerQuotient.mk_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.mk_smul

#check TopComb.PowerQuotient.smul_mk
/--
info: 'TopComb.PowerQuotient.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.smul_mk

#check TopComb.diagWreath
/--
info: 'TopComb.diagWreath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagWreath

#check TopComb.powerQuotientEquiv
/--
info: 'TopComb.powerQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerQuotientEquiv

#check TopComb.BurnsideRing.powerQuotient
/--
info: 'TopComb.BurnsideRing.powerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.powerQuotient

#check TopComb.BurnsideRing.powerQuotient_classOf
/--
info: 'TopComb.BurnsideRing.powerQuotient_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.powerQuotient_classOf

#check TopComb.BurnsideRing.powerQuotient_add
/--
info: 'TopComb.BurnsideRing.powerQuotient_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.powerQuotient_add

#check TopComb.BurnsideRing.powerQuotient_zero
/--
info: 'TopComb.BurnsideRing.powerQuotient_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.powerQuotient_zero

#check TopComb.BurnsideRing.isPolynomialMap_powerQuotient
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_powerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_powerQuotient

#check TopComb.BurnsideRing.powerQuotient_unique
/--
info: 'TopComb.BurnsideRing.powerQuotient_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.powerQuotient_unique

/-! ### `BurnsideRing/PowerOperations/SymmetricGroups.lean` -/

#check TopComb.powerQuotientAlongEquiv
/--
info: 'TopComb.powerQuotientAlongEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerQuotientAlongEquiv

#check TopComb.symSumHom
/--
info: 'TopComb.symSumHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symSumHom

#check TopComb.symSumHom_castAdd
/--
info: 'TopComb.symSumHom_castAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symSumHom_castAdd

#check TopComb.symSumHom_natAdd
/--
info: 'TopComb.symSumHom_natAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symSumHom_natAdd

#check TopComb.symSumHom_injective
/--
info: 'TopComb.symSumHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symSumHom_injective

#check TopComb.OuterProduct
/--
info: 'TopComb.OuterProduct' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OuterProduct

#check TopComb.Juxtaposition
/--
info: 'TopComb.Juxtaposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Juxtaposition

#check TopComb.powerQuotientSumEquiv
/--
info: 'TopComb.powerQuotientSumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerQuotientSumEquiv

#check TopComb.symWreathHom
/--
info: 'TopComb.symWreathHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symWreathHom

#check TopComb.symWreathHom_apply
/--
info: 'TopComb.symWreathHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symWreathHom_apply

#check TopComb.symWreathHom_injective
/--
info: 'TopComb.symWreathHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symWreathHom_injective

#check TopComb.WreathProductSet
/--
info: 'TopComb.WreathProductSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathProductSet

#check TopComb.Plethysm
/--
info: 'TopComb.Plethysm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plethysm

#check TopComb.powerQuotientWreathEquiv
/--
info: 'TopComb.powerQuotientWreathEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerQuotientWreathEquiv

#check TopComb.BurnsideRing.induction_classOf
/--
info: 'TopComb.BurnsideRing.induction_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.induction_classOf

#check TopComb.BurnsideRing.symmetricAction
/--
info: 'TopComb.BurnsideRing.symmetricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction

#check TopComb.BurnsideRing.symmetricAction_apply
/--
info: 'TopComb.BurnsideRing.symmetricAction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_apply

#check TopComb.BurnsideRing.symmetricAction_classOf
/--
info: 'TopComb.BurnsideRing.symmetricAction_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_classOf

#check TopComb.BurnsideRing.isPolynomialMap_symmetricAction
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_symmetricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_symmetricAction

#check TopComb.BurnsideRing.juxtapose
/--
info: 'TopComb.BurnsideRing.juxtapose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.juxtapose

#check TopComb.BurnsideRing.juxtapose_apply
/--
info: 'TopComb.BurnsideRing.juxtapose_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.juxtapose_apply

#check TopComb.BurnsideRing.juxtapose_classOf
/--
info: 'TopComb.BurnsideRing.juxtapose_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.juxtapose_classOf

#check TopComb.BurnsideRing.plethysm
/--
info: 'TopComb.BurnsideRing.plethysm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.plethysm

#check TopComb.BurnsideRing.plethysm_apply
/--
info: 'TopComb.BurnsideRing.plethysm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.plethysm_apply

#check TopComb.BurnsideRing.plethysm_classOf
/--
info: 'TopComb.BurnsideRing.plethysm_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.plethysm_classOf

#check TopComb.BurnsideRing.isPolynomialMap_plethysm
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_plethysm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_plethysm

#check TopComb.BurnsideRing.symmetricAction_juxtapose
/--
info: 'TopComb.BurnsideRing.symmetricAction_juxtapose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_juxtapose

#check TopComb.BurnsideRing.symmetricAction_plethysm
/--
info: 'TopComb.BurnsideRing.symmetricAction_plethysm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_plethysm

/-! ### `BurnsideRing/PowerOperations/Faithful.lean` -/

#check TopComb.PowerQuotient.support
/--
info: 'TopComb.PowerQuotient.support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.support

#check TopComb.PowerQuotient.support_mk
/--
info: 'TopComb.PowerQuotient.support_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.support_mk

#check TopComb.PowerQuotient.map
/--
info: 'TopComb.PowerQuotient.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.map

#check TopComb.PowerQuotient.map_mk
/--
info: 'TopComb.PowerQuotient.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.map_mk

#check TopComb.PowerQuotient.map_injective
/--
info: 'TopComb.PowerQuotient.map_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.map_injective

#check TopComb.PowerQuotient.support_map
/--
info: 'TopComb.PowerQuotient.support_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.support_map

#check TopComb.PowerQuotient.fixedCount
/--
info: 'TopComb.PowerQuotient.fixedCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.fixedCount

#check TopComb.PowerQuotient.smul_mem_support
/--
info: 'TopComb.PowerQuotient.smul_mem_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.smul_mem_support

#check TopComb.PowerQuotient.fixedCount_eq_zero
/--
info: 'TopComb.PowerQuotient.fixedCount_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.fixedCount_eq_zero

#check TopComb.PowerQuotient.fixedCount_subMulAction
/--
info: 'TopComb.PowerQuotient.fixedCount_subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.fixedCount_subMulAction

#check TopComb.PowerQuotient.card_fixed_eq_sum
/--
info: 'TopComb.PowerQuotient.card_fixed_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.card_fixed_eq_sum

#check TopComb.PowerQuotient.fixedCount_univ_eq
/--
info: 'TopComb.PowerQuotient.fixedCount_univ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.fixedCount_univ_eq

#check TopComb.PowerQuotient.fixedCount_fin
/--
info: 'TopComb.PowerQuotient.fixedCount_fin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerQuotient.fixedCount_fin

#check TopComb.BurnsideRing.card_fixedPointsSet_top
/--
info: 'TopComb.BurnsideRing.card_fixedPointsSet_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_fixedPointsSet_top

#check TopComb.BurnsideRing.classOf_eq_of_symmetricAction
/--
info: 'TopComb.BurnsideRing.classOf_eq_of_symmetricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_eq_of_symmetricAction

#check TopComb.BurnsideRing.ext_symmetricAction
/--
info: 'TopComb.BurnsideRing.ext_symmetricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ext_symmetricAction

/-! ### `BurnsideRing/PowerOperations/GradedRing.lean` -/

#check TopComb.powerQuotientRegularEquiv
/--
info: 'TopComb.powerQuotientRegularEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerQuotientRegularEquiv

#check TopComb.BurnsideRing.classOf_fin_fun
/--
info: 'TopComb.BurnsideRing.classOf_fin_fun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_fin_fun

#check TopComb.BurnsideRing.symmetricAction_classOf_perm
/--
info: 'TopComb.BurnsideRing.symmetricAction_classOf_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_classOf_perm

#check TopComb.BurnsideRing.symmetricAction_one_zero
/--
info: 'TopComb.BurnsideRing.symmetricAction_one_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_one_zero

#check TopComb.BurnsideRing.symmetricAction_one_one
/--
info: 'TopComb.BurnsideRing.symmetricAction_one_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricAction_one_one

#check TopComb.BurnsideRing.SymmetricFamily
/--
info: 'TopComb.BurnsideRing.SymmetricFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricFamily

#check TopComb.BurnsideRing.gradedMonoid_ext
/--
info: 'TopComb.BurnsideRing.gradedMonoid_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.gradedMonoid_ext

#check TopComb.BurnsideRing.symmetricGCommRing
/--
info: 'TopComb.BurnsideRing.symmetricGCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.symmetricGCommRing

#check TopComb.BurnsideRing.SymmetricBurnsideRing
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing

#check TopComb.BurnsideRing.SymmetricBurnsideRing.of
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.of

#check TopComb.BurnsideRing.SymmetricBurnsideRing.of_mul_of
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.of_mul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.of_mul_of

#check TopComb.BurnsideRing.SymmetricBurnsideRing.one_eq
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.one_eq

#check TopComb.BurnsideRing.SymmetricBurnsideRing.of_eq_of
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.of_eq_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.of_eq_of

#check TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation

#check TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_of
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_of

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_of
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_of

#check TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_plethysmHom
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_plethysmHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.symmetricOperation_plethysmHom

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_plethysmHom
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_plethysmHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_plethysmHom

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysm_one_left
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysm_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysm_one_left

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_mem
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_mem

#check TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_ne
/--
info: 'TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SymmetricBurnsideRing.plethysmHom_one_zero_ne

/-! ### `BurnsideRing/PowerOperations/PermutationPowers.lean` -/

#check TopComb.permutationPowerSetoid
/--
info: 'TopComb.permutationPowerSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permutationPowerSetoid

#check TopComb.PermutationPower
/--
info: 'TopComb.PermutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationPower

#check TopComb.PermutationPower.mk
/--
info: 'TopComb.PermutationPower.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationPower.mk

#check TopComb.PermutationPower.mk_surjective
/--
info: 'TopComb.PermutationPower.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationPower.mk_surjective

#check TopComb.PermutationPower.mk_eq_mk
/--
info: 'TopComb.PermutationPower.mk_eq_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationPower.mk_eq_mk

#check TopComb.PermutationPower.smul_mk
/--
info: 'TopComb.PermutationPower.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationPower.smul_mk

#check TopComb.permutationPowerEquiv
/--
info: 'TopComb.permutationPowerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permutationPowerEquiv

#check TopComb.BurnsideRing.permutationPower
/--
info: 'TopComb.BurnsideRing.permutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permutationPower

#check TopComb.BurnsideRing.permutationPower_classOf
/--
info: 'TopComb.BurnsideRing.permutationPower_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permutationPower_classOf

#check TopComb.BurnsideRing.isPolynomialMap_permutationPower
/--
info: 'TopComb.BurnsideRing.isPolynomialMap_permutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPolynomialMap_permutationPower

#check TopComb.BurnsideRing.permutationPower_unique
/--
info: 'TopComb.BurnsideRing.permutationPower_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permutationPower_unique

#check TopComb.BurnsideRing.permutationPower_not_additive
/--
info: 'TopComb.BurnsideRing.permutationPower_not_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permutationPower_not_additive

/-! ### `GCW/Lefschetz/CellPermutation.lean` -/

#check TopComb.trace_hom_eq_of_iso
/--
info: 'TopComb.trace_hom_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_hom_eq_of_iso

#check TopComb.trace_eq_card_fixed_basis
/--
info: 'TopComb.trace_eq_card_fixed_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_card_fixed_basis

#check TopComb.lefschetzNumber_homeomorph_conj
/--
info: 'TopComb.lefschetzNumber_homeomorph_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_homeomorph_conj

#check TopComb.lefschetzNumber_eq_finsum_fixed_cells
/--
info: 'TopComb.lefschetzNumber_eq_finsum_fixed_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_eq_finsum_fixed_cells

/-! ### `GCW/Lefschetz/Translations.lean` -/

#check TopComb.FiniteGComplex.translation
/--
info: 'TopComb.FiniteGComplex.translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.translation

#check TopComb.FiniteGComplex.translation_apply
/--
info: 'TopComb.FiniteGComplex.translation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.translation_apply

#check TopComb.FiniteGComplex.translation_one
/--
info: 'TopComb.FiniteGComplex.translation_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.translation_one

#check TopComb.FiniteGComplex.translation_mul
/--
info: 'TopComb.FiniteGComplex.translation_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.translation_mul

#check TopComb.FiniteGComplex.lefschetzNumber_translation_eq_mark
/--
info: 'TopComb.FiniteGComplex.lefschetzNumber_translation_eq_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.lefschetzNumber_translation_eq_mark

#check TopComb.FiniteGComplex.lefschetzNumber_translation
/--
info: 'TopComb.FiniteGComplex.lefschetzNumber_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.lefschetzNumber_translation

/-! ### `GCW/Lefschetz/EquivariantEuler.lean` -/

#check TopComb.FiniteGComplex.homologyRep
/--
info: 'TopComb.FiniteGComplex.homologyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.homologyRep

#check TopComb.FiniteGComplex.finiteCWType
/--
info: 'TopComb.FiniteGComplex.finiteCWType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.finiteCWType

#check TopComb.FiniteGComplex.finite_homology
/--
info: 'TopComb.FiniteGComplex.finite_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.finite_homology

#check TopComb.FiniteGComplex.homologyFDRep
/--
info: 'TopComb.FiniteGComplex.homologyFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.homologyFDRep

#check TopComb.FiniteGComplex.exists_isZero_homology
/--
info: 'TopComb.FiniteGComplex.exists_isZero_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.exists_isZero_homology

#check TopComb.FiniteGComplex.equivariantEulerChar
/--
info: 'TopComb.FiniteGComplex.equivariantEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.equivariantEulerChar

#check TopComb.FiniteGComplex.character_equivariantEulerChar
/--
info: 'TopComb.FiniteGComplex.character_equivariantEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.character_equivariantEulerChar

#check TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization
/--
info: 'TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization

#check TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization_cellSum
/--
info: 'TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.equivariantEulerChar_eq_linearization_cellSum

#check TopComb.FiniteGComplex.cellSum_orbitClass_orbit
/--
info: 'TopComb.FiniteGComplex.cellSum_orbitClass_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellSum_orbitClass_orbit

#check TopComb.FiniteGComplex.equivariantEulerChar_congr
/--
info: 'TopComb.FiniteGComplex.equivariantEulerChar_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.equivariantEulerChar_congr

/-! ### `GCW/Lefschetz/FiniteOrderDeterminant.lean` -/

#check TopComb.det_one_sub_pos_of_pow_eq_one
/--
info: 'TopComb.det_one_sub_pos_of_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_one_sub_pos_of_pow_eq_one

#check TopComb.det_eq_neg_one_pow_of_pow_eq_one
/--
info: 'TopComb.det_eq_neg_one_pow_of_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_eq_neg_one_pow_of_pow_eq_one

#check TopComb.linearMap_det_eq_neg_one_pow
/--
info: 'TopComb.linearMap_det_eq_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearMap_det_eq_neg_one_pow

#check TopComb.neg_one_pow_finrank_fixed
/--
info: 'TopComb.neg_one_pow_finrank_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_finrank_fixed

/-! ### `GCW/Lefschetz/RepresentationUnits.lean` -/

#check TopComb.repFixedSpace
/--
info: 'TopComb.repFixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repFixedSpace

#check TopComb.mem_repFixedSpace
/--
info: 'TopComb.mem_repFixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_repFixedSpace

#check TopComb.finrank_repFixedSpace_of_mk_eq
/--
info: 'TopComb.finrank_repFixedSpace_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixedSpace_of_mk_eq

#check TopComb.rho_mem_repFixedSpace
/--
info: 'TopComb.rho_mem_repFixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rho_mem_repFixedSpace

#check TopComb.normalizerRep
/--
info: 'TopComb.normalizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerRep

#check TopComb.weylRep
/--
info: 'TopComb.weylRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylRep

#check TopComb.mem_repFixedSpace_weylPreimage
/--
info: 'TopComb.mem_repFixedSpace_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_repFixedSpace_weylPreimage

#check TopComb.neg_one_pow_finrank_weylPreimage
/--
info: 'TopComb.neg_one_pow_finrank_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_finrank_weylPreimage

#check TopComb.signFunction
/--
info: 'TopComb.signFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signFunction

#check TopComb.signFunction_mk
/--
info: 'TopComb.signFunction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signFunction_mk

#check TopComb.dressCongruences_neg_one_pow
/--
info: 'TopComb.dressCongruences_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dressCongruences_neg_one_pow

#check TopComb.BurnsideRing.exists_mark_eq_neg_one_pow
/--
info: 'TopComb.BurnsideRing.exists_mark_eq_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mark_eq_neg_one_pow

#check TopComb.BurnsideRing.representationUnit
/--
info: 'TopComb.BurnsideRing.representationUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit

#check TopComb.BurnsideRing.mark_representationUnit
/--
info: 'TopComb.BurnsideRing.mark_representationUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_representationUnit

#check TopComb.BurnsideRing.representationUnit_unique
/--
info: 'TopComb.BurnsideRing.representationUnit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit_unique

#check TopComb.BurnsideRing.representationUnit_sq
/--
info: 'TopComb.BurnsideRing.representationUnit_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit_sq

#check TopComb.BurnsideRing.representationUnits
/--
info: 'TopComb.BurnsideRing.representationUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnits

#check TopComb.BurnsideRing.coe_representationUnits
/--
info: 'TopComb.BurnsideRing.coe_representationUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coe_representationUnits

#check TopComb.BurnsideRing.representationUnit_congr
/--
info: 'TopComb.BurnsideRing.representationUnit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit_congr

#check TopComb.BurnsideRing.representationUnit_prod
/--
info: 'TopComb.BurnsideRing.representationUnit_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit_prod

#check TopComb.BurnsideRing.finrank_repFixedSpace_eq_average
/--
info: 'TopComb.BurnsideRing.finrank_repFixedSpace_eq_average' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.finrank_repFixedSpace_eq_average

#check TopComb.BurnsideRing.unitInvariant
/--
info: 'TopComb.BurnsideRing.unitInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitInvariant

#check TopComb.BurnsideRing.unitHom
/--
info: 'TopComb.BurnsideRing.unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitHom

#check TopComb.BurnsideRing.unitHom_of
/--
info: 'TopComb.BurnsideRing.unitHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitHom_of

/-! ### `GCW/Lefschetz/RepresentationSphereClass.lean` -/

#check TopComb.unitSphereAction
/--
info: 'TopComb.unitSphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitSphereAction

#check TopComb.fixedUnitSphereHomeomorph
/--
info: 'TopComb.fixedUnitSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedUnitSphereHomeomorph

#check TopComb.finiteCWType_fixed_unitSphere
/--
info: 'TopComb.finiteCWType_fixed_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteCWType_fixed_unitSphere

#check TopComb.eulerChar_fixed_unitSphere
/--
info: 'TopComb.eulerChar_fixed_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixed_unitSphere

#check TopComb.BurnsideRing.representationSphereClass
/--
info: 'TopComb.BurnsideRing.representationSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationSphereClass

#check TopComb.BurnsideRing.mark_representationSphereClass
/--
info: 'TopComb.BurnsideRing.mark_representationSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_representationSphereClass

#check TopComb.BurnsideRing.representationUnit_eq_one_sub
/--
info: 'TopComb.BurnsideRing.representationUnit_eq_one_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.representationUnit_eq_one_sub

#check TopComb.BurnsideRing.cellSum_eq_representationSphereClass
/--
info: 'TopComb.BurnsideRing.cellSum_eq_representationSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cellSum_eq_representationSphereClass
