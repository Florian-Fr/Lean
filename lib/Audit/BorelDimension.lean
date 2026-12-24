module

import TopComb.Cohomology.BorelDimension.BorelThom
import TopComb.Cohomology.BorelDimension.CharacterSums
import TopComb.Cohomology.BorelDimension.ConeDimension
import TopComb.Cohomology.BorelDimension.ConeSphere
import TopComb.Cohomology.BorelDimension.ElementaryFormula
import TopComb.Cohomology.BorelDimension.FixedSphere
import TopComb.Cohomology.BorelDimension.JoinThom
import TopComb.Cohomology.BorelDimension.PolynomialPart
import TopComb.Cohomology.BorelDimension.PowerModel
import TopComb.Cohomology.BorelDimension.QuaternionClass
import TopComb.Cohomology.BorelDimension.QuaternionCoset
import TopComb.Cohomology.BorelDimension.QuaternionRestriction
import TopComb.Cohomology.BorelDimension.RelativeEuler
import TopComb.Cohomology.BorelDimension.SphereFormula
import TopComb.Cohomology.BorelDimension.SphereGysin
import TopComb.Cohomology.BorelDimension.SpherePeriodicity
import TopComb.Cohomology.BorelDimension.ThomClass
import TopComb.Cohomology.BorelDimension.TorusEuler
import TopComb.Cohomology.BorelDimension.TorusFormula
import TopComb.Cohomology.BorelDimension.TorusSphere
import TopComb.Cohomology.BorelDimension.TorusWeights
import TopComb.Cohomology.AnnihilatorLocalization.Borel
import TopComb.Cohomology.AnnihilatorLocalization.Cover
import TopComb.Cohomology.AnnihilatorLocalization.Family
import TopComb.Cohomology.AnnihilatorLocalization.SimplexCochains
import TopComb.Cohomology.AnnihilatorLocalization.Square
import TopComb.Cohomology.IntegralLerayHirsch.Borel
import TopComb.Cohomology.IntegralLerayHirsch.FreeHomology
import TopComb.Cohomology.IntegralLerayHirsch.LocalProduct
import TopComb.Cohomology.IntegralLerayHirsch.Numeration

/-! Borel's dimension formula from topological hypotheses, localization with respect to
annihilators, and the Leray–Hirsch theorem over principal ideal domains: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check @TopComb.BorelDimension.exists_borelThomClass
/--
info: 'TopComb.BorelDimension.exists_borelThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_borelThomClass

#check @TopComb.BorelDimension.classMap_mul
/--
info: 'TopComb.BorelDimension.classMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.classMap_mul

#check @TopComb.BorelDimension.classMap_prod
/--
info: 'TopComb.BorelDimension.classMap_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.classMap_prod

#check @TopComb.BorelDimension.isShiftedSphere_iff
/--
info: 'TopComb.BorelDimension.isShiftedSphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.isShiftedSphere_iff

#check @TopComb.BorelDimension.IsShiftedSphere.unique
/--
info: 'TopComb.BorelDimension.IsShiftedSphere.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.IsShiftedSphere.unique

#check @TopComb.BorelDimension.exists_isGenerator_of_isSphere
/--
info: 'TopComb.BorelDimension.exists_isGenerator_of_isSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_isGenerator_of_isSphere

#check @TopComb.BorelDimension.polynomialPart_mul
/--
info: 'TopComb.BorelDimension.polynomialPart_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.polynomialPart_mul

#check @TopComb.BorelDimension.exists_isRelEuler_dvd
/--
info: 'TopComb.BorelDimension.exists_isRelEuler_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_isRelEuler_dvd

#check @TopComb.BorelDimension.dimensionFormula_of_isBorelLocalIso
/--
info: 'TopComb.BorelDimension.dimensionFormula_of_isBorelLocalIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.dimensionFormula_of_isBorelLocalIso

#check @TopComb.BorelDimension.dimensionFormula
/--
info: 'TopComb.BorelDimension.dimensionFormula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.dimensionFormula

#check @TopComb.BorelDimension.isEmpty_or_isSphere_fixed
/--
info: 'TopComb.BorelDimension.isEmpty_or_isSphere_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.isEmpty_or_isSphere_fixed

#check @TopComb.JoinBorel.exists_class
/--
info: 'TopComb.JoinBorel.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_class

#check @TopComb.JoinBorel.exists_thomClass
/--
info: 'TopComb.JoinBorel.exists_thomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_thomClass

#check @TopComb.BorelDimension.exists_projection
/--
info: 'TopComb.BorelDimension.exists_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_projection

#check @TopComb.BorelDimension.polynomialPart
/--
info: 'TopComb.BorelDimension.polynomialPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.polynomialPart

#check @TopComb.BorelDimension.bijective_powerMap
/--
info: 'TopComb.BorelDimension.bijective_powerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.bijective_powerMap

#check @TopComb.QuaternionAction.exists_periodicClass
/--
info: 'TopComb.QuaternionAction.exists_periodicClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.exists_periodicClass

#check @TopComb.QuaternionAction.exists_periodicRing
/--
info: 'TopComb.QuaternionAction.exists_periodicRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.exists_periodicRing

#check @TopComb.QuaternionAction.isEmpty_gradedEquiv_coset
/--
info: 'TopComb.QuaternionAction.isEmpty_gradedEquiv_coset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.isEmpty_gradedEquiv_coset

#check @TopComb.QuaternionAction.restrict_center_eq_zero
/--
info: 'TopComb.QuaternionAction.restrict_center_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.restrict_center_eq_zero

#check @TopComb.BorelDimension.pullback_eq_zero_iff
/--
info: 'TopComb.BorelDimension.pullback_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.pullback_eq_zero_iff

#check @TopComb.BorelDimension.exists_isRelEuler
/--
info: 'TopComb.BorelDimension.exists_isRelEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_isRelEuler

#check @TopComb.BorelDimension.IsRelEuler.exists_eq_mul
/--
info: 'TopComb.BorelDimension.IsRelEuler.exists_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.IsRelEuler.exists_eq_mul

#check @TopComb.BorelDimension.HasSphereDim.unique
/--
info: 'TopComb.BorelDimension.HasSphereDim.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.HasSphereDim.unique

#check @TopComb.BorelDimension.HasSphereDim.exists_isThomClass
/--
info: 'TopComb.BorelDimension.HasSphereDim.exists_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.HasSphereDim.exists_isThomClass

#check @TopComb.BorelDimension.isLocalizable_of_complex
/--
info: 'TopComb.BorelDimension.isLocalizable_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.isLocalizable_of_complex

#check @TopComb.BorelDimension.IsLocalizable.exists_hasSphereDim_fixed
/--
info: 'TopComb.BorelDimension.IsLocalizable.exists_hasSphereDim_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.IsLocalizable.exists_hasSphereDim_fixed

#check @TopComb.BorelDimension.borelFactorization_of
/--
info: 'TopComb.BorelDimension.borelFactorization_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.borelFactorization_of

#check @TopComb.BorelDimension.borelFormula
/--
info: 'TopComb.BorelDimension.borelFormula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.borelFormula

#check @TopComb.BorelDimension.borelFormula_of_finitistic
/--
info: 'TopComb.BorelDimension.borelFormula_of_finitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.borelFormula_of_finitistic

#check @TopComb.BorelDimension.connecting_eq_zero_iff
/--
info: 'TopComb.BorelDimension.connecting_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.connecting_eq_zero_iff

#check @TopComb.BorelDimension.exists_connecting_eq
/--
info: 'TopComb.BorelDimension.exists_connecting_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_connecting_eq

#check @TopComb.BorelDimension.bijective_mul_euler
/--
info: 'TopComb.BorelDimension.bijective_mul_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.bijective_mul_euler

#check @TopComb.BorelDimension.exists_class_of_cover
/--
info: 'TopComb.BorelDimension.exists_class_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDimension.exists_class_of_cover

#check @TopComb.TorusEuler.exists_isThomClass
/--
info: 'TopComb.TorusEuler.exists_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.exists_isThomClass

#check @TopComb.TorusEuler.exists_isEuler
/--
info: 'TopComb.TorusEuler.exists_isEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.exists_isEuler

#check @TopComb.TorusEuler.le_of_annihilates
/--
info: 'TopComb.TorusEuler.le_of_annihilates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.le_of_annihilates

#check @TopComb.TorusEuler.exists_euler_eq_product
/--
info: 'TopComb.TorusEuler.exists_euler_eq_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.exists_euler_eq_product

#check @TopComb.TorusEuler.ker_baseMap_eq_span
/--
info: 'TopComb.TorusEuler.ker_baseMap_eq_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.ker_baseMap_eq_span

#check @TopComb.TorusEuler.exists_annihilates_along
/--
info: 'TopComb.TorusEuler.exists_annihilates_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.exists_annihilates_along

#check @TopComb.TorusEuler.exists_isShiftedSphere_fixed
/--
info: 'TopComb.TorusEuler.exists_isShiftedSphere_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusEuler.exists_isShiftedSphere_fixed

#check @TopComb.TorusWeights.torusRingEquiv_weightForm
/--
info: 'TopComb.TorusWeights.torusRingEquiv_weightForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusWeights.torusRingEquiv_weightForm

#check @TopComb.TorusWeights.exists_associated_pow
/--
info: 'TopComb.TorusWeights.exists_associated_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusWeights.exists_associated_pow

#check @TopComb.kills_mul_self
/--
info: 'TopComb.kills_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kills_mul_self

#check @TopComb.annihilatorLocalization
/--
info: 'TopComb.annihilatorLocalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorLocalization

#check @TopComb.OrbitCover.annihilatorLocalization
/--
info: 'TopComb.OrbitCover.annihilatorLocalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCover.annihilatorLocalization

#check @TopComb.CoverLocalization.localization
/--
info: 'TopComb.CoverLocalization.localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoverLocalization.localization

#check @TopComb.mem_annihilatorFamily_iff_quotient
/--
info: 'TopComb.mem_annihilatorFamily_iff_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_annihilatorFamily_iff_quotient

#check @TopComb.annihilatorFamily_scalarPowers
/--
info: 'TopComb.annihilatorFamily_scalarPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily_scalarPowers

#check @TopComb.borelFamily_scalarPowers
/--
info: 'TopComb.borelFamily_scalarPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFamily_scalarPowers

#check @TopComb.SimplexCochains.coboundary_prod
/--
info: 'TopComb.SimplexCochains.coboundary_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.coboundary_prod

#check @TopComb.singularCup_square_eq_zero
/--
info: 'TopComb.singularCup_square_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCup_square_eq_zero

#check @TopComb.IntegralLerayHirsch.bijective_borelBaseProj
/--
info: 'TopComb.IntegralLerayHirsch.bijective_borelBaseProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_borelBaseProj

#check @TopComb.IntegralLerayHirsch.bijective_borel
/--
info: 'TopComb.IntegralLerayHirsch.bijective_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_borel

#check @TopComb.IntegralLerayHirsch.hasFiniteHomology_complZero
/--
info: 'TopComb.IntegralLerayHirsch.hasFiniteHomology_complZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.hasFiniteHomology_complZero

#check @TopComb.IntegralLerayHirsch.bijective_borelThom
/--
info: 'TopComb.IntegralLerayHirsch.bijective_borelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_borelThom

#check @TopComb.isTorsionFree_singularHomology
/--
info: 'TopComb.isTorsionFree_singularHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTorsionFree_singularHomology

#check @TopComb.finite_singularHomology_cone
/--
info: 'TopComb.finite_singularHomology_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singularHomology_cone

#check @TopComb.IntegralLerayHirsch.projective_singularHomology
/--
info: 'TopComb.IntegralLerayHirsch.projective_singularHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.projective_singularHomology

#check @TopComb.IntegralLerayHirsch.bijective_absLerayHirsch_prod
/--
info: 'TopComb.IntegralLerayHirsch.bijective_absLerayHirsch_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_absLerayHirsch_prod

#check @TopComb.IntegralLerayHirsch.bijective_pairLerayHirsch_prodPair
/--
info: 'TopComb.IntegralLerayHirsch.bijective_pairLerayHirsch_prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_pairLerayHirsch_prodPair

#check @TopComb.IntegralLerayHirsch.bijective_chart
/--
info: 'TopComb.IntegralLerayHirsch.bijective_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralLerayHirsch.bijective_chart

#check @TopComb.bijective_pairLerayHirsch_of_numeration
/--
info: 'TopComb.bijective_pairLerayHirsch_of_numeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_numeration

#check @TopComb.bijective_pairLerayHirsch_of_numerationCover
/--
info: 'TopComb.bijective_pairLerayHirsch_of_numerationCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_numerationCover

#check @TopComb.exists_classifyingSpace_numeration
/--
info: 'TopComb.exists_classifyingSpace_numeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_classifyingSpace_numeration
