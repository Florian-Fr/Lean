module

import TopComb.EulerCharacteristicBundles.UniverseChange
import TopComb.EulerCharacteristicBundles.ProductFormula
import TopComb.EulerCharacteristicBundles.AcyclicFibres
import TopComb.EulerCharacteristicBundles.WeylAcyclic
import TopComb.EulerCharacteristicBundles.TorusTrick
import TopComb.EulerCharacteristicBundles.BundleFormula
import TopComb.EulerCharacteristicBundles.OrbitFactor
import TopComb.EulerCharacteristicBundles.ProductStratum
import TopComb.EulerCharacteristicBundles.ProductSum
import TopComb.EulerCharacteristicBundles.RetractRing
import TopComb.EulerCharacteristicBundles.Compactification
import TopComb.EulerCharacteristicBundles.BundleRetracts
import TopComb.AdditiveInvariant.RetractsOver.Fibre
import TopComb.AdditiveInvariant.RetractsOver.PointClass
import TopComb.AdditiveInvariant.RetractsOver.Stratum
import TopComb.AdditiveInvariant.RetractsOver.TypeSum
import TopComb.AdditiveInvariant.RetractsOver.Additivity
import TopComb.AdditiveInvariant.RetractsOver.RetractGroup
import TopComb.AdditiveInvariant.RetractsOver.TypeBundle
import TopComb.AdditiveInvariant.RetractsOver.TrivialFactors
import TopComb.AdditiveInvariant.RetractsOver.ComponentSpace

/-! # Axiom audit of bundles of Euclidean neighbourhood retracts and retracts over a `G`-space

The main definitions and results of `TopComb/EulerCharacteristicBundles/` (Euler characteristics of
bundles with compact structure group, products of compact `G`-ENRs, the ring `U'(G)`) and of
`TopComb/AdditiveInvariant/RetractsOver/` (the groups `U(G; X)` of compact `G`-ENRs over `X`,
`π(X)`-spaces), after T. tom Dieck, *Transformation Groups*, II(8.13) and IV, Section 1. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

/-! ## `TopComb.EulerCharacteristicBundles.UniverseChange` -/

#check @ModuleCat.homologyEquivOfUniv_naturality
/--
info: 'ModuleCat.homologyEquivOfUniv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ModuleCat.homologyEquivOfUniv_naturality

#check @TopComb.Cech.cohomologyEquivOfUniv
/--
info: 'TopComb.Cech.cohomologyEquivOfUniv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyEquivOfUniv

#check @ModuleCat.homologyEquivOfUniv
/--
info: 'ModuleCat.homologyEquivOfUniv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ModuleCat.homologyEquivOfUniv

#check @TopComb.Smith.RelChain.mapUniv
/--
info: 'TopComb.Smith.RelChain.mapUniv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.mapUniv

/-! ## `TopComb.EulerCharacteristicBundles.ProductFormula` -/

#check @TopComb.Cech.cohomologyEquivOfHomeomorph
/--
info: 'TopComb.Cech.cohomologyEquivOfHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyEquivOfHomeomorph

#check @TopComb.IsENR.eulerChar_prod_univ
/--
info: 'TopComb.IsENR.eulerChar_prod_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_prod_univ

#check @TopComb.IsENR.eulerChar_prod_pair
/--
info: 'TopComb.IsENR.eulerChar_prod_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_prod_pair

/-! ## `TopComb.EulerCharacteristicBundles.AcyclicFibres` -/

#check @TopComb.Cech.subsingleton_cohomology_of_fibres
/--
info: 'TopComb.Cech.subsingleton_cohomology_of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_fibres

#check @TopComb.Cech.cohomologyEquivOfAcyclicFibres
/--
info: 'TopComb.Cech.cohomologyEquivOfAcyclicFibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyEquivOfAcyclicFibres

/-! ## `TopComb.EulerCharacteristicBundles.WeylAcyclic` -/

#check @TopComb.exists_torus_isAcyclicFor
/--
info: 'TopComb.exists_torus_isAcyclicFor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_torus_isAcyclicFor

#check @TopComb.finrank_singularHomology_quotient_maximalTorus
/--
info: 'TopComb.finrank_singularHomology_quotient_maximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_singularHomology_quotient_maximalTorus

#check @TopComb.quotient_normalizer_maximalTorus
/--
info: 'TopComb.quotient_normalizer_maximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotient_normalizer_maximalTorus

#check @TopComb.Cech.isAcyclicFor_of_finrank
/--
info: 'TopComb.Cech.isAcyclicFor_of_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicFor_of_finrank

/-! ## `TopComb.EulerCharacteristicBundles.TorusTrick` -/

#check @TopComb.eulerChar_orbit_prod_of_torus
/--
info: 'TopComb.eulerChar_orbit_prod_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orbit_prod_of_torus

/-! ## `TopComb.EulerCharacteristicBundles.BundleFormula` -/

#check @TopComb.eulerChar_orbit_prod
/--
info: 'TopComb.eulerChar_orbit_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orbit_prod

#check @TopComb.IsGENR.eulerChar_orbit_prod
/--
info: 'TopComb.IsGENR.eulerChar_orbit_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_orbit_prod

#check @TopComb.eulerChar_orbit_eq_of_isAcyclicFor
/--
info: 'TopComb.eulerChar_orbit_eq_of_isAcyclicFor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orbit_eq_of_isAcyclicFor

#check @TopComb.IsGENR.eulerChar_of_associatedBundle
/--
info: 'TopComb.IsGENR.eulerChar_of_associatedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_of_associatedBundle

#check @TopComb.eulerChar_orbit_torus
/--
info: 'TopComb.eulerChar_orbit_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orbit_torus

/-! ## `TopComb.EulerCharacteristicBundles.OrbitFactor` -/

#check @TopComb.IsGENR.fixedPoints_normalizerQuotient
/--
info: 'TopComb.IsGENR.fixedPoints_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedPoints_normalizerQuotient

#check @TopComb.orbitFactorProdAction
/--
info: 'TopComb.orbitFactorProdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitFactorProdAction

#check @TopComb.orbitFactorAction
/--
info: 'TopComb.orbitFactorAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitFactorAction

#check @TopComb.IsGENR.isGENR_orbitFactorProd
/--
info: 'TopComb.IsGENR.isGENR_orbitFactorProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isGENR_orbitFactorProd

/-! ## `TopComb.EulerCharacteristicBundles.ProductStratum` -/

#check @TopComb.eulerChar_fixedOrbitSpace_prod_pair
/--
info: 'TopComb.eulerChar_fixedOrbitSpace_prod_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedOrbitSpace_prod_pair

/-! ## `TopComb.EulerCharacteristicBundles.ProductSum` -/

#check @TopComb.IsGENR.fixedOrbitEulerChar_prod
/--
info: 'TopComb.IsGENR.fixedOrbitEulerChar_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedOrbitEulerChar_prod

/-! ## `TopComb.EulerCharacteristicBundles.RetractRing` -/

#check @TopComb.EulerClassGroup.isNilpotent_orbit
/--
info: 'TopComb.EulerClassGroup.isNilpotent_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.isNilpotent_orbit

#check @TopComb.EulerClassGroup.of_mul_of
/--
info: 'TopComb.EulerClassGroup.of_mul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_mul_of

#check @TopComb.EulerClassGroup.mulHom_eq_mul
/--
info: 'TopComb.EulerClassGroup.mulHom_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulHom_eq_mul

#check @TopComb.EulerClassGroup.of_prod_congr_of
/--
info: 'TopComb.EulerClassGroup.of_prod_congr_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_prod_congr_of

#check @TopComb.EulerClassGroup.exists_forall_orbit_pow_eq_zero
/--
info: 'TopComb.EulerClassGroup.exists_forall_orbit_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.exists_forall_orbit_pow_eq_zero

/-! ## `TopComb.EulerCharacteristicBundles.Compactification` -/

#check @TopComb.Cech.cohomologyFG_compactification_iff
/--
info: 'TopComb.Cech.cohomologyFG_compactification_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_compactification_iff

#check @TopComb.Cech.eulerChar_compactification
/--
info: 'TopComb.Cech.eulerChar_compactification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_compactification

/-! ## `TopComb.EulerCharacteristicBundles.BundleRetracts` -/

#check @TopComb.IsENR.of_countable_isOpen_cover
/--
info: 'TopComb.IsENR.of_countable_isOpen_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.of_countable_isOpen_cover

#check @TopComb.IsENR.of_isFiberBundle
/--
info: 'TopComb.IsENR.of_isFiberBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.of_isFiberBundle

/-! ## `TopComb.AdditiveInvariant.RetractsOver.Fibre` -/

#check @TopComb.IsGENR.isGENR_fiber
/--
info: 'TopComb.IsGENR.isGENR_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isGENR_fiber

#check @TopComb.isClopen_fiber
/--
info: 'TopComb.isClopen_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_fiber

#check @TopComb.IsENR.locallyPathConnectedSpace
/--
info: 'TopComb.IsENR.locallyPathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.locallyPathConnectedSpace

#check @TopComb.isLocallyConstant_fixedPointComponent
/--
info: 'TopComb.isLocallyConstant_fixedPointComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyConstant_fixedPointComponent

#check @TopComb.IsGENR.isENR_fiberOrbit
/--
info: 'TopComb.IsGENR.isENR_fiberOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isENR_fiberOrbit

/-! ## `TopComb.AdditiveInvariant.RetractsOver.PointClass` -/

#check @TopComb.isGENR_of_finite_t2Space
/--
info: 'TopComb.isGENR_of_finite_t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_finite_t2Space

#check @TopComb.exists_smul_mem_fiber
/--
info: 'TopComb.exists_smul_mem_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_mem_fiber

#check @TopComb.mk_le_pointComponentClass
/--
info: 'TopComb.mk_le_pointComponentClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_le_pointComponentClass

#check @TopComb.IsGENR.finite_range_pointComponentClass
/--
info: 'TopComb.IsGENR.finite_range_pointComponentClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.finite_range_pointComponentClass

#check @TopComb.pointComponentClass_eq_mk_iff
/--
info: 'TopComb.pointComponentClass_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointComponentClass_eq_mk_iff

#check @TopComb.pointComponentClass
/--
info: 'TopComb.pointComponentClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointComponentClass

#check @TopComb.strictFiber
/--
info: 'TopComb.strictFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictFiber

/-! ## `TopComb.AdditiveInvariant.RetractsOver.Stratum` -/

#check @TopComb.cosetHom
/--
info: 'TopComb.cosetHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetHom

#check @TopComb.IsGENR.eulerChar_stratum
/--
info: 'TopComb.IsGENR.eulerChar_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_stratum

#check @TopComb.finite_t2Space_cosetFiber
/--
info: 'TopComb.finite_t2Space_cosetFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_t2Space_cosetFiber

#check @TopComb.cosetFiberMap
/--
info: 'TopComb.cosetFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFiberMap

#check @TopComb.componentEulerChar
/--
info: 'TopComb.componentEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentEulerChar

#check @TopComb.cosetFiber
/--
info: 'TopComb.cosetFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFiber

/-! ## `TopComb.AdditiveInvariant.RetractsOver.TypeSum` -/

#check @TopComb.IsGENR.eulerChar_fiberOrbit
/--
info: 'TopComb.IsGENR.eulerChar_fiberOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fiberOrbit

#check @TopComb.cosetFiberNumber
/--
info: 'TopComb.cosetFiberNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFiberNumber

/-! ## `TopComb.AdditiveInvariant.RetractsOver.Additivity` -/

#check @TopComb.IsGENR.fiberEulerChar_prod_negComplex
/--
info: 'TopComb.IsGENR.fiberEulerChar_prod_negComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fiberEulerChar_prod_negComplex

#check @TopComb.IsGENR.fiberEulerChar_eq_of_isGHomotopyEquiv
/--
info: 'TopComb.IsGENR.fiberEulerChar_eq_of_isGHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fiberEulerChar_eq_of_isGHomotopyEquiv

#check @TopComb.fiberEulerChar
/--
info: 'TopComb.fiberEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEulerChar

#check @TopComb.IsGENR.fiberEulerChar_sum
/--
info: 'TopComb.IsGENR.fiberEulerChar_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fiberEulerChar_sum

#check @TopComb.GSpaceCat.points_of_isPushout
/--
info: 'TopComb.GSpaceCat.points_of_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.points_of_isPushout

#check @TopComb.IsGENR.fiberEulerChar_isPushout
/--
info: 'TopComb.IsGENR.fiberEulerChar_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fiberEulerChar_isPushout

/-! ## `TopComb.AdditiveInvariant.RetractsOver.RetractGroup` -/

#check @TopComb.RetractClassGroupOver.of_surjective
/--
info: 'TopComb.RetractClassGroupOver.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_surjective

#check @TopComb.RetractClassGroupOver.injective_eulerHom_out
/--
info: 'TopComb.RetractClassGroupOver.injective_eulerHom_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.injective_eulerHom_out

#check @TopComb.CompactGENROver
/--
info: 'TopComb.CompactGENROver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver

#check @TopComb.CompactGENROver.compact
/--
info: 'TopComb.CompactGENROver.compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.compact

#check @TopComb.RetractClassGroupOver.of_eq_finsum
/--
info: 'TopComb.RetractClassGroupOver.of_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_eq_finsum

#check @TopComb.RetractClassGroupOver.card_cosetFiber
/--
info: 'TopComb.RetractClassGroupOver.card_cosetFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.card_cosetFiber

#check @TopComb.RetractClassGroupOver.ext_eulerHom
/--
info: 'TopComb.RetractClassGroupOver.ext_eulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.ext_eulerHom

#check @TopComb.RetractClassGroupOver.basis_apply
/--
info: 'TopComb.RetractClassGroupOver.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.basis_apply

#check @TopComb.CompactGENROver.ofComplex
/--
info: 'TopComb.CompactGENROver.ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.ofComplex

#check @TopComb.RetractClassGroupOver.eulerHom
/--
info: 'TopComb.RetractClassGroupOver.eulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.eulerHom

#check @TopComb.RetractClassGroupOver.universalEquiv_mk
/--
info: 'TopComb.RetractClassGroupOver.universalEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.universalEquiv_mk

#check @TopComb.RetractClassGroupOver
/--
info: 'TopComb.RetractClassGroupOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver

#check @TopComb.RetractClassGroupOver.of
/--
info: 'TopComb.RetractClassGroupOver.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of

#check @TopComb.RetractClassGroupOver.of_orbit
/--
info: 'TopComb.RetractClassGroupOver.of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_orbit

#check @TopComb.RetractClassGroupOver.fiberEulerChar_eq_fiberEuler
/--
info: 'TopComb.RetractClassGroupOver.fiberEulerChar_eq_fiberEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.fiberEulerChar_eq_fiberEuler

#check @TopComb.RetractClassGroupOver.basis
/--
info: 'TopComb.RetractClassGroupOver.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.basis

#check @TopComb.RetractClassGroupOver.universalEquiv
/--
info: 'TopComb.RetractClassGroupOver.universalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.universalEquiv

#check @TopComb.RetractClassGroupOver.of_eq_of_iff
/--
info: 'TopComb.RetractClassGroupOver.of_eq_of_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_eq_of_iff

#check @TopComb.RetractClassGroupOver.of_add_of
/--
info: 'TopComb.RetractClassGroupOver.of_add_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_add_of

/-! ## `TopComb.AdditiveInvariant.RetractsOver.TypeBundle` -/

#check @TopComb.IsGENR.componentEulerChar_eq
/--
info: 'TopComb.IsGENR.componentEulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerChar_eq

#check @TopComb.IsGENR.exists_trivialization_typeStratum
/--
info: 'TopComb.IsGENR.exists_trivialization_typeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_trivialization_typeStratum

#check @TopComb.typeStratum
/--
info: 'TopComb.typeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.typeStratum

#check @TopComb.typeStratumOrbitProj
/--
info: 'TopComb.typeStratumOrbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.typeStratumOrbitProj

#check @TopComb.IsGENR.exists_trivialization_fiber
/--
info: 'TopComb.IsGENR.exists_trivialization_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_trivialization_fiber

#check @TopComb.IsGENR.eulerChar_onePoint_fiberOrbit
/--
info: 'TopComb.IsGENR.eulerChar_onePoint_fiberOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_onePoint_fiberOrbit

#check @TopComb.typeStratumProj
/--
info: 'TopComb.typeStratumProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.typeStratumProj

/-! ## `TopComb.AdditiveInvariant.RetractsOver.TrivialFactors` -/

#check @TopComb.CompactGENROver.t2Space
/--
info: 'TopComb.CompactGENROver.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.t2Space

#check @TopComb.fiberEulerChar_eq_fixedOrbitEulerChar
/--
info: 'TopComb.fiberEulerChar_eq_fixedOrbitEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEulerChar_eq_fixedOrbitEulerChar

#check @TopComb.CompactGENROver.prodTrivial
/--
info: 'TopComb.CompactGENROver.prodTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.prodTrivial

#check @TopComb.RetractClassGroupOver.pointEquiv
/--
info: 'TopComb.RetractClassGroupOver.pointEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.pointEquiv

#check @TopComb.RetractClassGroupOver.of_prodTrivial
/--
info: 'TopComb.RetractClassGroupOver.of_prodTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_prodTrivial

/-! ## `TopComb.AdditiveInvariant.RetractsOver.ComponentSpace` -/

#check @TopComb.ComponentSpace.smul_pt
/--
info: 'TopComb.ComponentSpace.smul_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.smul_pt

#check @TopComb.ComponentSpace.isMap_cellMap
/--
info: 'TopComb.ComponentSpace.isMap_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.isMap_cellMap

#check @TopComb.ComponentSpace.restrict_apply
/--
info: 'TopComb.ComponentSpace.restrict_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.restrict_apply

#check @TopComb.ComponentSpace.functor
/--
info: 'TopComb.ComponentSpace.functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.functor

#check @TopComb.ComponentSpace.isClosed_of_forall
/--
info: 'TopComb.ComponentSpace.isClosed_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.isClosed_of_forall

#check @TopComb.ComponentSpace
/--
info: 'TopComb.ComponentSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace

#check @TopComb.ComponentSpace.sub_subset
/--
info: 'TopComb.ComponentSpace.sub_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.sub_subset

#check @TopComb.ComponentSpace.exists_mem
/--
info: 'TopComb.ComponentSpace.exists_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.exists_mem

#check @TopComb.ComponentSpace.ofMap
/--
info: 'TopComb.ComponentSpace.ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.ofMap

#check @TopComb.ComponentSpace.isGCofibration_cellMap
/--
info: 'TopComb.ComponentSpace.isGCofibration_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.isGCofibration_cellMap

#check @TopComb.ComponentSpace.bijective_hom_apply_one
/--
info: 'TopComb.ComponentSpace.bijective_hom_apply_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.bijective_hom_apply_one

#check @TopComb.ComponentSpace.restrict
/--
info: 'TopComb.ComponentSpace.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.restrict

#check @TopComb.ComponentSpace.IsMap
/--
info: 'TopComb.ComponentSpace.IsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.IsMap

#check @TopComb.ComponentSpace.cell
/--
info: 'TopComb.ComponentSpace.cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.cell

#check @TopComb.ComponentSpace.cellMap
/--
info: 'TopComb.ComponentSpace.cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.cellMap

#check @TopComb.ComponentSpace.pushout
/--
info: 'TopComb.ComponentSpace.pushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.pushout
