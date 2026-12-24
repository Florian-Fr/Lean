module

import TopComb.BurnsideRingLie.CokernelExponent
import TopComb.BurnsideRingLie.FixedPointComponents
import TopComb.BurnsideRingLie.Functoriality
import TopComb.BurnsideRingLie.InducedRetracts
import TopComb.BurnsideRingLie.MaximalTorusOrbits
import TopComb.BurnsideRingLie.MultiplicativeInduction
import TopComb.BurnsideRingLie.OrbitProducts
import TopComb.BurnsideRingLie.OrthogonalGroupTwo
import TopComb.BurnsideRingLie.PrimeIdeals
import TopComb.BurnsideRingLie.RationalSpectrum
import TopComb.BurnsideRingLie.RetractMarks
import TopComb.BurnsideRingLie.SylowExtensions
import TopComb.BurnsideRingLie.TorusExtensions
import TopComb.BurnsideRingLie.UniversalGroup
import TopComb.BurnsideRingLie.UniversalRing

/-! Prime ideals, functoriality and rational structure of the Burnside ring of a compact Lie group,
classes of compact `G`-ENRs, maximal tori and Euler characteristics of homogeneous spaces; tom
Dieck, *Transformation Groups*, Sections IV.2, IV.4 and IV.7. Each `#print axioms` is guarded to
list at most Lean's three standard axioms. -/

#check @TopComb.LieBurnsideRing.orbit_top
/--
info: 'TopComb.LieBurnsideRing.orbit_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_top

#check @TopComb.LieBurnsideRing.le_of_mark_orbit_ne_zero
/--
info: 'TopComb.LieBurnsideRing.le_of_mark_orbit_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.le_of_mark_orbit_ne_zero

#check @TopComb.LieBurnsideRing.mark_orbit_self
/--
info: 'TopComb.LieBurnsideRing.mark_orbit_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_orbit_self

#check @TopComb.LieBurnsideRing.apply_of_maximal
/--
info: 'TopComb.LieBurnsideRing.apply_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.apply_of_maximal

#check @TopComb.LieBurnsideRing.le_of_repr_ne_zero
/--
info: 'TopComb.LieBurnsideRing.le_of_repr_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.le_of_repr_ne_zero

#check @TopComb.LieBurnsideRing.orbit_mul_eq
/--
info: 'TopComb.LieBurnsideRing.orbit_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_mul_eq

#check @TopComb.LieBurnsideRing.primeIdeal
/--
info: 'TopComb.LieBurnsideRing.primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeIdeal

#check @TopComb.LieBurnsideRing.mem_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.mem_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_primeIdeal

#check @TopComb.LieBurnsideRing.isPrime_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.isPrime_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isPrime_primeIdeal

#check @TopComb.LieBurnsideRing.asIdeal_primeAt_eq
/--
info: 'TopComb.LieBurnsideRing.asIdeal_primeAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.asIdeal_primeAt_eq

#check @TopComb.LieBurnsideRing.primeIdeal_congr
/--
info: 'TopComb.LieBurnsideRing.primeIdeal_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeIdeal_congr

#check @TopComb.LieBurnsideRing.mark_orbit_congr
/--
info: 'TopComb.LieBurnsideRing.mark_orbit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_orbit_congr

#check @TopComb.LieBurnsideRing.mk_eq_mk_of_primeIdeal_eq
/--
info: 'TopComb.LieBurnsideRing.mk_eq_mk_of_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mk_eq_mk_of_primeIdeal_eq

#check @TopComb.LieBurnsideRing.exists_forall_sub_mem
/--
info: 'TopComb.LieBurnsideRing.exists_forall_sub_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_forall_sub_mem

#check @TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal

#check @TopComb.LieBurnsideRing.exists_eq_mark_of_isDomain
/--
info: 'TopComb.LieBurnsideRing.exists_eq_mark_of_isDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_eq_mark_of_isDomain

#check @TopComb.IsTorusByPGroupExtension
/--
info: 'TopComb.IsTorusByPGroupExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroupExtension

#check @TopComb.IsTorusExtension.isTorusByPGroupExtension
/--
info: 'TopComb.IsTorusExtension.isTorusByPGroupExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.isTorusByPGroupExtension

#check @TopComb.exists_isPrimeExtension_of_relIndex_eq_pow
/--
info: 'TopComb.exists_isPrimeExtension_of_relIndex_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrimeExtension_of_relIndex_eq_pow

#check @TopComb.IsTorusExtension.relIndex_normalizer_ne_zero
/--
info: 'TopComb.IsTorusExtension.relIndex_normalizer_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.relIndex_normalizer_ne_zero

#check @TopComb.exists_isTorusExtension_finite
/--
info: 'TopComb.exists_isTorusExtension_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusExtension_finite

#check @TopComb.LieBurnsideRing.modEq_of_relIndex_eq_pow
/--
info: 'TopComb.LieBurnsideRing.modEq_of_relIndex_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.modEq_of_relIndex_eq_pow

#check @TopComb.LieBurnsideRing.modEq_of_torusByPGroup
/--
info: 'TopComb.LieBurnsideRing.modEq_of_torusByPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.modEq_of_torusByPGroup

#check @TopComb.LieBurnsideRing.primeIdeal_eq_of_torus
/--
info: 'TopComb.LieBurnsideRing.primeIdeal_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeIdeal_eq_of_torus

#check @TopComb.LieBurnsideRing.primeIdeal_eq_of_torusByPGroup
/--
info: 'TopComb.LieBurnsideRing.primeIdeal_eq_of_torusByPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeIdeal_eq_of_torusByPGroup

#check @TopComb.LieBurnsideRing.not_zero_dvd_mark_orbit
/--
info: 'TopComb.LieBurnsideRing.not_zero_dvd_mark_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.not_zero_dvd_mark_orbit

#check @TopComb.LieBurnsideRing.exists_isTorusExtension_of_primeIdeal_eq
/--
info: 'TopComb.LieBurnsideRing.exists_isTorusExtension_of_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_isTorusExtension_of_primeIdeal_eq

#check @TopComb.le_map_conj_of_not_dvd_relIndex
/--
info: 'TopComb.le_map_conj_of_not_dvd_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_map_conj_of_not_dvd_relIndex

#check @TopComb.exists_sylow_preimage
/--
info: 'TopComb.exists_sylow_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sylow_preimage

#check @TopComb.map_conj_connectedComponent_le
/--
info: 'TopComb.map_conj_connectedComponent_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_connectedComponent_le

#check @TopComb.le_normalizer_of_not_dvd_index
/--
info: 'TopComb.le_normalizer_of_not_dvd_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_normalizer_of_not_dvd_index

#check @TopComb.LieBurnsideRing.exists_extension_of_primeIdeal_eq
/--
info: 'TopComb.LieBurnsideRing.exists_extension_of_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_extension_of_primeIdeal_eq

#check @TopComb.LocallyConstant.exists_natCast_mul_eq_intCast
/--
info: 'TopComb.LocallyConstant.exists_natCast_mul_eq_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstant.exists_natCast_mul_eq_intCast

#check @TopComb.compactSpace_finiteWeylClasses
/--
info: 'TopComb.compactSpace_finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_finiteWeylClasses

#check @TopComb.totallyDisconnectedSpace_finiteWeylClasses
/--
info: 'TopComb.totallyDisconnectedSpace_finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totallyDisconnectedSpace_finiteWeylClasses

#check @TopComb.LieBurnsideRing.exists_smul_mem_range_ghost
/--
info: 'TopComb.LieBurnsideRing.exists_smul_mem_range_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_smul_mem_range_ghost

#check @TopComb.LieBurnsideRing.ghostRat
/--
info: 'TopComb.LieBurnsideRing.ghostRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostRat

#check @TopComb.LieBurnsideRing.ghostRat_apply
/--
info: 'TopComb.LieBurnsideRing.ghostRat_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostRat_apply

#check @TopComb.LieBurnsideRing.rationalGhost
/--
info: 'TopComb.LieBurnsideRing.rationalGhost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalGhost

#check @TopComb.LieBurnsideRing.rationalGhost_tmul
/--
info: 'TopComb.LieBurnsideRing.rationalGhost_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalGhost_tmul

#check @TopComb.LieBurnsideRing.exists_natCast_smul_eq_one_tmul
/--
info: 'TopComb.LieBurnsideRing.exists_natCast_smul_eq_one_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_natCast_smul_eq_one_tmul

#check @TopComb.LieBurnsideRing.injective_rationalGhost
/--
info: 'TopComb.LieBurnsideRing.injective_rationalGhost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.injective_rationalGhost

#check @TopComb.LieBurnsideRing.exists_natCast_smul_eq_ghostRat
/--
info: 'TopComb.LieBurnsideRing.exists_natCast_smul_eq_ghostRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_natCast_smul_eq_ghostRat

#check @TopComb.LieBurnsideRing.bijective_rationalGhost
/--
info: 'TopComb.LieBurnsideRing.bijective_rationalGhost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_rationalGhost

#check @TopComb.LieBurnsideRing.rationalGhostEquiv
/--
info: 'TopComb.LieBurnsideRing.rationalGhostEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalGhostEquiv

#check @TopComb.LieBurnsideRing.rationalMark
/--
info: 'TopComb.LieBurnsideRing.rationalMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalMark

#check @TopComb.LieBurnsideRing.rationalMark_tmul
/--
info: 'TopComb.LieBurnsideRing.rationalMark_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalMark_tmul

#check @TopComb.LieBurnsideRing.rationalGhost_apply
/--
info: 'TopComb.LieBurnsideRing.rationalGhost_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalGhost_apply

#check @TopComb.LieBurnsideRing.rationalPrime
/--
info: 'TopComb.LieBurnsideRing.rationalPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalPrime

#check @TopComb.LieBurnsideRing.mem_rationalPrime
/--
info: 'TopComb.LieBurnsideRing.mem_rationalPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_rationalPrime

#check @TopComb.LieBurnsideRing.comap_rationalGhost_pointPrime
/--
info: 'TopComb.LieBurnsideRing.comap_rationalGhost_pointPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.comap_rationalGhost_pointPrime

#check @TopComb.LieBurnsideRing.rationalPrimeHomeomorph
/--
info: 'TopComb.LieBurnsideRing.rationalPrimeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalPrimeHomeomorph

#check @TopComb.LieBurnsideRing.rationalPrimeHomeomorph_apply
/--
info: 'TopComb.LieBurnsideRing.rationalPrimeHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalPrimeHomeomorph_apply

#check @TopComb.LieBurnsideRing.mem_nonZeroDivisors_iff
/--
info: 'TopComb.LieBurnsideRing.mem_nonZeroDivisors_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_nonZeroDivisors_iff

#check @TopComb.LieBurnsideRing.isFractionRing
/--
info: 'TopComb.LieBurnsideRing.isFractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isFractionRing

#check @TopComb.LieBurnsideRing.isIntegral_iff
/--
info: 'TopComb.LieBurnsideRing.isIntegral_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIntegral_iff

#check @TopComb.normalizerActionFixedPoints
/--
info: 'TopComb.normalizerActionFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerActionFixedPoints

#check @TopComb.continuousConstSMul_normalizerActionFixedPoints
/--
info: 'TopComb.continuousConstSMul_normalizerActionFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_normalizerActionFixedPoints

#check @TopComb.cosetFixedPointMap
/--
info: 'TopComb.cosetFixedPointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFixedPointMap

#check @TopComb.cosetFixedPointMap_smul
/--
info: 'TopComb.cosetFixedPointMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFixedPointMap_smul

#check @TopComb.continuous_cosetFixedPointMap
/--
info: 'TopComb.continuous_cosetFixedPointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cosetFixedPointMap

#check @TopComb.eulerChar_fixedPoints_pair
/--
info: 'TopComb.eulerChar_fixedPoints_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedPoints_pair

#check @TopComb.EulerClassGroup.of_eq_add_and_fixedEulerChar_eq_add
/--
info: 'TopComb.EulerClassGroup.of_eq_add_and_fixedEulerChar_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_eq_add_and_fixedEulerChar_eq_add

#check @TopComb.EulerClassGroup.marksHom_of_apply
/--
info: 'TopComb.EulerClassGroup.marksHom_of_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_of_apply

#check @TopComb.EulerClassGroup.marksHom_of
/--
info: 'TopComb.EulerClassGroup.marksHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_of

#check @TopComb.CompactGENR.marks_mem_burnsideSubring
/--
info: 'TopComb.CompactGENR.marks_mem_burnsideSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.marks_mem_burnsideSubring

#check @TopComb.LieBurnsideRing.ofGENR
/--
info: 'TopComb.LieBurnsideRing.ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR

#check @TopComb.LieBurnsideRing.mark_ofGENR
/--
info: 'TopComb.LieBurnsideRing.mark_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_ofGENR

#check @TopComb.LieBurnsideRing.ofGENR_ofFiniteGComplex
/--
info: 'TopComb.LieBurnsideRing.ofGENR_ofFiniteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR_ofFiniteGComplex

#check @TopComb.LieBurnsideRing.ofGENR_eq_iff
/--
info: 'TopComb.LieBurnsideRing.ofGENR_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR_eq_iff

#check @TopComb.LieBurnsideRing.ofGENR_surjective
/--
info: 'TopComb.LieBurnsideRing.ofGENR_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR_surjective

#check @TopComb.LieBurnsideRing.ofGENR_prod
/--
info: 'TopComb.LieBurnsideRing.ofGENR_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR_prod

#check @TopComb.LieBurnsideRing.ofGENR_sum
/--
info: 'TopComb.LieBurnsideRing.ofGENR_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ofGENR_sum

#check @TopComb.repr_finsum_smul
/--
info: 'TopComb.repr_finsum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repr_finsum_smul

#check @TopComb.orbitTypeEulerChar_nonneg
/--
info: 'TopComb.orbitTypeEulerChar_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeEulerChar_nonneg

#check @TopComb.EulerClassGroup.repr_of
/--
info: 'TopComb.EulerClassGroup.repr_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.repr_of

#check @TopComb.LieBurnsideRing.repr_ofGENR
/--
info: 'TopComb.LieBurnsideRing.repr_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.repr_ofGENR

#check @TopComb.LieBurnsideRing.orbit_mul_orbit
/--
info: 'TopComb.LieBurnsideRing.orbit_mul_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_mul_orbit

#check @TopComb.LieBurnsideRing.repr_orbit_mul_orbit_nonneg
/--
info: 'TopComb.LieBurnsideRing.repr_orbit_mul_orbit_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.repr_orbit_mul_orbit_nonneg

#check @TopComb.stabilizer_eq_map_of_quotient
/--
info: 'TopComb.stabilizer_eq_map_of_quotient' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_map_of_quotient

#check @TopComb.finite_range_orbitTypeOf_quotient
/--
info: 'TopComb.finite_range_orbitTypeOf_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_quotient

#check @TopComb.IsLocallyOrbitContractible.of_quotient
/--
info: 'TopComb.IsLocallyOrbitContractible.of_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractible.of_quotient

#check @TopComb.IsGENR.of_quotientMap
/--
info: 'TopComb.IsGENR.of_quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_quotientMap

#check @TopComb.leftRightAction
/--
info: 'TopComb.leftRightAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftRightAction

#check @TopComb.IsGENR.twistedProduct
/--
info: 'TopComb.IsGENR.twistedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.twistedProduct

#check @TopComb.IsGENR.fixedPoints_weyl
/--
info: 'TopComb.IsGENR.fixedPoints_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedPoints_weyl

#check @TopComb.compactSpace_normalizer_subgroupSpace
/--
info: 'TopComb.compactSpace_normalizer_subgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_normalizer_subgroupSpace

#check @TopComb.compactSpace_weylGroup_subgroupSpace
/--
info: 'TopComb.compactSpace_weylGroup_subgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_weylGroup_subgroupSpace

#check @TopComb.fact_isFiniteDimRealLieGroup_subgroupSpace
/--
info: 'TopComb.fact_isFiniteDimRealLieGroup_subgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fact_isFiniteDimRealLieGroup_subgroupSpace

#check @TopComb.fact_isFiniteDimRealLieGroup_weylGroup
/--
info: 'TopComb.fact_isFiniteDimRealLieGroup_weylGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fact_isFiniteDimRealLieGroup_weylGroup

#check @TopComb.t2Space_weylGroup_subgroupSpace
/--
info: 'TopComb.t2Space_weylGroup_subgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_weylGroup_subgroupSpace

#check @TopComb.LieBurnsideRing.ringHomOfFixedPoints
/--
info: 'TopComb.LieBurnsideRing.ringHomOfFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ringHomOfFixedPoints

#check @TopComb.LieBurnsideRing.mark_ringHomOfFixedPoints
/--
info: 'TopComb.LieBurnsideRing.mark_ringHomOfFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_ringHomOfFixedPoints

#check @TopComb.LieBurnsideRing.ringHomOfFixedPoints_ofGENR
/--
info: 'TopComb.LieBurnsideRing.ringHomOfFixedPoints_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ringHomOfFixedPoints_ofGENR

#check @TopComb.CompactGENR.res
/--
info: 'TopComb.CompactGENR.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.res

#check @TopComb.CompactGENR.fixedEulerChar_res
/--
info: 'TopComb.CompactGENR.fixedEulerChar_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_res

#check @TopComb.LieBurnsideRing.res
/--
info: 'TopComb.LieBurnsideRing.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.res

#check @TopComb.LieBurnsideRing.res_ofGENR
/--
info: 'TopComb.LieBurnsideRing.res_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.res_ofGENR

#check @TopComb.LieBurnsideRing.mark_res
/--
info: 'TopComb.LieBurnsideRing.mark_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_res

#check @TopComb.LieBurnsideRing.res_id
/--
info: 'TopComb.LieBurnsideRing.res_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.res_id

#check @TopComb.LieBurnsideRing.res_comp
/--
info: 'TopComb.LieBurnsideRing.res_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.res_comp

#check @TopComb.CompactGENR.weylFixed
/--
info: 'TopComb.CompactGENR.weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.weylFixed

#check @TopComb.LieBurnsideRing.weylPreimageSpace
/--
info: 'TopComb.LieBurnsideRing.weylPreimageSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylPreimageSpace

#check @TopComb.CompactGENR.fixedEulerChar_weylFixed
/--
info: 'TopComb.CompactGENR.fixedEulerChar_weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_weylFixed

#check @TopComb.LieBurnsideRing.weylFixed
/--
info: 'TopComb.LieBurnsideRing.weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylFixed

#check @TopComb.LieBurnsideRing.weylFixed_ofGENR
/--
info: 'TopComb.LieBurnsideRing.weylFixed_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylFixed_ofGENR

#check @TopComb.LieBurnsideRing.mark_weylFixed
/--
info: 'TopComb.LieBurnsideRing.mark_weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_weylFixed

#check @TopComb.IsENR.eulerChar_eq_finsum_fiber
/--
info: 'TopComb.IsENR.eulerChar_eq_finsum_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_eq_finsum_fiber

#check @TopComb.CompactGENR.ind
/--
info: 'TopComb.CompactGENR.ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.ind

#check @TopComb.CompactGENR.indProj
/--
info: 'TopComb.CompactGENR.indProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.indProj

#check @TopComb.CompactGENR.eulerChar_fiber_ind
/--
info: 'TopComb.CompactGENR.eulerChar_fiber_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.eulerChar_fiber_ind

#check @TopComb.CompactGENR.fixedEulerChar_ind
/--
info: 'TopComb.CompactGENR.fixedEulerChar_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_ind

#check @TopComb.LieBurnsideRing.ext_mark_finite
/--
info: 'TopComb.LieBurnsideRing.ext_mark_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ext_mark_finite

#check @TopComb.LieBurnsideRing.ind
/--
info: 'TopComb.LieBurnsideRing.ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ind

#check @TopComb.LieBurnsideRing.mark_ind
/--
info: 'TopComb.LieBurnsideRing.mark_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_ind

#check @TopComb.LieBurnsideRing.ind_ofGENR
/--
info: 'TopComb.LieBurnsideRing.ind_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ind_ofGENR

#check @TopComb.LieBurnsideRing.ind_eq_zero
/--
info: 'TopComb.LieBurnsideRing.ind_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ind_eq_zero

#check @TopComb.Coinduced.RightCosets
/--
info: 'TopComb.Coinduced.RightCosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.RightCosets

#check @TopComb.Coinduced.cosetRep
/--
info: 'TopComb.Coinduced.cosetRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetRep

#check @TopComb.Coinduced.cosetFactor
/--
info: 'TopComb.Coinduced.cosetFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetFactor

#check @TopComb.Coinduced.cosetFactor_mul_cosetRep
/--
info: 'TopComb.Coinduced.cosetFactor_mul_cosetRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetFactor_mul_cosetRep

#check @TopComb.Coinduced.mk_mul_eq
/--
info: 'TopComb.Coinduced.mk_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.mk_mul_eq

#check @TopComb.Coinduced.cosetRep_mul
/--
info: 'TopComb.Coinduced.cosetRep_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetRep_mul

#check @TopComb.Coinduced.cosetFactor_mul
/--
info: 'TopComb.Coinduced.cosetFactor_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetFactor_mul

#check @TopComb.Coinduced.mk_out
/--
info: 'TopComb.Coinduced.mk_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.mk_out

#check @TopComb.Coinduced.cosetFactor_out
/--
info: 'TopComb.Coinduced.cosetFactor_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetFactor_out

#check @TopComb.Coinduced.mk_cosetRep_mul
/--
info: 'TopComb.Coinduced.mk_cosetRep_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.mk_cosetRep_mul

#check @TopComb.Coinduced.cosetFactor_mul_cosetFactor
/--
info: 'TopComb.Coinduced.cosetFactor_mul_cosetFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.cosetFactor_mul_cosetFactor

#check @TopComb.Coinduced.ofCoords
/--
info: 'TopComb.Coinduced.ofCoords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.ofCoords

#check @TopComb.Coinduced.coords
/--
info: 'TopComb.Coinduced.coords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.coords

#check @TopComb.Coinduced.ofCoords_apply
/--
info: 'TopComb.Coinduced.ofCoords_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.ofCoords_apply

#check @TopComb.Coinduced.apply_eq
/--
info: 'TopComb.Coinduced.apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.apply_eq

#check @TopComb.Coinduced.coords_smul
/--
info: 'TopComb.Coinduced.coords_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.coords_smul

#check @TopComb.Coinduced.equivCoords
/--
info: 'TopComb.Coinduced.equivCoords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.equivCoords

#check @TopComb.Coinduced.continuous_coords
/--
info: 'TopComb.Coinduced.continuous_coords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.continuous_coords

#check @TopComb.Coinduced.continuous_ofCoords
/--
info: 'TopComb.Coinduced.continuous_ofCoords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.continuous_ofCoords

#check @TopComb.Coinduced.homeomorphCoords
/--
info: 'TopComb.Coinduced.homeomorphCoords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.homeomorphCoords

#check @TopComb.Coinduced.isLocallyConstant_mk
/--
info: 'TopComb.Coinduced.isLocallyConstant_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.isLocallyConstant_mk

#check @TopComb.Coinduced.continuous_cosetFactor
/--
info: 'TopComb.Coinduced.continuous_cosetFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.continuous_cosetFactor

#check @TopComb.Coinduced.finite_rightCosets
/--
info: 'TopComb.Coinduced.finite_rightCosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.finite_rightCosets

#check @TopComb.Coinduced.coindRep
/--
info: 'TopComb.Coinduced.coindRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.coindRep

#check @TopComb.Coinduced.coindRep_apply
/--
info: 'TopComb.Coinduced.coindRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.coindRep_apply

#check @TopComb.Coinduced.continuous_coindRep
/--
info: 'TopComb.Coinduced.continuous_coindRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.continuous_coindRep

#check @TopComb.IsGENR.coinduced
/--
info: 'TopComb.IsGENR.coinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.coinduced

#check @TopComb.Coinduced.exists_homeomorph_fixedPoints
/--
info: 'TopComb.Coinduced.exists_homeomorph_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.exists_homeomorph_fixedPoints

#check @TopComb.IsENR.eulerChar_pi
/--
info: 'TopComb.IsENR.eulerChar_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_pi

#check @TopComb.LieBurnsideRing.isOpen_of_finiteIndex
/--
info: 'TopComb.LieBurnsideRing.isOpen_of_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isOpen_of_finiteIndex

#check @TopComb.CompactGENR.mulInd
/--
info: 'TopComb.CompactGENR.mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.mulInd

#check @TopComb.LieBurnsideRing.orbitStabilizer
/--
info: 'TopComb.LieBurnsideRing.orbitStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbitStabilizer

#check @TopComb.finite_orbitRel_quotient_of_finiteIndex
/--
info: 'TopComb.finite_orbitRel_quotient_of_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitRel_quotient_of_finiteIndex

#check @TopComb.CompactGENR.fixedEulerChar_mulInd
/--
info: 'TopComb.CompactGENR.fixedEulerChar_mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_mulInd

#check @TopComb.LieBurnsideRing.mulInd
/--
info: 'TopComb.LieBurnsideRing.mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mulInd

#check @TopComb.LieBurnsideRing.mark_mulInd
/--
info: 'TopComb.LieBurnsideRing.mark_mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_mulInd

#check @TopComb.LieBurnsideRing.mulInd_ofGENR
/--
info: 'TopComb.LieBurnsideRing.mulInd_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mulInd_ofGENR

#check @TopComb.LieBurnsideRing.mulInd_mul
/--
info: 'TopComb.LieBurnsideRing.mulInd_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mulInd_mul

#check @TopComb.LieBurnsideRing.mulInd_one
/--
info: 'TopComb.LieBurnsideRing.mulInd_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mulInd_one

#check @TopComb.EulerClassGroup.infiniteWeylSpan
/--
info: 'TopComb.EulerClassGroup.infiniteWeylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.infiniteWeylSpan

#check @TopComb.EulerClassGroup.properSpan
/--
info: 'TopComb.EulerClassGroup.properSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.properSpan

#check @TopComb.EulerClassGroup.mulHom_orbit_mem_properSpan
/--
info: 'TopComb.EulerClassGroup.mulHom_orbit_mem_properSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulHom_orbit_mem_properSpan

#check @TopComb.EulerClassGroup.exists_iterate_mulHom_eq_zero
/--
info: 'TopComb.EulerClassGroup.exists_iterate_mulHom_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.exists_iterate_mulHom_eq_zero

#check @TopComb.EulerClassGroup.toBurnsideRing
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing

#check @TopComb.EulerClassGroup.toBurnsideRing_of
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_of

#check @TopComb.EulerClassGroup.toBurnsideRing_ofComplex
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_ofComplex

#check @TopComb.EulerClassGroup.toBurnsideRing_surjective
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_surjective

#check @TopComb.EulerClassGroup.toBurnsideRing_mulHom
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_mulHom

#check @TopComb.EulerClassGroup.toBurnsideRing_point
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_point

#check @TopComb.EulerClassGroup.repr_toBurnsideRing
/--
info: 'TopComb.EulerClassGroup.repr_toBurnsideRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.repr_toBurnsideRing

#check @TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff_mem_closure
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff_mem_closure

#check @TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_eq_zero_iff

#check @TopComb.EulerClassGroup.toBurnsideRing_bijective
/--
info: 'TopComb.EulerClassGroup.toBurnsideRing_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRing_bijective

#check @TopComb.EulerClassGroup.burnsideRingEquiv
/--
info: 'TopComb.EulerClassGroup.burnsideRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.burnsideRingEquiv

#check @TopComb.EulerClassGroup.burnsideRingEquiv_of_plus
/--
info: 'TopComb.EulerClassGroup.burnsideRingEquiv_of_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.burnsideRingEquiv_of_plus

#check @TopComb.EulerClassGroup.toBurnsideRingHom
/--
info: 'TopComb.EulerClassGroup.toBurnsideRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRingHom

#check @TopComb.EulerClassGroup.toBurnsideRingHom_of
/--
info: 'TopComb.EulerClassGroup.toBurnsideRingHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRingHom_of

#check @TopComb.EulerClassGroup.toBurnsideRingHom_surjective
/--
info: 'TopComb.EulerClassGroup.toBurnsideRingHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.toBurnsideRingHom_surjective

#check @TopComb.EulerClassGroup.ker_toBurnsideRingHom
/--
info: 'TopComb.EulerClassGroup.ker_toBurnsideRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.ker_toBurnsideRingHom

#check @TopComb.IsTorusExtension.of_isTorus
/--
info: 'TopComb.IsTorusExtension.of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.of_isTorus

#check @TopComb.card_fixedSubMulAction_maximalTorus
/--
info: 'TopComb.card_fixedSubMulAction_maximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedSubMulAction_maximalTorus

#check @TopComb.relIndex_normalizer_maximalTorus_ne_zero
/--
info: 'TopComb.relIndex_normalizer_maximalTorus_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relIndex_normalizer_maximalTorus_ne_zero

#check @TopComb.relIndex_normalizer_ne_zero_of_le
/--
info: 'TopComb.relIndex_normalizer_ne_zero_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relIndex_normalizer_ne_zero_of_le

#check @TopComb.surjective_normalizer_components
/--
info: 'TopComb.surjective_normalizer_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_normalizer_components

#check @TopComb.card_normalizerQuotient_eq_mul
/--
info: 'TopComb.card_normalizerQuotient_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_normalizerQuotient_eq_mul

#check @TopComb.IsGENR.fixedEulerChar_eq_eulerChar_of_isTorus
/--
info: 'TopComb.IsGENR.fixedEulerChar_eq_eulerChar_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedEulerChar_eq_eulerChar_of_isTorus

#check @TopComb.fixedEulerChar_quotient_eq_eulerChar
/--
info: 'TopComb.fixedEulerChar_quotient_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_quotient_eq_eulerChar

#check @TopComb.eulerChar_quotient_eq_relIndex
/--
info: 'TopComb.eulerChar_quotient_eq_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_eq_relIndex

#check @TopComb.cechEulerChar_quotient_maximalTorus
/--
info: 'TopComb.cechEulerChar_quotient_maximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cechEulerChar_quotient_maximalTorus

#check @TopComb.eulerChar_quotient_normalizer_maximalTorus
/--
info: 'TopComb.eulerChar_quotient_normalizer_maximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_normalizer_maximalTorus

#check @TopComb.eulerChar_quotient_ne_zero_iff
/--
info: 'TopComb.eulerChar_quotient_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_ne_zero_iff

#check @TopComb.not_dvd_eulerChar_quotient
/--
info: 'TopComb.not_dvd_eulerChar_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_dvd_eulerChar_quotient

#check @TopComb.not_dvd_fixedEulerChar_quotient
/--
info: 'TopComb.not_dvd_fixedEulerChar_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_dvd_fixedEulerChar_quotient

#check @TopComb.exists_map_conj_le_of_isTorusByPGroup
/--
info: 'TopComb.exists_map_conj_le_of_isTorusByPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_conj_le_of_isTorusByPGroup

#check @TopComb.LieBurnsideRing.orbit_maximalTorus_mul_self
/--
info: 'TopComb.LieBurnsideRing.orbit_maximalTorus_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_maximalTorus_mul_self

#check @TopComb.IsENR.eulerChar_eq_finsum_connectedComponent
/--
info: 'TopComb.IsENR.eulerChar_eq_finsum_connectedComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_eq_finsum_connectedComponent

#check @TopComb.IsENR.exists_eulerChar_connectedComponent_ne_zero
/--
info: 'TopComb.IsENR.exists_eulerChar_connectedComponent_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_eulerChar_connectedComponent_ne_zero

#check @TopComb.image_connectedComponent_of_isClopen_range
/--
info: 'TopComb.image_connectedComponent_of_isClopen_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_connectedComponent_of_isClopen_range

#check @TopComb.isOpen_connectedComponent_quotient
/--
info: 'TopComb.isOpen_connectedComponent_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_connectedComponent_quotient

#check @TopComb.coveringDim_connectedComponent_quotient
/--
info: 'TopComb.coveringDim_connectedComponent_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_connectedComponent_quotient

#check @TopComb.eulerChar_connectedComponent_ne_zero_iff
/--
info: 'TopComb.eulerChar_connectedComponent_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_connectedComponent_ne_zero_iff

#check @TopComb.exists_coveringDim_quotient_of_isSolvable
/--
info: 'TopComb.exists_coveringDim_quotient_of_isSolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_quotient_of_isSolvable

#check @TopComb.eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer
/--
info: 'TopComb.eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_connectedComponent_ne_zero_iff_of_isSolvable_stabilizer

#check @TopComb.isSolvable_stabilizer_fixedPoints
/--
info: 'TopComb.isSolvable_stabilizer_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSolvable_stabilizer_fixedPoints

#check @TopComb.eulerChar_component_fixedPoints_ne_zero_iff
/--
info: 'TopComb.eulerChar_component_fixedPoints_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_component_fixedPoints_ne_zero_iff

#check @TopComb.OrthogonalTwo
/--
info: 'TopComb.OrthogonalTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo

#check @TopComb.OrthogonalTwo.fact_isFiniteDimRealLieGroup
/--
info: 'TopComb.OrthogonalTwo.fact_isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.fact_isFiniteDimRealLieGroup

#check @TopComb.OrthogonalTwo.rotation
/--
info: 'TopComb.OrthogonalTwo.rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.rotation

#check @TopComb.OrthogonalTwo.continuous_rotation
/--
info: 'TopComb.OrthogonalTwo.continuous_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.continuous_rotation

#check @TopComb.OrthogonalTwo.injective_rotation
/--
info: 'TopComb.OrthogonalTwo.injective_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.injective_rotation

#check @TopComb.OrthogonalTwo.coe_rotation
/--
info: 'TopComb.OrthogonalTwo.coe_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.coe_rotation

#check @TopComb.OrthogonalTwo.reflection
/--
info: 'TopComb.OrthogonalTwo.reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.reflection

#check @TopComb.OrthogonalTwo.reflection_mul_self
/--
info: 'TopComb.OrthogonalTwo.reflection_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.reflection_mul_self

#check @TopComb.OrthogonalTwo.inv_reflection
/--
info: 'TopComb.OrthogonalTwo.inv_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.inv_reflection

#check @TopComb.OrthogonalTwo.reflection_mul_rotation
/--
info: 'TopComb.OrthogonalTwo.reflection_mul_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.reflection_mul_rotation

#check @TopComb.OrthogonalTwo.det_rotation
/--
info: 'TopComb.OrthogonalTwo.det_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.det_rotation

#check @TopComb.OrthogonalTwo.det_reflection
/--
info: 'TopComb.OrthogonalTwo.det_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.det_reflection

#check @TopComb.OrthogonalTwo.exists_rotation_eq
/--
info: 'TopComb.OrthogonalTwo.exists_rotation_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.exists_rotation_eq

#check @TopComb.OrthogonalTwo.exists_eq
/--
info: 'TopComb.OrthogonalTwo.exists_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.exists_eq

#check @TopComb.OrthogonalTwo.rotation_ne
/--
info: 'TopComb.OrthogonalTwo.rotation_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.rotation_ne

#check @TopComb.OrthogonalTwo.specialOrthogonal
/--
info: 'TopComb.OrthogonalTwo.specialOrthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.specialOrthogonal

#check @TopComb.OrthogonalTwo.specialOrthogonal_eq_range
/--
info: 'TopComb.OrthogonalTwo.specialOrthogonal_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.specialOrthogonal_eq_range

#check @TopComb.OrthogonalTwo.dihedral
/--
info: 'TopComb.OrthogonalTwo.dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.dihedral

#check @TopComb.OrthogonalTwo.rotation_mem_dihedral_iff
/--
info: 'TopComb.OrthogonalTwo.rotation_mem_dihedral_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.rotation_mem_dihedral_iff

#check @TopComb.OrthogonalTwo.rotation_mul_reflection_mem_dihedral_iff
/--
info: 'TopComb.OrthogonalTwo.rotation_mul_reflection_mem_dihedral_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.rotation_mul_reflection_mem_dihedral_iff

#check @TopComb.OrthogonalTwo.reflection_mem_dihedral
/--
info: 'TopComb.OrthogonalTwo.reflection_mem_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.reflection_mem_dihedral

#check @TopComb.OrthogonalTwo.rotation_conj
/--
info: 'TopComb.OrthogonalTwo.rotation_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.rotation_conj

#check @TopComb.OrthogonalTwo.normalizer_dihedral
/--
info: 'TopComb.OrthogonalTwo.normalizer_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.normalizer_dihedral

#check @TopComb.OrthogonalTwo.dihedral_mono
/--
info: 'TopComb.OrthogonalTwo.dihedral_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.dihedral_mono

#check @TopComb.OrthogonalTwo.isClosed_dihedral
/--
info: 'TopComb.OrthogonalTwo.isClosed_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.isClosed_dihedral

#check @TopComb.OrthogonalTwo.card_circle_pow_eq_one
/--
info: 'TopComb.OrthogonalTwo.card_circle_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.card_circle_pow_eq_one

#check @TopComb.OrthogonalTwo.card_dihedral
/--
info: 'TopComb.OrthogonalTwo.card_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.card_dihedral

#check @TopComb.OrthogonalTwo.nonempty_dihedralGroup_mulEquiv
/--
info: 'TopComb.OrthogonalTwo.nonempty_dihedralGroup_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.nonempty_dihedralGroup_mulEquiv

#check @TopComb.OrthogonalTwo.relIndex_dihedral
/--
info: 'TopComb.OrthogonalTwo.relIndex_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.relIndex_dihedral

#check @TopComb.OrthogonalTwo.card_normalizerQuotient_dihedral
/--
info: 'TopComb.OrthogonalTwo.card_normalizerQuotient_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.card_normalizerQuotient_dihedral

#check @TopComb.OrthogonalTwo.isClosed_specialOrthogonal
/--
info: 'TopComb.OrthogonalTwo.isClosed_specialOrthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.isClosed_specialOrthogonal

#check @TopComb.OrthogonalTwo.index_specialOrthogonal
/--
info: 'TopComb.OrthogonalTwo.index_specialOrthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.index_specialOrthogonal

#check @TopComb.OrthogonalTwo.finite_normalizerQuotient_iff_relIndex
/--
info: 'TopComb.OrthogonalTwo.finite_normalizerQuotient_iff_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.finite_normalizerQuotient_iff_relIndex

#check @TopComb.OrthogonalTwo.infinite_normalizerQuotient_of_le
/--
info: 'TopComb.OrthogonalTwo.infinite_normalizerQuotient_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.infinite_normalizerQuotient_of_le

#check @TopComb.OrthogonalTwo.exists_sq_eq
/--
info: 'TopComb.OrthogonalTwo.exists_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.exists_sq_eq

#check @TopComb.OrthogonalTwo.finite_normalizerQuotient_iff
/--
info: 'TopComb.OrthogonalTwo.finite_normalizerQuotient_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.finite_normalizerQuotient_iff

#check @TopComb.OrthogonalTwo.primeIdeal_dihedral_eq
/--
info: 'TopComb.OrthogonalTwo.primeIdeal_dihedral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.primeIdeal_dihedral_eq

#check @TopComb.LieBurnsideRing.weylOrders
/--
info: 'TopComb.LieBurnsideRing.weylOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylOrders

#check @TopComb.LieBurnsideRing.finite_weylOrders
/--
info: 'TopComb.LieBurnsideRing.finite_weylOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finite_weylOrders

#check @TopComb.LieBurnsideRing.weylExponent
/--
info: 'TopComb.LieBurnsideRing.weylExponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent

#check @TopComb.LieBurnsideRing.weylExponent_dvd_iff
/--
info: 'TopComb.LieBurnsideRing.weylExponent_dvd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent_dvd_iff

#check @TopComb.LieBurnsideRing.weylExponent_ne_zero
/--
info: 'TopComb.LieBurnsideRing.weylExponent_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent_ne_zero

#check @TopComb.LieBurnsideRing.card_normalizerQuotient_rep
/--
info: 'TopComb.LieBurnsideRing.card_normalizerQuotient_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.card_normalizerQuotient_rep

#check @TopComb.LieBurnsideRing.weylExponent_dvd_iff_subgroup
/--
info: 'TopComb.LieBurnsideRing.weylExponent_dvd_iff_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent_dvd_iff_subgroup

#check @TopComb.LieBurnsideRing.ghostBasis_repr_ghost
/--
info: 'TopComb.LieBurnsideRing.ghostBasis_repr_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostBasis_repr_ghost

#check @TopComb.LieBurnsideRing.forall_smul_mem_range_ghost_iff
/--
info: 'TopComb.LieBurnsideRing.forall_smul_mem_range_ghost_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.forall_smul_mem_range_ghost_iff
