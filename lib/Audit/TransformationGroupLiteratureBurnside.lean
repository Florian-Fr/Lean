module

import TopComb.BurnsideRingLie.Characters.IndecomposableIdempotents
import TopComb.BurnsideRingLie.ClopenMarks
import TopComb.BurnsideRingLie.Finiteness
import TopComb.BurnsideRingLie.GhostBasis
import TopComb.BurnsideRingLie.PrimeIdeals
import TopComb.BurnsideRingLie.PrimeParameters
import TopComb.BurnsideRingLie.RationalSpectrum
import TopComb.CompactLie.HomogeneousEuler
import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso

/-! # Transformation group literature · Burnside -/

#check @TopComb.LieBurnsideRing.clopenIdempotent_mul_eq_zero_iff
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_mul_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_mul_eq_zero_iff

#check @TopComb.LieBurnsideRing.clopenIdempotent_compl
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_compl

#check @TopComb.LieBurnsideRing.classIdempotent_mul_of_ne
/--
info: 'TopComb.LieBurnsideRing.classIdempotent_mul_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.classIdempotent_mul_of_ne

#check @TopComb.LieBurnsideRing.sum_classIdempotent
/--
info: 'TopComb.LieBurnsideRing.sum_classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.sum_classIdempotent

#check @TopComb.LieBurnsideRing.weyl_component_bound
/--
info: 'TopComb.LieBurnsideRing.weyl_component_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weyl_component_bound

#check @TopComb.LieBurnsideRing.ClearsIntegralClosure
/--
info: 'TopComb.LieBurnsideRing.ClearsIntegralClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ClearsIntegralClosure

#check @TopComb.LieBurnsideRing.clearsIntegralClosure_iff_marks
/--
info: 'TopComb.LieBurnsideRing.clearsIntegralClosure_iff_marks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clearsIntegralClosure_iff_marks

#check @TopComb.LieBurnsideRing.clearsIntegralClosure_iff
/--
info: 'TopComb.LieBurnsideRing.clearsIntegralClosure_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clearsIntegralClosure_iff

#check @TopComb.LieBurnsideRing.least_integral_denominator
/--
info: 'TopComb.LieBurnsideRing.least_integral_denominator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.least_integral_denominator

#check @TopComb.LieBurnsideRing.weylExponent_eq_card
/--
info: 'TopComb.LieBurnsideRing.weylExponent_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent_eq_card

#check @TopComb.LieBurnsideRing.weylExponent_eq_one_of_torus
/--
info: 'TopComb.LieBurnsideRing.weylExponent_eq_one_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylExponent_eq_one_of_torus

#check @TopComb.LieBurnsideRing.natCast_mem_primeIdeal_iff
/--
info: 'TopComb.LieBurnsideRing.natCast_mem_primeIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.natCast_mem_primeIdeal_iff

#check @TopComb.LieBurnsideRing.PrimeParameters
/--
info: 'TopComb.LieBurnsideRing.PrimeParameters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.PrimeParameters

#check @TopComb.LieBurnsideRing.parameterPrime
/--
info: 'TopComb.LieBurnsideRing.parameterPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.parameterPrime

#check @TopComb.LieBurnsideRing.parameterPrime_bijective
/--
info: 'TopComb.LieBurnsideRing.parameterPrime_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.parameterPrime_bijective

#check @TopComb.eulerChar_quotient_eq_zero_iff_lieRank_lt
/--
info: 'TopComb.eulerChar_quotient_eq_zero_iff_lieRank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_eq_zero_iff_lieRank_lt

#check @TopComb.eulerChar_quotient_mul_card_weyl
/--
info: 'TopComb.eulerChar_quotient_mul_card_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_mul_card_weyl

#check @TopComb.exists_common_maximalTorus_eulerChar
/--
info: 'TopComb.exists_common_maximalTorus_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_maximalTorus_eulerChar

/-! ## Results reused from the library -/

#check @TopComb.LieBurnsideRing.idempotentsEquiv
/--
info: 'TopComb.LieBurnsideRing.idempotentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.idempotentsEquiv

#check @TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem
/--
info: 'TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem

#check @TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem
/--
info: 'TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem

#check @TopComb.LieBurnsideRing.bijective_classIdempotent
/--
info: 'TopComb.LieBurnsideRing.bijective_classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_classIdempotent

#check @TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.existsUnique_eq_primeIdeal

#check @TopComb.LieBurnsideRing.mem_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.mem_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_primeIdeal

#check @TopComb.LieBurnsideRing.rationalGhostEquiv
/--
info: 'TopComb.LieBurnsideRing.rationalGhostEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalGhostEquiv

#check @TopComb.LieBurnsideRing.rationalPrimeHomeomorph
/--
info: 'TopComb.LieBurnsideRing.rationalPrimeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rationalPrimeHomeomorph

#check @TopComb.LieBurnsideRing.basis_apply
/--
info: 'TopComb.LieBurnsideRing.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.basis_apply

#check @TopComb.LieBurnsideRing.orbit_eq_zero
/--
info: 'TopComb.LieBurnsideRing.orbit_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_eq_zero

#check @TopComb.burnsideStemEquivLie
/--
info: 'TopComb.burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquivLie

#check @TopComb.stemDegreeOver_burnsideStemEquivLie
/--
info: 'TopComb.stemDegreeOver_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_burnsideStemEquivLie
