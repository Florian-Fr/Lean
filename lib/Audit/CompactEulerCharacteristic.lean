module

import TopComb.EulerCharacteristic.Basic
import TopComb.EulerCharacteristic.Additivity
import TopComb.EulerCharacteristic.CompactRetract
import TopComb.EulerCharacteristic.FiniteCover
import TopComb.EulerCharacteristic.TorusAction
import TopComb.EulerCharacteristic.FiniteFibre
import TopComb.EulerCharacteristic.OrbitStratum
import TopComb.EulerCharacteristic.OrbitTypeSum
import TopComb.EulerCharacteristic.ProductInvariant
import TopComb.EulerCharacteristic.NegativeSpace
import TopComb.EulerCharacteristic.RetractGroup
import TopComb.EulerCharacteristic.FreeTorusOrbits
import TopComb.EulerCharacteristic.OrbitPowers
import TopComb.EulerCharacteristic.FiniteComplexes
import TopComb.EulerCharacteristic.SingularComparison
import TopComb.EulerCharacteristic.TrivialFactor
import TopComb.EulerCharacteristic.NilpotentOrbits

/-! # Axiom audit of Euler characteristics with compact support and the group `U'(G)`

Prints the main definitions and results of `TopComb/EulerCharacteristic/` (Euler characteristics of
pairs in Čech cohomology, additivity, finite coverings, circle and torus actions, orbit type
decompositions of compact `G`-ENRs, the group of classes of compact `G`-ENRs; after T. tom Dieck,
*Transformation Groups*, Section IV.1) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/CompactEulerCharacteristic.lean`. -/

#check @TopComb.index_range_nsmul_eq_pow_finrank_mul
/--
info: 'TopComb.index_range_nsmul_eq_pow_finrank_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.index_range_nsmul_eq_pow_finrank_mul

#check @TopComb.exists_card_ker_nsmul_eq_pow
/--
info: 'TopComb.exists_card_ker_nsmul_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_ker_nsmul_eq_pow

#check @TopComb.card_eq_index_ker_mul_card_range
/--
info: 'TopComb.card_eq_index_ker_mul_card_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_eq_index_ker_mul_card_range

#check @TopComb.Cech.eulerChar
/--
info: 'TopComb.Cech.eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar

#check @TopComb.Cech.eulerChar_eq_sum
/--
info: 'TopComb.Cech.eulerChar_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_sum

#check @TopComb.Cech.card_cohomology_mod
/--
info: 'TopComb.Cech.card_cohomology_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_cohomology_mod

#check @TopComb.Cech.gradedFG_cohomology_mod
/--
info: 'TopComb.Cech.gradedFG_cohomology_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedFG_cohomology_mod

#check @TopComb.Cech.eulerChar_eq_mod
/--
info: 'TopComb.Cech.eulerChar_eq_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_mod

#check @TopComb.Cech.gradedFG_cohomologyIn_iff
/--
info: 'TopComb.Cech.gradedFG_cohomologyIn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedFG_cohomologyIn_iff

#check @TopComb.Cech.cohomologyFG_triple_middle
/--
info: 'TopComb.Cech.cohomologyFG_triple_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_triple_middle

#check @TopComb.Cech.cohomologyFG_triple_subspace
/--
info: 'TopComb.Cech.cohomologyFG_triple_subspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_triple_subspace

#check @TopComb.Cech.cohomologyFG_triple_quotient
/--
info: 'TopComb.Cech.cohomologyFG_triple_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_triple_quotient

#check @TopComb.Cech.eulerChar_triple
/--
info: 'TopComb.Cech.eulerChar_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_triple

#check @TopComb.Cech.eulerChar_congr
/--
info: 'TopComb.Cech.eulerChar_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_congr

#check @TopComb.Cech.eulerChar_eq_of_homeomorph
/--
info: 'TopComb.Cech.eulerChar_eq_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_of_homeomorph

#check @TopComb.Cech.cohomologyFG_of_homeomorph
/--
info: 'TopComb.Cech.cohomologyFG_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_homeomorph

#check @TopComb.Cech.cohomologyFG_iff_of_homeomorph
/--
info: 'TopComb.Cech.cohomologyFG_iff_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_iff_of_homeomorph

#check @TopComb.Cech.eulerChar_eq_of_homotopyEquiv
/--
info: 'TopComb.Cech.eulerChar_eq_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_of_homotopyEquiv

#check @TopComb.Cech.relHomeomorphEquiv
/--
info: 'TopComb.Cech.relHomeomorphEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relHomeomorphEquiv

#check @TopComb.Cech.eulerChar_eq_of_relHomeomorph
/--
info: 'TopComb.Cech.eulerChar_eq_of_relHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_of_relHomeomorph

#check @TopComb.Cech.cohomologyFG_iff_of_relHomeomorph
/--
info: 'TopComb.Cech.cohomologyFG_iff_of_relHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_iff_of_relHomeomorph

#check @TopComb.Cech.cohomologyFG_univ
/--
info: 'TopComb.Cech.cohomologyFG_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_univ

#check @TopComb.Cech.eulerChar_univ
/--
info: 'TopComb.Cech.eulerChar_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_univ

#check @TopComb.Cech.cohomologyFG_of_isEmpty
/--
info: 'TopComb.Cech.cohomologyFG_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_isEmpty

#check @TopComb.Cech.eulerChar_of_isEmpty
/--
info: 'TopComb.Cech.eulerChar_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_of_isEmpty

#check @TopComb.Cech.cohomologyFG_of_contractibleSpace
/--
info: 'TopComb.Cech.cohomologyFG_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_contractibleSpace

#check @TopComb.Cech.eulerChar_of_contractibleSpace
/--
info: 'TopComb.Cech.eulerChar_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_of_contractibleSpace

#check @TopComb.Cech.eulerChar_filtration
/--
info: 'TopComb.Cech.eulerChar_filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_filtration

#check @TopComb.Cech.cohomologyFG_of_disjoint_union
/--
info: 'TopComb.Cech.cohomologyFG_of_disjoint_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_disjoint_union

#check @TopComb.Cech.eulerChar_of_disjoint_union
/--
info: 'TopComb.Cech.eulerChar_of_disjoint_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_of_disjoint_union

#check @TopComb.Cech.eulerChar_of_finite
/--
info: 'TopComb.Cech.eulerChar_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_of_finite

#check @TopComb.Cech.module_finite_cohomology_of_retract
/--
info: 'TopComb.Cech.module_finite_cohomology_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_of_retract

#check @TopComb.IsENR.cohomologyFG
/--
info: 'TopComb.IsENR.cohomologyFG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.cohomologyFG

#check @TopComb.IsENR.cohomologyFG_pair
/--
info: 'TopComb.IsENR.cohomologyFG_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.cohomologyFG_pair

#check @TopComb.IsENR.eulerChar_pair
/--
info: 'TopComb.IsENR.eulerChar_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_pair

#check @TopComb.sum_eq_of_sum_zpowers_eq
/--
info: 'TopComb.sum_eq_of_sum_zpowers_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_eq_of_sum_zpowers_eq

#check @TopComb.eq_zero_of_forall_prime_dvd
/--
info: 'TopComb.eq_zero_of_forall_prime_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_forall_prime_dvd

#check @TopComb.Cech.tsum_rankENat_lt_top_of_gradedFG
/--
info: 'TopComb.Cech.tsum_rankENat_lt_top_of_gradedFG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_lt_top_of_gradedFG

#check @TopComb.Cech.eulerChar_eq_prime_mul_mod
/--
info: 'TopComb.Cech.eulerChar_eq_prime_mul_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_prime_mul_mod

#check @TopComb.Cech.eulerChar_eq_prime_mul
/--
info: 'TopComb.Cech.eulerChar_eq_prime_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_prime_mul

#check @TopComb.Cech.eulerChar_eq_card_mul_of_comm
/--
info: 'TopComb.Cech.eulerChar_eq_card_mul_of_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_card_mul_of_comm

#check @TopComb.Cech.eulerChar_eq_card_mul_of_forall_comm
/--
info: 'TopComb.Cech.eulerChar_eq_card_mul_of_forall_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_card_mul_of_forall_comm

#check @TopComb.Cech.traceSum
/--
info: 'TopComb.Cech.traceSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceSum

#check @TopComb.Cech.traceSum_one
/--
info: 'TopComb.Cech.traceSum_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceSum_one

#check @TopComb.Cech.sum_traceSum
/--
info: 'TopComb.Cech.sum_traceSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_traceSum

#check @TopComb.Cech.eulerChar_eq_card_mul
/--
info: 'TopComb.Cech.eulerChar_eq_card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_card_mul

#check @TopComb.Cech.exists_orderOf_eq_circle
/--
info: 'TopComb.Cech.exists_orderOf_eq_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_orderOf_eq_circle

#check @TopComb.Cech.eulerChar_fixedPoints_circle
/--
info: 'TopComb.Cech.eulerChar_fixedPoints_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_fixedPoints_circle

#check @TopComb.Cech.eulerChar_eq_zero_of_circle
/--
info: 'TopComb.Cech.eulerChar_eq_zero_of_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_zero_of_circle

#check @TopComb.Cech.eulerChar_fixedPoints_torus
/--
info: 'TopComb.Cech.eulerChar_fixedPoints_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_fixedPoints_torus

#check @TopComb.Cech.eulerChar_prod_finite
/--
info: 'TopComb.Cech.eulerChar_prod_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_prod_finite

#check @TopComb.Cech.eulerChar_quotient_normal
/--
info: 'TopComb.Cech.eulerChar_quotient_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_quotient_normal

#check @TopComb.Cech.orbitProdHomeomorphOfTrivial
/--
info: 'TopComb.Cech.orbitProdHomeomorphOfTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitProdHomeomorphOfTrivial

#check @TopComb.Cech.eulerChar_orbit_prod_finite
/--
info: 'TopComb.Cech.eulerChar_orbit_prod_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_orbit_prod_finite

#check @TopComb.orbitQuotientSubHomeomorph
/--
info: 'TopComb.orbitQuotientSubHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientSubHomeomorph

#check @TopComb.IsGENR.cohomologyFG_orbit_pair
/--
info: 'TopComb.IsGENR.cohomologyFG_orbit_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.cohomologyFG_orbit_pair

#check @TopComb.normalizerActionFixedOrbits
/--
info: 'TopComb.normalizerActionFixedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerActionFixedOrbits

#check @TopComb.continuousConstSMul_normalizerActionFixedOrbits
/--
info: 'TopComb.continuousConstSMul_normalizerActionFixedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_normalizerActionFixedOrbits

#check @TopComb.cosetFixedOrbitMap
/--
info: 'TopComb.cosetFixedOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFixedOrbitMap

#check @TopComb.cosetFixedOrbitMap_smul
/--
info: 'TopComb.cosetFixedOrbitMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFixedOrbitMap_smul

#check @TopComb.continuous_cosetFixedOrbitMap
/--
info: 'TopComb.continuous_cosetFixedOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cosetFixedOrbitMap

#check @TopComb.fixedPointsIn
/--
info: 'TopComb.fixedPointsIn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsIn

#check @TopComb.fixedPointsInHomeomorph
/--
info: 'TopComb.fixedPointsInHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsInHomeomorph

#check @TopComb.IsGENR.isGENR_fixedPointsIn
/--
info: 'TopComb.IsGENR.isGENR_fixedPointsIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isGENR_fixedPointsIn

#check @TopComb.fixedOrbitSpaceSubHomeomorph
/--
info: 'TopComb.fixedOrbitSpaceSubHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitSpaceSubHomeomorph

#check @TopComb.finite_t2Space_fixedOrbitSpace_quotient
/--
info: 'TopComb.finite_t2Space_fixedOrbitSpace_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_t2Space_fixedOrbitSpace_quotient

#check @TopComb.eulerChar_fixedOrbitSpace_pair
/--
info: 'TopComb.eulerChar_fixedOrbitSpace_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedOrbitSpace_pair

#check @TopComb.orbitTypeEulerChar
/--
info: 'TopComb.orbitTypeEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeEulerChar

#check @TopComb.orbitTypeEulerChar_eq_zero
/--
info: 'TopComb.orbitTypeEulerChar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeEulerChar_eq_zero

#check @TopComb.fixedOrbitSpaceCongr
/--
info: 'TopComb.fixedOrbitSpaceCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitSpaceCongr

#check @TopComb.card_fixedOrbitSpace_quotient
/--
info: 'TopComb.card_fixedOrbitSpace_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedOrbitSpace_quotient

#check @TopComb.pointsOfTypeIn
/--
info: 'TopComb.pointsOfTypeIn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfTypeIn

#check @TopComb.IsGENR.isClosed_and_isGENR_pointsOfTypeIn
/--
info: 'TopComb.IsGENR.isClosed_and_isGENR_pointsOfTypeIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isClosed_and_isGENR_pointsOfTypeIn

#check @TopComb.eulerChar_orbitTypeStratum
/--
info: 'TopComb.eulerChar_orbitTypeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orbitTypeStratum

#check @TopComb.IsGENR.eulerChar_fixedOrbitSpace_step
/--
info: 'TopComb.IsGENR.eulerChar_fixedOrbitSpace_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedOrbitSpace_step

#check @TopComb.IsGENR.eulerChar_fixedOrbitSpace_pointsOfTypeIn
/--
info: 'TopComb.IsGENR.eulerChar_fixedOrbitSpace_pointsOfTypeIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedOrbitSpace_pointsOfTypeIn

#check @TopComb.IsGENR.eulerChar_fixedOrbitSpace
/--
info: 'TopComb.IsGENR.eulerChar_fixedOrbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedOrbitSpace

#check @TopComb.Cech.eulerChar_eq_add_of_isClosed
/--
info: 'TopComb.Cech.eulerChar_eq_add_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_add_of_isClosed

#check @TopComb.Cech.eulerChar_eq_add_of_subset
/--
info: 'TopComb.Cech.eulerChar_eq_add_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_add_of_subset

#check @TopComb.Cech.eulerChar_union_add_inter
/--
info: 'TopComb.Cech.eulerChar_union_add_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_union_add_inter

#check @TopComb.fixedOrbitEulerChar
/--
info: 'TopComb.fixedOrbitEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar

#check @TopComb.fixedOrbitEulerChar_congr
/--
info: 'TopComb.fixedOrbitEulerChar_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_congr

#check @TopComb.fixedOrbitEulerChar_of_isEmpty
/--
info: 'TopComb.fixedOrbitEulerChar_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_of_isEmpty

#check @TopComb.IsGENR.isENR_fixedOrbitSpace
/--
info: 'TopComb.IsGENR.isENR_fixedOrbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isENR_fixedOrbitSpace

#check @TopComb.IsGENR.fixedOrbitEulerChar_union_add_inter
/--
info: 'TopComb.IsGENR.fixedOrbitEulerChar_union_add_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedOrbitEulerChar_union_add_inter

#check @TopComb.fixedOrbitEulerChar_sum
/--
info: 'TopComb.fixedOrbitEulerChar_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_sum

#check @TopComb.IsGENR.prod_finiteGComplex
/--
info: 'TopComb.IsGENR.prod_finiteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.prod_finiteGComplex

#check @TopComb.productEulerInvariant
/--
info: 'TopComb.productEulerInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productEulerInvariant

#check @TopComb.productEulerInvariant_apply
/--
info: 'TopComb.productEulerInvariant_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productEulerInvariant_apply

#check @TopComb.isFiniteDimRealLieGroup_punit
/--
info: 'TopComb.isFiniteDimRealLieGroup_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_punit

#check @TopComb.fixedOrbitSpacePUnitHomeomorph
/--
info: 'TopComb.fixedOrbitSpacePUnitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitSpacePUnitHomeomorph

#check @TopComb.eulerChar_prod_negComplex
/--
info: 'TopComb.eulerChar_prod_negComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_prod_negComplex

#check @TopComb.isENR_negComplex
/--
info: 'TopComb.isENR_negComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_negComplex

#check @TopComb.fixedOrbitSpaceProdHomeomorph
/--
info: 'TopComb.fixedOrbitSpaceProdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitSpaceProdHomeomorph

#check @TopComb.fixedOrbitEulerChar_prod_negComplex
/--
info: 'TopComb.fixedOrbitEulerChar_prod_negComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_prod_negComplex

#check @TopComb.CompactGENR
/--
info: 'TopComb.CompactGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR

#check @TopComb.CompactGENR.empty
/--
info: 'TopComb.CompactGENR.empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.empty

#check @TopComb.CompactGENR.sum
/--
info: 'TopComb.CompactGENR.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.sum

#check @TopComb.CompactGENR.prod
/--
info: 'TopComb.CompactGENR.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.prod

#check @TopComb.CompactGENR.trivial
/--
info: 'TopComb.CompactGENR.trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.trivial

#check @TopComb.CompactGENR.neg
/--
info: 'TopComb.CompactGENR.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.neg

#check @TopComb.CompactGENR.orbit
/--
info: 'TopComb.CompactGENR.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.orbit

#check @TopComb.CompactGENR.ofFiniteGComplex
/--
info: 'TopComb.CompactGENR.ofFiniteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.ofFiniteGComplex

#check @TopComb.eulerClassSetoid
/--
info: 'TopComb.eulerClassSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerClassSetoid

#check @TopComb.EulerClassGroup
/--
info: 'TopComb.EulerClassGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup

#check @TopComb.EulerClassGroup.of
/--
info: 'TopComb.EulerClassGroup.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of

#check @TopComb.EulerClassGroup.of_eq_of_iff
/--
info: 'TopComb.EulerClassGroup.of_eq_of_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_eq_of_iff

#check @TopComb.EulerClassGroup.of_surjective
/--
info: 'TopComb.EulerClassGroup.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_surjective

#check @TopComb.EulerClassGroup.eulerValue
/--
info: 'TopComb.EulerClassGroup.eulerValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerValue

#check @TopComb.EulerClassGroup.eulerValue_of
/--
info: 'TopComb.EulerClassGroup.eulerValue_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerValue_of

#check @TopComb.EulerClassGroup.ext
/--
info: 'TopComb.EulerClassGroup.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.ext

#check @TopComb.EulerClassGroup.sum_congr
/--
info: 'TopComb.EulerClassGroup.sum_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.sum_congr

#check @TopComb.EulerClassGroup.fixedOrbitEulerChar_neg
/--
info: 'TopComb.EulerClassGroup.fixedOrbitEulerChar_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedOrbitEulerChar_neg

#check @TopComb.EulerClassGroup.of_add_of
/--
info: 'TopComb.EulerClassGroup.of_add_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_add_of

#check @TopComb.EulerClassGroup.neg_of
/--
info: 'TopComb.EulerClassGroup.neg_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.neg_of

#check @TopComb.EulerClassGroup.eulerValue_zero
/--
info: 'TopComb.EulerClassGroup.eulerValue_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerValue_zero

#check @TopComb.EulerClassGroup.eulerValue_add
/--
info: 'TopComb.EulerClassGroup.eulerValue_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerValue_add

#check @TopComb.EulerClassGroup.eulerValue_neg
/--
info: 'TopComb.EulerClassGroup.eulerValue_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerValue_neg

#check @TopComb.EulerClassGroup.eulerHom
/--
info: 'TopComb.EulerClassGroup.eulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerHom

#check @TopComb.EulerClassGroup.eulerHom_of
/--
info: 'TopComb.EulerClassGroup.eulerHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerHom_of

#check @TopComb.EulerClassGroup.ext_eulerHom
/--
info: 'TopComb.EulerClassGroup.ext_eulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.ext_eulerHom

#check @TopComb.EulerClassGroup.orbitClass
/--
info: 'TopComb.EulerClassGroup.orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.orbitClass

#check @TopComb.EulerClassGroup.fixedOrbitEulerChar_orbit
/--
info: 'TopComb.EulerClassGroup.fixedOrbitEulerChar_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedOrbitEulerChar_orbit

#check @TopComb.EulerClassGroup.of_orbit
/--
info: 'TopComb.EulerClassGroup.of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_orbit

#check @TopComb.EulerClassGroup.eulerHom_orbitClass
/--
info: 'TopComb.EulerClassGroup.eulerHom_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerHom_orbitClass

#check @TopComb.EulerClassGroup.of_eq_finsum
/--
info: 'TopComb.EulerClassGroup.of_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_eq_finsum

#check @TopComb.EulerClassGroup.linearIndependent_orbitClass
/--
info: 'TopComb.EulerClassGroup.linearIndependent_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.linearIndependent_orbitClass

#check @TopComb.EulerClassGroup.span_orbitClass
/--
info: 'TopComb.EulerClassGroup.span_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.span_orbitClass

#check @TopComb.EulerClassGroup.basis
/--
info: 'TopComb.EulerClassGroup.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.basis

#check @TopComb.EulerClassGroup.basis_apply
/--
info: 'TopComb.EulerClassGroup.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.basis_apply

#check @TopComb.exists_chain_bound
/--
info: 'TopComb.exists_chain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chain_bound

#check @TopComb.isFiniteDimRealLieGroup_pi
/--
info: 'TopComb.isFiniteDimRealLieGroup_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_pi

#check @TopComb.exists_forall_fixedOrbitEulerChar_eq_zero
/--
info: 'TopComb.exists_forall_fixedOrbitEulerChar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_fixedOrbitEulerChar_eq_zero

#check @TopComb.exists_circle_hom_injective
/--
info: 'TopComb.exists_circle_hom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_hom_injective

#check @TopComb.eq_one_of_normalizerQuotient_smul_eq
/--
info: 'TopComb.eq_one_of_normalizerQuotient_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_normalizerQuotient_smul_eq

#check @TopComb.orbitRightAction
/--
info: 'TopComb.orbitRightAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRightAction

#check @TopComb.orbitPowerRightAction
/--
info: 'TopComb.orbitPowerRightAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPowerRightAction

#check @TopComb.isGENR_orbitPower
/--
info: 'TopComb.isGENR_orbitPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_orbitPower

#check @TopComb.CompactGENR.orbitPow
/--
info: 'TopComb.CompactGENR.orbitPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.orbitPow

#check @TopComb.exists_forall_fixedOrbitEulerChar_orbitPow_eq_zero
/--
info: 'TopComb.exists_forall_fixedOrbitEulerChar_orbitPow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_fixedOrbitEulerChar_orbitPow_eq_zero

#check @TopComb.EulerClassGroup.exists_forall_of_orbitPow_eq_zero
/--
info: 'TopComb.EulerClassGroup.exists_forall_of_orbitPow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.exists_forall_of_orbitPow_eq_zero

#check @TopComb.EulerClassGroup.ofComplex
/--
info: 'TopComb.EulerClassGroup.ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.ofComplex

#check @TopComb.EulerClassGroup.prodInvariant
/--
info: 'TopComb.EulerClassGroup.prodInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodInvariant

#check @TopComb.EulerClassGroup.point
/--
info: 'TopComb.EulerClassGroup.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.point

#check @TopComb.EulerClassGroup.of_point_prod
/--
info: 'TopComb.EulerClassGroup.of_point_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_point_prod

#check @TopComb.EulerClassGroup.of_prod_comm
/--
info: 'TopComb.EulerClassGroup.of_prod_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_prod_comm

#check @TopComb.EulerClassGroup.prodInvariant_point
/--
info: 'TopComb.EulerClassGroup.prodInvariant_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodInvariant_point

#check @TopComb.EulerClassGroup.prodHom
/--
info: 'TopComb.EulerClassGroup.prodHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodHom

#check @TopComb.EulerClassGroup.prodHom_of_plus
/--
info: 'TopComb.EulerClassGroup.prodHom_of_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodHom_of_plus

#check @TopComb.EulerClassGroup.prodHom_point_orbitClass
/--
info: 'TopComb.EulerClassGroup.prodHom_point_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodHom_point_orbitClass

#check @TopComb.EulerClassGroup.universalEquiv
/--
info: 'TopComb.EulerClassGroup.universalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.universalEquiv

#check @TopComb.EulerClassGroup.universalEquiv_orbitClass
/--
info: 'TopComb.EulerClassGroup.universalEquiv_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.universalEquiv_orbitClass

#check @TopComb.EulerClassGroup.prodHom_point
/--
info: 'TopComb.EulerClassGroup.prodHom_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.prodHom_point

#check @TopComb.EulerClassGroup.universalEquiv_ofComplex
/--
info: 'TopComb.EulerClassGroup.universalEquiv_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.universalEquiv_ofComplex

#check @TopComb.EulerClassGroup.of_prod_congr
/--
info: 'TopComb.EulerClassGroup.of_prod_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_prod_congr

#check @TopComb.EulerClassGroup.exists_finiteGComplex
/--
info: 'TopComb.EulerClassGroup.exists_finiteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.exists_finiteGComplex

#check @TopComb.EulerClassGroup.mulInvariant
/--
info: 'TopComb.EulerClassGroup.mulInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulInvariant

#check @TopComb.EulerClassGroup.mulHom
/--
info: 'TopComb.EulerClassGroup.mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulHom

#check @TopComb.EulerClassGroup.mulHom_ofComplex
/--
info: 'TopComb.EulerClassGroup.mulHom_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulHom_ofComplex

#check @TopComb.EulerClassGroup.eq_mulHom
/--
info: 'TopComb.EulerClassGroup.eq_mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eq_mulHom

#check @TopComb.EulerClassGroup.mulHom_comm
/--
info: 'TopComb.EulerClassGroup.mulHom_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mulHom_comm

#check @TopComb.EulerClassGroup.point_mulHom
/--
info: 'TopComb.EulerClassGroup.point_mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.point_mulHom

#check @TopComb.EulerClassGroup.orbitEulerHom_universalEquiv
/--
info: 'TopComb.EulerClassGroup.orbitEulerHom_universalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.orbitEulerHom_universalEquiv

#check @TopComb.FiniteGComplex.fixedOrbitEulerChar_eq_eulerChar
/--
info: 'TopComb.FiniteGComplex.fixedOrbitEulerChar_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.fixedOrbitEulerChar_eq_eulerChar

#check @TopComb.EulerClassGroup.universalEquiv_mulHom
/--
info: 'TopComb.EulerClassGroup.universalEquiv_mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.universalEquiv_mulHom

#check @TopComb.Cech.isIso_cechToSingular_of_retract
/--
info: 'TopComb.Cech.isIso_cechToSingular_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_retract

#check @TopComb.finsum_alternating_antidiagonal
/--
info: 'TopComb.finsum_alternating_antidiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_alternating_antidiagonal

#check @TopComb.singularCohomologyDualEquiv
/--
info: 'TopComb.singularCohomologyDualEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyDualEquiv

#check @TopComb.finrank_singularCohomologyOf_eq
/--
info: 'TopComb.finrank_singularCohomologyOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_singularCohomologyOf_eq

#check @TopComb.IsENR.isIso_cechToSingular
/--
info: 'TopComb.IsENR.isIso_cechToSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.isIso_cechToSingular

#check @TopComb.IsENR.eulerChar_eq_singular
/--
info: 'TopComb.IsENR.eulerChar_eq_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_eq_singular

#check @TopComb.IsENR.eulerChar_prod
/--
info: 'TopComb.IsENR.eulerChar_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.eulerChar_prod

#check @TopComb.fixedOrbitEulerChar_prod_trivial
/--
info: 'TopComb.fixedOrbitEulerChar_prod_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_prod_trivial

#check @TopComb.EulerClassGroup.of_prod_trivial
/--
info: 'TopComb.EulerClassGroup.of_prod_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_prod_trivial

#check @TopComb.eulerChar_fixedSubMulAction_quotient_eq_zero
/--
info: 'TopComb.eulerChar_fixedSubMulAction_quotient_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedSubMulAction_quotient_eq_zero

#check @TopComb.fixedOrbitEulerChar_quotient_prod_self
/--
info: 'TopComb.fixedOrbitEulerChar_quotient_prod_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_quotient_prod_self

#check @TopComb.EulerClassGroup.le_of_orbitTypeEulerChar_prod_orbit_ne_zero
/--
info: 'TopComb.EulerClassGroup.le_of_orbitTypeEulerChar_prod_orbit_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.le_of_orbitTypeEulerChar_prod_orbit_ne_zero

#check @TopComb.EulerClassGroup.orbitTypeEulerChar_orbit_prod_self
/--
info: 'TopComb.EulerClassGroup.orbitTypeEulerChar_orbit_prod_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.orbitTypeEulerChar_orbit_prod_self

#check @TopComb.EulerClassGroup.exists_iterate_mulHom_orbit_eq_zero
/--
info: 'TopComb.EulerClassGroup.exists_iterate_mulHom_orbit_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.exists_iterate_mulHom_orbit_eq_zero
