module

import TopComb.Cech.FiniteDisjointUnion
import TopComb.Cech.CircleSphereOrbit
import TopComb.Cech.TorusCharacters
import TopComb.Cech.TorusCircleQuotient
import TopComb.Cech.BorelFormula

/-! # Axiom audit of the library: Borel's formula

Prints the statements used for Theorem III.10.12 (Borel's formula) of Bredon, *Introduction to
Compact Transformation Groups* (p. 164): ranks of Čech cohomology of finite disjoint unions of
closed sets, the orbit space of a fixed point free circle action on a rational cohomology sphere,
characters and circle subgroups of tori, a circle subgroup without fixed points, the fixed set
of the torus on the orbit space of a circle subgroup, and Borel's formula; and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechBorel.lean`. -/

#check @TopComb.Cech.preimageValHomeomorphOfSubset

/--
info: 'TopComb.Cech.preimageValHomeomorphOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimageValHomeomorphOfSubset

#check @TopComb.Cech.rankENat_cohomology_eq_sum

/--
info: 'TopComb.Cech.rankENat_cohomology_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_eq_sum

#check @TopComb.Cech.bijective_of_exact_of_subsingleton

/--
info: 'TopComb.Cech.bijective_of_exact_of_subsingleton' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_of_exact_of_subsingleton

#check @TopComb.Cech.odd_and_eq_of_gysin_ranks

/--
info: 'TopComb.Cech.odd_and_eq_of_gysin_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_and_eq_of_gysin_ranks

#check @TopComb.Cech.odd_and_rankENat_orbit_of_sphere

/--
info: 'TopComb.Cech.odd_and_rankENat_orbit_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_and_rankENat_orbit_of_sphere

#check @TopComb.Cech.subsingleton_cohomology_orbit_of_isEmpty

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbit_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbit_of_isEmpty

#check @TopComb.Cech.odd_and_rankENat_orbit_of_sphere_range

/--
info: 'TopComb.Cech.odd_and_rankENat_orbit_of_sphere_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_and_rankENat_orbit_of_sphere_range

#check @TopComb.Cech.torusCircle

/--
info: 'TopComb.Cech.torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusCircle

#check @TopComb.Cech.torusCircle_apply

/--
info: 'TopComb.Cech.torusCircle_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusCircle_apply

#check @TopComb.Cech.continuous_torusCircle

/--
info: 'TopComb.Cech.continuous_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_torusCircle

#check @TopComb.Cech.torusChar

/--
info: 'TopComb.Cech.torusChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar

#check @TopComb.Cech.torusChar_apply

/--
info: 'TopComb.Cech.torusChar_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_apply

#check @TopComb.Cech.continuous_torusChar

/--
info: 'TopComb.Cech.continuous_torusChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_torusChar

#check @TopComb.Cech.torusChar_mulSingle

/--
info: 'TopComb.Cech.torusChar_mulSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_mulSingle

#check @TopComb.Cech.torusChar_torusCircle

/--
info: 'TopComb.Cech.torusChar_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_torusCircle

#check @TopComb.Cech.torusChar_smul

/--
info: 'TopComb.Cech.torusChar_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_smul

#check @TopComb.Cech.torusChar_neg

/--
info: 'TopComb.Cech.torusChar_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_neg

#check @TopComb.Cech.eq_of_forall_zpow_eq_circle

/--
info: 'TopComb.Cech.eq_of_forall_zpow_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_forall_zpow_eq_circle

#check @TopComb.Cech.torusChar_injective

/--
info: 'TopComb.Cech.torusChar_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_injective

#check @TopComb.Cech.exists_eq_torusChar

/--
info: 'TopComb.Cech.exists_eq_torusChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_torusChar

#check @TopComb.Cech.zpow_surjective_circle

/--
info: 'TopComb.Cech.zpow_surjective_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.zpow_surjective_circle

#check @TopComb.Cech.torusChar_surjective

/--
info: 'TopComb.Cech.torusChar_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusChar_surjective

#check @TopComb.Cech.codimOneSubtori

/--
info: 'TopComb.Cech.codimOneSubtori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.codimOneSubtori

#check @TopComb.Cech.exists_primitive_smul

/--
info: 'TopComb.Cech.exists_primitive_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_primitive_smul

#check @TopComb.Cech.ne_zero_of_gcd_eq_one

/--
info: 'TopComb.Cech.ne_zero_of_gcd_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ne_zero_of_gcd_eq_one

#check @TopComb.Cech.eq_or_eq_neg_of_smul_eq

/--
info: 'TopComb.Cech.eq_or_eq_neg_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_or_eq_neg_of_smul_eq

#check @TopComb.Cech.ker_torusChar_neg

/--
info: 'TopComb.Cech.ker_torusChar_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ker_torusChar_neg

#check @TopComb.Cech.exists_eq_torusCircle_of_pow_eq_one

/--
info: 'TopComb.Cech.exists_eq_torusCircle_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_torusCircle_of_pow_eq_one

#check @TopComb.Cech.exists_torusCircle_fixedPoints_eq_empty

/--
info: 'TopComb.Cech.exists_torusCircle_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_torusCircle_fixedPoints_eq_empty

#check @TopComb.Cech.quotientGroupMulAction

/--
info: 'TopComb.Cech.quotientGroupMulAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientGroupMulAction

#check @TopComb.Cech.fixedPointsMulAction

/--
info: 'TopComb.Cech.fixedPointsMulAction' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsMulAction

#check @TopComb.Cech.coe_smul_fixedPoints

/--
info: 'TopComb.Cech.coe_smul_fixedPoints' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_smul_fixedPoints

#check @TopComb.Cech.fixedPoints_quotientGroup_eq

/--
info: 'TopComb.Cech.fixedPoints_quotientGroup_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_quotientGroup_eq

#check @TopComb.Cech.smul_orbitMk_eq

/--
info: 'TopComb.Cech.smul_orbitMk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_orbitMk_eq

#check @TopComb.Cech.orbitMk_eq_orbitMk_iff

/--
info: 'TopComb.Cech.orbitMk_eq_orbitMk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_eq_orbitMk_iff

#check @TopComb.Cech.orbitMk_mem_fixedPoints_iff_forall

/--
info: 'TopComb.Cech.orbitMk_mem_fixedPoints_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_mem_fixedPoints_iff_forall

#check @TopComb.Cech.continuousSMul_quotientGroup

/--
info: 'TopComb.Cech.continuousSMul_quotientGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousSMul_quotientGroup

#check @TopComb.Cech.continuousSMul_fixedPoints

/--
info: 'TopComb.Cech.continuousSMul_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousSMul_fixedPoints

#check @TopComb.Cech.exists_smul_eq_of_ker_le

/--
info: 'TopComb.Cech.exists_smul_eq_of_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_smul_eq_of_ker_le

#check @TopComb.Cech.orbitMk_mem_fixedPoints_of_ker_le

/--
info: 'TopComb.Cech.orbitMk_mem_fixedPoints_of_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_mem_fixedPoints_of_ker_le

#check @TopComb.Cech.ncard_setOf_pow_eq_one_circle_le

/--
info: 'TopComb.Cech.ncard_setOf_pow_eq_one_circle_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ncard_setOf_pow_eq_one_circle_le

#check @TopComb.Cech.exists_eq_setOf_pow_eq_one_of_isClosed_circle

/--
info: 'TopComb.Cech.exists_eq_setOf_pow_eq_one_of_isClosed_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_setOf_pow_eq_one_of_isClosed_circle

#check @TopComb.Cech.exists_stabilizer_eq_ker_torusChar

/--
info: 'TopComb.Cech.exists_stabilizer_eq_ker_torusChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_stabilizer_eq_ker_torusChar

#check @TopComb.Cech.orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori

/--
info: 'TopComb.Cech.orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori

#check @TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori

/--
info: 'TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori

#check @TopComb.Cech.finite_codimOneSubtori_nonempty

/--
info: 'TopComb.Cech.finite_codimOneSubtori_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_codimOneSubtori_nonempty

#check @TopComb.Cech.fixedPoints_torus_quotient_eq_iUnion

/--
info: 'TopComb.Cech.fixedPoints_torus_quotient_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_torus_quotient_eq_iUnion

#check @TopComb.Cech.pairwiseDisjoint_image_fixedPoints

/--
info: 'TopComb.Cech.pairwiseDisjoint_image_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairwiseDisjoint_image_fixedPoints

#check @TopComb.Cech.isCompact_range_torusCircle

/--
info: 'TopComb.Cech.isCompact_range_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCompact_range_torusCircle

#check @TopComb.Cech.compactSpace_range_torusCircle

/--
info: 'TopComb.Cech.compactSpace_range_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compactSpace_range_torusCircle

#check @TopComb.Cech.isClosed_image_fixedPoints

/--
info: 'TopComb.Cech.isClosed_image_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_image_fixedPoints

#check @TopComb.Cech.fixedPointsOrbitMap

/--
info: 'TopComb.Cech.fixedPointsOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsOrbitMap

#check @TopComb.Cech.fixedPointsOrbitMap_orbitMk

/--
info: 'TopComb.Cech.fixedPointsOrbitMap_orbitMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsOrbitMap_orbitMk

#check @TopComb.Cech.isClosedEmbedding_fixedPointsOrbitMap

/--
info: 'TopComb.Cech.isClosedEmbedding_fixedPointsOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_fixedPointsOrbitMap

#check @TopComb.Cech.range_fixedPointsOrbitMap

/--
info: 'TopComb.Cech.range_fixedPointsOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_fixedPointsOrbitMap

#check @TopComb.Cech.fixedPointsOrbitHomeomorph

/--
info: 'TopComb.Cech.fixedPointsOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsOrbitHomeomorph

#check @TopComb.Cech.coe_fixedPointsOrbitHomeomorph

/--
info: 'TopComb.Cech.coe_fixedPointsOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_fixedPointsOrbitHomeomorph

#check @TopComb.Cech.exists_sum_mul_eq_gcd

/--
info: 'TopComb.Cech.exists_sum_mul_eq_gcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_sum_mul_eq_gcd

#check @TopComb.Cech.torusRetraction

/--
info: 'TopComb.Cech.torusRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusRetraction

#check @TopComb.Cech.torusRetraction_apply

/--
info: 'TopComb.Cech.torusRetraction_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusRetraction_apply

#check @TopComb.Cech.continuous_torusRetraction

/--
info: 'TopComb.Cech.continuous_torusRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_torusRetraction

#check @TopComb.Cech.range_torusRetraction

/--
info: 'TopComb.Cech.range_torusRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_torusRetraction

#check @TopComb.Cech.orbitRel_map_iff

/--
info: 'TopComb.Cech.orbitRel_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitRel_map_iff

#check @TopComb.Cech.orbitRelQuotientHomeomorphMap

/--
info: 'TopComb.Cech.orbitRelQuotientHomeomorphMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitRelQuotientHomeomorphMap

#check @TopComb.Cech.fixed_range_isRatCohomologySphere

/--
info: 'TopComb.Cech.fixed_range_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_range_isRatCohomologySphere

#check @TopComb.Cech.fixedPoints_codimOneSubtori_isRatCohomologySphere

/--
info: 'TopComb.Cech.fixedPoints_codimOneSubtori_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_codimOneSubtori_isRatCohomologySphere

#check @TopComb.Cech.stabilizer_orbitMk

/--
info: 'TopComb.Cech.stabilizer_orbitMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stabilizer_orbitMk

#check @TopComb.Cech.finite_range_stabilizer_quotient

/--
info: 'TopComb.Cech.finite_range_stabilizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_range_stabilizer_quotient

#check @TopComb.Cech.orbitSupMap

/--
info: 'TopComb.Cech.orbitSupMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitSupMap

#check @TopComb.Cech.orbitSupMap_smul

/--
info: 'TopComb.Cech.orbitSupMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitSupMap_smul

#check @TopComb.Cech.quotientSupHomeomorph

/--
info: 'TopComb.Cech.quotientSupHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientSupHomeomorph

#check @TopComb.Cech.sum_range_ite_even_lt

/--
info: 'TopComb.Cech.sum_range_ite_even_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_range_ite_even_lt

#check @TopComb.Cech.tsum_natCast_eq_sum_range

/--
info: 'TopComb.Cech.tsum_natCast_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_natCast_eq_sum_range

#check @TopComb.Cech.isConnected_range_torusCircle

/--
info: 'TopComb.Cech.isConnected_range_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isConnected_range_torusCircle

#check @TopComb.Cech.isClosed_isConnected_sup_torusCircle

/--
info: 'TopComb.Cech.isClosed_isConnected_sup_torusCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_isConnected_sup_torusCircle

#check @TopComb.Cech.torusFinitistic_quotient

/--
info: 'TopComb.Cech.torusFinitistic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusFinitistic_quotient

#check @TopComb.Cech.odd_and_rankENat_orbit_fixedPoints

/--
info: 'TopComb.Cech.odd_and_rankENat_orbit_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_and_rankENat_orbit_fixedPoints

#check @TopComb.Cech.rankENat_fixedPoints_torus_quotient

/--
info: 'TopComb.Cech.rankENat_fixedPoints_torus_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_fixedPoints_torus_quotient

#check @TopComb.Cech.borel_formula

/--
info: 'TopComb.Cech.borel_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.borel_formula
