module

import TopComb.Smith.ExercisesIIIPairComparison
import TopComb.Smith.ExercisesIIIPairForms
import TopComb.Smith.ExercisesIIIFiniteGeneration
import TopComb.Cech.ExercisesIIITopVanishing
import TopComb.Cech.ExercisesIIIFiniteGeneration
import TopComb.Cech.ExercisesIIIEulerChar
import TopComb.Cech.ExercisesIIIMinimalCovering

/-! # Axiom audit of the library: Chapter III exercises and pairs

Prints the library statements behind the exercises of Chapter III and the topological forms of
Theorems III.4.3 and III.5.2 for pairs in Bredon's *Introduction to Compact Transformation
Groups*, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/ExercisesChapterIII.lean`. -/

#check TopComb.Smith.rank_eq_of_range_eq_ker
/--
info: 'TopComb.Smith.rank_eq_of_range_eq_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_eq_of_range_eq_ker

#check TopComb.Smith.rank_eq_of_range_eq_ker_of_surjective
/--
info: 'TopComb.Smith.rank_eq_of_range_eq_ker_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_eq_of_range_eq_ker_of_surjective

#check TopComb.Smith.rank_quotient_range_congr
/--
info: 'TopComb.Smith.rank_quotient_range_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_quotient_range_congr

#check TopComb.Smith.rank_ker_congr
/--
info: 'TopComb.Smith.rank_ker_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_ker_congr

#check TopComb.Smith.orderedSimplicialHomologyIsoSingularHomology_naturality
/--
info: 'TopComb.Smith.orderedSimplicialHomologyIsoSingularHomology_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.orderedSimplicialHomologyIsoSingularHomology_naturality

#check TopComb.Smith.relChainComplexMap_comp_relChainComplexBotIso_hom
/--
info: 'TopComb.Smith.relChainComplexMap_comp_relChainComplexBotIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_comp_relChainComplexBotIso_hom

#check TopComb.Smith.restrictInclusion_realizationMap_val
/--
info: 'TopComb.Smith.restrictInclusion_realizationMap_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictInclusion_realizationMap_val

#check TopComb.Smith.restrictPolyhedron
/--
info: 'TopComb.Smith.restrictPolyhedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictPolyhedron

#check TopComb.Smith.singularPairHomology
/--
info: 'TopComb.Smith.singularPairHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singularPairHomology

#check TopComb.Smith.homologyMap_pairInclusion_comp
/--
info: 'TopComb.Smith.homologyMap_pairInclusion_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_pairInclusion_comp

#check TopComb.Smith.realizationMap_restrictIncl
/--
info: 'TopComb.Smith.realizationMap_restrictIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.realizationMap_restrictIncl

#check TopComb.Smith.rank_relHomology_restrictSubcomplex
/--
info: 'TopComb.Smith.rank_relHomology_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_relHomology_restrictSubcomplex

#check TopComb.Smith.rankENat_relHomology_restrictSubcomplex
/--
info: 'TopComb.Smith.rankENat_relHomology_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_relHomology_restrictSubcomplex

#check TopComb.Smith.singularPairHomologyEquivOfHomeomorph
/--
info: 'TopComb.Smith.singularPairHomologyEquivOfHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singularPairHomologyEquivOfHomeomorph

#check TopComb.Smith.polyhedron
/--
info: 'TopComb.Smith.polyhedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.polyhedron

#check TopComb.Smith.polyhedron_restrictSubcomplex
/--
info: 'TopComb.Smith.polyhedron_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.polyhedron_restrictSubcomplex

#check TopComb.Smith.smul_face_mem_iff
/--
info: 'TopComb.Smith.smul_face_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smul_face_mem_iff

#check TopComb.Smith.smul_face_subset_iff
/--
info: 'TopComb.Smith.smul_face_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smul_face_subset_iff

#check TopComb.Smith.exists_regularModel_pair
/--
info: 'TopComb.Smith.exists_regularModel_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_regularModel_pair

#check TopComb.Smith.preFixedComplex_restrictSubcomplex
/--
info: 'TopComb.Smith.preFixedComplex_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.preFixedComplex_restrictSubcomplex

#check TopComb.Smith.image_orbitQuotMk_subset_iff
/--
info: 'TopComb.Smith.image_orbitQuotMk_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_orbitQuotMk_subset_iff

#check TopComb.Smith.preQuotient_restrictSubcomplex
/--
info: 'TopComb.Smith.preQuotient_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.preQuotient_restrictSubcomplex

#check TopComb.Smith.isInvariant_restrictSubcomplex
/--
info: 'TopComb.Smith.isInvariant_restrictSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isInvariant_restrictSubcomplex

#check TopComb.Smith.mem_image_mk_iff_orbitRelQuotientHomeomorph
/--
info: 'TopComb.Smith.mem_image_mk_iff_orbitRelQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_image_mk_iff_orbitRelQuotientHomeomorph

#check TopComb.Smith.coe_support_realizationOrbitMap
/--
info: 'TopComb.Smith.coe_support_realizationOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.coe_support_realizationOrbitMap

#check TopComb.Smith.rankENat_relHomology_model
/--
info: 'TopComb.Smith.rankENat_relHomology_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_relHomology_model

#check TopComb.Smith.rankENat_fixedHomology_model
/--
info: 'TopComb.Smith.rankENat_fixedHomology_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_fixedHomology_model

#check TopComb.Smith.rankENat_quotientHomology_model
/--
info: 'TopComb.Smith.rankENat_quotientHomology_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_quotientHomology_model

#check TopComb.Smith.singularPairEulerChar
/--
info: 'TopComb.Smith.singularPairEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singularPairEulerChar

#check TopComb.Smith.IsSingularModHomologyDisk
/--
info: 'TopComb.Smith.IsSingularModHomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsSingularModHomologyDisk

#check TopComb.Smith.homologyEulerChar_eq_singularPairEulerChar
/--
info: 'TopComb.Smith.homologyEulerChar_eq_singularPairEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_eq_singularPairEulerChar

#check TopComb.Smith.singular_floyd_euler_pair
/--
info: 'TopComb.Smith.singular_floyd_euler_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_floyd_euler_pair

#check TopComb.Smith.singular_fixed_isModHomologyDisk_pair
/--
info: 'TopComb.Smith.singular_fixed_isModHomologyDisk_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_fixed_isModHomologyDisk_pair

#check TopComb.Smith.homologyMap_coefficientShortComplex_f
/--
info: 'TopComb.Smith.homologyMap_coefficientShortComplex_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_coefficientShortComplex_f

#check TopComb.Smith.rankENat_relHomology_lt_top_of_int
/--
info: 'TopComb.Smith.rankENat_relHomology_lt_top_of_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_relHomology_lt_top_of_int

#check TopComb.Smith.tsum_rankENat_relHomology_lt_top_of_int
/--
info: 'TopComb.Smith.tsum_rankENat_relHomology_lt_top_of_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rankENat_relHomology_lt_top_of_int

#check TopComb.Smith.fg_ker_lsmul_of_rankENat_lt_top
/--
info: 'TopComb.Smith.fg_ker_lsmul_of_rankENat_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fg_ker_lsmul_of_rankENat_lt_top

#check TopComb.Smith.tsum_rankENat_quotient_lt_top_of_card_eq_prime
/--
info: 'TopComb.Smith.tsum_rankENat_quotient_lt_top_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rankENat_quotient_lt_top_of_card_eq_prime

#check TopComb.Smith.rankENat_homology_order_switch
/--
info: 'TopComb.Smith.rankENat_homology_order_switch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_homology_order_switch

#check TopComb.Smith.rankENat_homology_of_iso
/--
info: 'TopComb.Smith.rankENat_homology_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_homology_of_iso

#check TopComb.Smith.tsum_rankENat_quotient_lt_top_of_isPGroup
/--
info: 'TopComb.Smith.tsum_rankENat_quotient_lt_top_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rankENat_quotient_lt_top_of_isPGroup

#check TopComb.Smith.tsum_rankENat_quotient_lt_top
/--
info: 'TopComb.Smith.tsum_rankENat_quotient_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rankENat_quotient_lt_top

#check TopComb.Smith.module_finite_quotient_homology_int
/--
info: 'TopComb.Smith.module_finite_quotient_homology_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.module_finite_quotient_homology_int

#check TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card_eq_prime
/--
info: 'TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card_eq_prime

#check TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card
/--
info: 'TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_ge_of_card

#check TopComb.Cech.subsingleton_quotient_cohomology_ge_of_isPGroup
/--
info: 'TopComb.Cech.subsingleton_quotient_cohomology_ge_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_ge_of_isPGroup

#check TopComb.Cech.subsingleton_quotient_cohomology_ge
/--
info: 'TopComb.Cech.subsingleton_quotient_cohomology_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_ge

#check TopComb.Cech.eq_zero_of_surjective_prime_smul
/--
info: 'TopComb.Cech.eq_zero_of_surjective_prime_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_surjective_prime_smul

#check TopComb.Cech.subsingleton_cohomology_mod_of_int
/--
info: 'TopComb.Cech.subsingleton_cohomology_mod_of_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_mod_of_int

#check TopComb.Cech.exists_prime_smul_eq_of_subsingleton
/--
info: 'TopComb.Cech.exists_prime_smul_eq_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_prime_smul_eq_of_subsingleton

#check TopComb.Cech.subsingleton_quotient_cohomology_int_gt
/--
info: 'TopComb.Cech.subsingleton_quotient_cohomology_int_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_int_gt

#check TopComb.Cech.module_finite_of_fg_ker_smul
/--
info: 'TopComb.Cech.module_finite_of_fg_ker_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_of_fg_ker_smul

#check TopComb.Cech.fg_of_finite
/--
info: 'TopComb.Cech.fg_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_of_finite

#check TopComb.Cech.IsFGCohomology
/--
info: 'TopComb.Cech.IsFGCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFGCohomology

#check TopComb.Cech.ker_lsmul_eq_range_bockstein
/--
info: 'TopComb.Cech.ker_lsmul_eq_range_bockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ker_lsmul_eq_range_bockstein

#check TopComb.Cech.rankENat_cohomology_lt_top_of_finite
/--
info: 'TopComb.Cech.rankENat_cohomology_lt_top_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_lt_top_of_finite

#check TopComb.Cech.tsum_rankENat_lt_top_of_isFGCohomology
/--
info: 'TopComb.Cech.tsum_rankENat_lt_top_of_isFGCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_lt_top_of_isFGCohomology

#check TopComb.Cech.fg_ker_lsmul_of_rankENat_lt_top
/--
info: 'TopComb.Cech.fg_ker_lsmul_of_rankENat_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_ker_lsmul_of_rankENat_lt_top

#check TopComb.Cech.ker_lsmul_zero_eq_bot
/--
info: 'TopComb.Cech.ker_lsmul_zero_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ker_lsmul_zero_eq_bot

#check TopComb.Cech.rankENat_cohomology_of_homeomorph
/--
info: 'TopComb.Cech.rankENat_cohomology_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_of_homeomorph

#check TopComb.Cech.tsum_rankENat_quotient_lt_top_of_card
/--
info: 'TopComb.Cech.tsum_rankENat_quotient_lt_top_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_quotient_lt_top_of_card

#check TopComb.Cech.tsum_rankENat_quotient_lt_top
/--
info: 'TopComb.Cech.tsum_rankENat_quotient_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_quotient_lt_top

#check TopComb.Cech.isFGCohomology_quotient
/--
info: 'TopComb.Cech.isFGCohomology_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isFGCohomology_quotient

#check TopComb.Cech.index_range_nsmul_congr
/--
info: 'TopComb.Cech.index_range_nsmul_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.index_range_nsmul_congr

#check TopComb.Cech.card_ker_nsmul_congr
/--
info: 'TopComb.Cech.card_ker_nsmul_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_ker_nsmul_congr

#check TopComb.Cech.index_range_nsmul_of_finite
/--
info: 'TopComb.Cech.index_range_nsmul_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.index_range_nsmul_of_finite

#check TopComb.Cech.index_range_nsmul_eq
/--
info: 'TopComb.Cech.index_range_nsmul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.index_range_nsmul_eq

#check TopComb.Cech.exists_natCard_eq_pow
/--
info: 'TopComb.Cech.exists_natCard_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_natCard_eq_pow

#check TopComb.Cech.exists_card_ker_nsmul_eq_pow
/--
info: 'TopComb.Cech.exists_card_ker_nsmul_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_card_ker_nsmul_eq_pow

#check TopComb.Cech.finite_ker_nsmul
/--
info: 'TopComb.Cech.finite_ker_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_ker_nsmul

#check TopComb.Cech.finrank_le_of_comp_eq_nsmul
/--
info: 'TopComb.Cech.finrank_le_of_comp_eq_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_le_of_comp_eq_nsmul

#check TopComb.Cech.sum_range_neg_one_pow_mul_add
/--
info: 'TopComb.Cech.sum_range_neg_one_pow_mul_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_range_neg_one_pow_mul_add

#check TopComb.Cech.natCard_cohomology_mod
/--
info: 'TopComb.Cech.natCard_cohomology_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.natCard_cohomology_mod

#check TopComb.Cech.intEulerChar
/--
info: 'TopComb.Cech.intEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intEulerChar

#check TopComb.Cech.gradedEulerChar_eq_intEulerChar
/--
info: 'TopComb.Cech.gradedEulerChar_eq_intEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_intEulerChar

#check TopComb.Cech.finrank_quotient_cohomology_eq
/--
info: 'TopComb.Cech.finrank_quotient_cohomology_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_quotient_cohomology_eq

#check TopComb.Cech.gradedEulerChar_fixedPoints_eq
/--
info: 'TopComb.Cech.gradedEulerChar_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_fixedPoints_eq

#check TopComb.Cech.GCovering.subcover
/--
info: 'TopComb.Cech.GCovering.subcover' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subcover

#check TopComb.Cech.GCovering.IsMinimal
/--
info: 'TopComb.Cech.GCovering.IsMinimal' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsMinimal

#check TopComb.Cech.GCovering.exists_isMinimal
/--
info: 'TopComb.Cech.GCovering.exists_isMinimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_isMinimal

#check TopComb.Cech.GCovering.injective_orbitSet
/--
info: 'TopComb.Cech.GCovering.injective_orbitSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.injective_orbitSet

#check TopComb.Cech.GCovering.surjective_orbitVertex
/--
info: 'TopComb.Cech.GCovering.surjective_orbitVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.surjective_orbitVertex

#check TopComb.Cech.GCovering.orbitCoveringVertexEquiv
/--
info: 'TopComb.Cech.GCovering.orbitCoveringVertexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitCoveringVertexEquiv

#check TopComb.Cech.GCovering.orbitCoveringVertexEquiv_val
/--
info: 'TopComb.Cech.GCovering.orbitCoveringVertexEquiv_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitCoveringVertexEquiv_val

#check TopComb.Cech.GCovering.nerve_quotient_iso_orbitCovering
/--
info: 'TopComb.Cech.GCovering.nerve_quotient_iso_orbitCovering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerve_quotient_iso_orbitCovering
