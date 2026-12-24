module

import TopComb.BorelCech.CircleOddSpheresIntegral
import TopComb.BorelCech.CircleOddSpheresRational
import TopComb.Cech.OddSphereProductsSpheres

/-! # Axiom audit of the library: circle actions on products of odd-dimensional spheres

Prints the results on exterior algebras, on spaces with the cohomology ring of a product of
odd-dimensional spheres, on the rational cohomology of compact spaces, and on circle actions on such
spaces, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircleOddSpheres.lean`.

The results are used for Theorems VII.10.1 and VII.10.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972). -/

#check TopComb.IsAnticommuting.linearCombination_mul_self
/-- info: 'TopComb.IsAnticommuting.linearCombination_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAnticommuting.linearCombination_mul_self

#check TopComb.exteriorMap
/-- info: 'TopComb.exteriorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap

#check TopComb.exteriorMap_ι
/-- info: 'TopComb.exteriorMap_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap_ι

#check TopComb.exteriorMap_single
/-- info: 'TopComb.exteriorMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap_single

#check TopComb.isAnticommuting_of_algHom
/-- info: 'TopComb.isAnticommuting_of_algHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAnticommuting_of_algHom

#check TopComb.eq_exteriorMap
/-- info: 'TopComb.eq_exteriorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_exteriorMap

#check TopComb.extBasis
/-- info: 'TopComb.extBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extBasis

#check TopComb.exteriorMap_extBasis
/-- info: 'TopComb.exteriorMap_extBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap_extBasis

#check TopComb.exteriorMap_extBasis_univ
/-- info: 'TopComb.exteriorMap_extBasis_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap_extBasis_univ

#check TopComb.exists_mul_eq_smul_top
/-- info: 'TopComb.exists_mul_eq_smul_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mul_eq_smul_top

#check TopComb.injective_exteriorMap
/-- info: 'TopComb.injective_exteriorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_exteriorMap

#check TopComb.finrank_exteriorAlgebra
/-- info: 'TopComb.finrank_exteriorAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_exteriorAlgebra

#check TopComb.bijective_exteriorMap
/-- info: 'TopComb.bijective_exteriorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap

#check TopComb.bijective_exteriorMap_of_surjective
/-- info: 'TopComb.bijective_exteriorMap_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_of_surjective

#check TopComb.exists_mul_prod_ne_zero
/-- info: 'TopComb.exists_mul_prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mul_prod_ne_zero

#check TopComb.exists_prod_ne_zero
/-- info: 'TopComb.exists_prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prod_ne_zero

#check TopComb.decomposables
/-- info: 'TopComb.decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decomposables

#check TopComb.mul_mem_decomposables
/-- info: 'TopComb.mul_mem_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mem_decomposables

#check TopComb.degreePart_mem_span
/-- info: 'TopComb.degreePart_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mem_span

#check TopComb.degreePart_mem_decomposables
/-- info: 'TopComb.degreePart_mem_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mem_decomposables

#check TopComb.degreePart_zero_of_mem_decomposables
/-- info: 'TopComb.degreePart_zero_of_mem_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_zero_of_mem_decomposables

#check TopComb.of_mul_mem_decomposables
/-- info: 'TopComb.of_mul_mem_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_mul_mem_decomposables

#check TopComb.exists_exteriorMap_sub_mem
/-- info: 'TopComb.exists_exteriorMap_sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exteriorMap_sub_mem

#check TopComb.degreePart_sum_smul_of
/-- info: 'TopComb.degreePart_sum_smul_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_sum_smul_of

#check TopComb.exists_sub_mem_decomposables
/-- info: 'TopComb.exists_sub_mem_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sub_mem_decomposables

#check TopComb.exists_algebraMap_eq_of_surjective
/-- info: 'TopComb.exists_algebraMap_eq_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_algebraMap_eq_of_surjective

#check TopComb.surjective_exteriorMap_of_decomposables
/-- info: 'TopComb.surjective_exteriorMap_of_decomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_exteriorMap_of_decomposables

#check TopComb.exists_linearMap_of_bijective
/-- info: 'TopComb.exists_linearMap_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearMap_of_bijective

#check TopComb.exists_indecomposable_coordinates
/-- info: 'TopComb.exists_indecomposable_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_indecomposable_coordinates

#check TopComb.IsGradedReduction
/-- info: 'TopComb.IsGradedReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction

#check TopComb.IsGradedReduction.apply
/-- info: 'TopComb.IsGradedReduction.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.apply

#check TopComb.IsGradedReduction.surjective_ringHom
/-- info: 'TopComb.IsGradedReduction.surjective_ringHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.surjective_ringHom

#check TopComb.IsGradedReduction.exists_nsmul_eq
/-- info: 'TopComb.IsGradedReduction.exists_nsmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.exists_nsmul_eq

#check TopComb.map_smul_int_of_ringHom
/-- info: 'TopComb.map_smul_int_of_ringHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_smul_int_of_ringHom

#check TopComb.decomposablesIn
/-- info: 'TopComb.decomposablesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decomposablesIn

#check TopComb.Indecomposables
/-- info: 'TopComb.Indecomposables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Indecomposables

#check TopComb.mem_decomposablesIn
/-- info: 'TopComb.mem_decomposablesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_decomposablesIn

#check TopComb.IsGradedReduction.map_mem
/-- info: 'TopComb.IsGradedReduction.map_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.map_mem

#check TopComb.IsGradedReduction.exists_lift
/-- info: 'TopComb.IsGradedReduction.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.exists_lift

#check TopComb.IsGradedReduction.mem_iff
/-- info: 'TopComb.IsGradedReduction.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.mem_iff

#check TopComb.exists_finrank_indecomposable_add
/-- info: 'TopComb.exists_finrank_indecomposable_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finrank_indecomposable_add

#check TopComb.eq_finrank_of_forall_prime
/-- info: 'TopComb.eq_finrank_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_finrank_of_forall_prime

#check TopComb.free_of_forall_prime
/-- info: 'TopComb.free_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_of_forall_prime

#check TopComb.exists_generators_of_free
/-- info: 'TopComb.exists_generators_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_generators_of_free

#check TopComb.IsGradedReduction.isAnticommuting
/-- info: 'TopComb.IsGradedReduction.isAnticommuting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedReduction.isAnticommuting

#check TopComb.bijective_exteriorMap_reduction
/-- info: 'TopComb.bijective_exteriorMap_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_reduction

#check TopComb.reduction_exteriorMap_extBasis
/-- info: 'TopComb.reduction_exteriorMap_extBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reduction_exteriorMap_extBasis

#check TopComb.reduction_sum_exteriorMap
/-- info: 'TopComb.reduction_sum_exteriorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reduction_sum_exteriorMap

#check TopComb.bijective_exteriorMap_iff
/-- info: 'TopComb.bijective_exteriorMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_iff

#check TopComb.bijective_exteriorMap_reduce
/-- info: 'TopComb.bijective_exteriorMap_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_reduce

#check TopComb.exterior_reduction_conditions
/-- info: 'TopComb.exterior_reduction_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exterior_reduction_conditions

#check TopComb.bijective_exteriorMap_int
/-- info: 'TopComb.bijective_exteriorMap_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_int

#check TopComb.degree_lt_of_injective
/-- info: 'TopComb.degree_lt_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_lt_of_injective

#check TopComb.indecomposable_free_of_forall_prime
/-- info: 'TopComb.indecomposable_free_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indecomposable_free_of_forall_prime

#check TopComb.exists_bijective_exteriorMap_int
/-- info: 'TopComb.exists_bijective_exteriorMap_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bijective_exteriorMap_int

#check TopComb.Cech.IsOddSphereProduct
/-- info: 'TopComb.Cech.IsOddSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct

#check TopComb.Cech.ringCup_comm
/-- info: 'TopComb.Cech.ringCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_comm

#check TopComb.Cech.of_mul_comm
/-- info: 'TopComb.Cech.of_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_mul_comm

#check TopComb.Cech.of_mul_anticomm
/-- info: 'TopComb.Cech.of_mul_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_mul_anticomm

#check TopComb.Cech.two_nsmul_of_mul_self
/-- info: 'TopComb.Cech.two_nsmul_of_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.two_nsmul_of_mul_self

#check TopComb.Cech.isOddSphereProduct_iff
/-- info: 'TopComb.Cech.isOddSphereProduct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_iff

#check TopComb.Cech.IsOddSphereProduct.of_homeomorph
/-- info: 'TopComb.Cech.IsOddSphereProduct.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.of_homeomorph

#check TopComb.Cech.IsOddSphereProduct.finrank
/-- info: 'TopComb.Cech.IsOddSphereProduct.finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.finrank

#check TopComb.Cech.tsum_rankENat_eq_finrank
/-- info: 'TopComb.Cech.tsum_rankENat_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_eq_finrank

#check TopComb.Cech.IsOddSphereProduct.tsum_rank
/-- info: 'TopComb.Cech.IsOddSphereProduct.tsum_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.tsum_rank

#check TopComb.Cech.finiteDimensional_cohomologyRing
/-- info: 'TopComb.Cech.finiteDimensional_cohomologyRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finiteDimensional_cohomologyRing

#check TopComb.Cech.isOddSphereProduct_of_prod_ne_zero
/-- info: 'TopComb.Cech.isOddSphereProduct_of_prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_of_prod_ne_zero

#check TopComb.Cech.isGradedReduction_reduceRingHom
/-- info: 'TopComb.Cech.isGradedReduction_reduceRingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isGradedReduction_reduceRingHom

#check TopComb.Cech.isOddSphereProduct_int
/-- info: 'TopComb.Cech.isOddSphereProduct_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_int

#check TopComb.Cech.mul_self_eq_zero_int
/-- info: 'TopComb.Cech.mul_self_eq_zero_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mul_self_eq_zero_int

#check TopComb.Cech.mul_self_eq_zero_mod
/-- info: 'TopComb.Cech.mul_self_eq_zero_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mul_self_eq_zero_mod

#check TopComb.Cech.IsOddSphereProduct.cohomologyFG
/-- info: 'TopComb.Cech.IsOddSphereProduct.cohomologyFG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.cohomologyFG

#check TopComb.Cech.IsOddSphereProduct.torsion_free
/-- info: 'TopComb.Cech.IsOddSphereProduct.torsion_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.torsion_free

#check TopComb.Cech.IsOddSphereProduct.reduce
/-- info: 'TopComb.Cech.IsOddSphereProduct.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.reduce

#check TopComb.Cech.IsOddSphereProduct.tsum_finrank_int
/-- info: 'TopComb.Cech.IsOddSphereProduct.tsum_finrank_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.tsum_finrank_int

#check TopComb.Cech.exists_finite_rep_toCohomology
/-- info: 'TopComb.Cech.exists_finite_rep_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_rep_toCohomology

#check TopComb.Cech.exists_nsmul_eq_zero_of_torsion_coeff
/-- info: 'TopComb.Cech.exists_nsmul_eq_zero_of_torsion_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_nsmul_eq_zero_of_torsion_coeff

#check TopComb.Cech.rank_rat_eq_rank_int_of_hom
/-- info: 'TopComb.Cech.rank_rat_eq_rank_int_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_rat_eq_rank_int_of_hom

#check TopComb.Cech.ratIntCoeff
/-- info: 'TopComb.Cech.ratIntCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratIntCoeff

#check TopComb.Cech.intToRat
/-- info: 'TopComb.Cech.intToRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intToRat

#check TopComb.Cech.ratShortComplex
/-- info: 'TopComb.Cech.ratShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratShortComplex

#check TopComb.Cech.ratShortComplex_shortExact
/-- info: 'TopComb.Cech.ratShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratShortComplex_shortExact

#check TopComb.Cech.exists_nsmul_eq_zero_ratShortComplex
/-- info: 'TopComb.Cech.exists_nsmul_eq_zero_ratShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_nsmul_eq_zero_ratShortComplex

#check TopComb.Cech.rank_rat_eq_rank_int
/-- info: 'TopComb.Cech.rank_rat_eq_rank_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_rat_eq_rank_int

#check TopComb.BorelCech.ringClass
/-- info: 'TopComb.BorelCech.ringClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass

#check TopComb.BorelCech.ringClass_cup
/-- info: 'TopComb.BorelCech.ringClass_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass_cup

#check TopComb.BorelCech.ringClass_act
/-- info: 'TopComb.BorelCech.ringClass_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass_act

#check TopComb.BorelCech.cohomologyRingMap_ringClass
/-- info: 'TopComb.BorelCech.cohomologyRingMap_ringClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyRingMap_ringClass

#check TopComb.BorelCech.cohomologyRingMap_fibreIncl
/-- info: 'TopComb.BorelCech.cohomologyRingMap_fibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyRingMap_fibreIncl

#check TopComb.BorelCech.ringClass_fromFibre
/-- info: 'TopComb.BorelCech.ringClass_fromFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass_fromFibre

#check TopComb.BorelCech.injective_ringClass
/-- info: 'TopComb.BorelCech.injective_ringClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_ringClass

#check TopComb.BorelCech.injective_cohomologyRingMap
/-- info: 'TopComb.BorelCech.injective_cohomologyRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_cohomologyRingMap

#check TopComb.BorelCech.injective_cohomologyRingMap_assocMap
/-- info: 'TopComb.BorelCech.injective_cohomologyRingMap_assocMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_cohomologyRingMap_assocMap

#check TopComb.BorelCech.prod_ringClass_ne_zero
/-- info: 'TopComb.BorelCech.prod_ringClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prod_ringClass_ne_zero

#check TopComb.BorelCech.exists_lifts_prod_ne_zero
/-- info: 'TopComb.BorelCech.exists_lifts_prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_lifts_prod_ne_zero

#check TopComb.BorelCech.classSpan
/-- info: 'TopComb.BorelCech.classSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.classSpan

#check TopComb.BorelCech.mem_classSpan
/-- info: 'TopComb.BorelCech.mem_classSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_classSpan

#check TopComb.BorelCech.mul_mem_classSpan
/-- info: 'TopComb.BorelCech.mul_mem_classSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mul_mem_classSpan

#check TopComb.BorelCech.exists_isOddSphereProduct
/-- info: 'TopComb.BorelCech.exists_isOddSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOddSphereProduct

#check TopComb.BorelCech.circle_induction
/-- info: 'TopComb.BorelCech.circle_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circle_induction

#check TopComb.BorelCech.ringClass_mem_classSpan_of_trivial
/-- info: 'TopComb.BorelCech.ringClass_mem_classSpan_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass_mem_classSpan_of_trivial

#check TopComb.BorelCech.exists_isOddSphereProduct_fixed_rational
/-- info: 'TopComb.BorelCech.exists_isOddSphereProduct_fixed_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOddSphereProduct_fixed_rational

#check TopComb.BorelCech.pow_finrank_int_mul_card_le
/-- info: 'TopComb.BorelCech.pow_finrank_int_mul_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pow_finrank_int_mul_card_le

#check TopComb.BorelCech.finrank_int_le_mod
/-- info: 'TopComb.BorelCech.finrank_int_le_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.finrank_int_le_mod

#check TopComb.BorelCech.tsum_rank_fixed_circle_le
/-- info: 'TopComb.BorelCech.tsum_rank_fixed_circle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.tsum_rank_fixed_circle_le

#check TopComb.BorelCech.finite_cohomology_circle_int
/-- info: 'TopComb.BorelCech.finite_cohomology_circle_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.finite_cohomology_circle_int

#check TopComb.BorelCech.eq_of_tsum_le
/-- info: 'TopComb.BorelCech.eq_of_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_of_tsum_le

#check TopComb.BorelCech.rankENat_rat_le_mod
/-- info: 'TopComb.BorelCech.rankENat_rat_le_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rankENat_rat_le_mod

#check TopComb.BorelCech.circle_torsion_free_and_totallyNonhomologous
/-- info: 'TopComb.BorelCech.circle_torsion_free_and_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circle_torsion_free_and_totallyNonhomologous

#check TopComb.BorelCech.map_of_trivial
/-- info: 'TopComb.BorelCech.map_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_of_trivial

#check TopComb.BorelCech.injective_map_fixedSub
/-- info: 'TopComb.BorelCech.injective_map_fixedSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_map_fixedSub

#check TopComb.BorelCech.RootsFixed
/-- info: 'TopComb.BorelCech.RootsFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.RootsFixed

#check TopComb.BorelCech.toRootsFixed
/-- info: 'TopComb.BorelCech.toRootsFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toRootsFixed

#check TopComb.BorelCech.pow_smul_rootsFixed
/-- info: 'TopComb.BorelCech.pow_smul_rootsFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pow_smul_rootsFixed

#check TopComb.BorelCech.fixedRootsFixedHomeomorph
/-- info: 'TopComb.BorelCech.fixedRootsFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRootsFixedHomeomorph

#check TopComb.BorelCech.rootsFixedRootsFixedHomeomorph
/-- info: 'TopComb.BorelCech.rootsFixedRootsFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsFixedRootsFixedHomeomorph

#check TopComb.BorelCech.discreteTopology_circleRoots
/-- info: 'TopComb.BorelCech.discreteTopology_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.discreteTopology_circleRoots

#check TopComb.BorelCech.rootsInclusion
/-- info: 'TopComb.BorelCech.rootsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsInclusion

#check TopComb.BorelCech.roots_smul_fixedPoints
/-- info: 'TopComb.BorelCech.roots_smul_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.roots_smul_fixedPoints

#check TopComb.BorelCech.ringClass_mem_classSpan_roots
/-- info: 'TopComb.BorelCech.ringClass_mem_classSpan_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ringClass_mem_classSpan_roots

#check TopComb.BorelCech.exists_isOddSphereProduct_roots
/-- info: 'TopComb.BorelCech.exists_isOddSphereProduct_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOddSphereProduct_roots

#check TopComb.BorelCech.tsum_rank_congr_homeomorph
/-- info: 'TopComb.BorelCech.tsum_rank_congr_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.tsum_rank_congr_homeomorph

#check TopComb.BorelCech.fixedRootsPowZeroHomeomorph
/-- info: 'TopComb.BorelCech.fixedRootsPowZeroHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRootsPowZeroHomeomorph

#check TopComb.BorelCech.exists_isOddSphereProduct_roots_pow
/-- info: 'TopComb.BorelCech.exists_isOddSphereProduct_roots_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOddSphereProduct_roots_pow

#check TopComb.BorelCech.exists_isOddSphereProduct_fixed_int
/-- info: 'TopComb.BorelCech.exists_isOddSphereProduct_fixed_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOddSphereProduct_fixed_int

#check TopComb.Cech.cohomologyFG_of_finite_ring
/-- info: 'TopComb.Cech.cohomologyFG_of_finite_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_finite_ring

#check TopComb.Cech.torsion_free_of_free_ring
/-- info: 'TopComb.Cech.torsion_free_of_free_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torsion_free_of_free_ring

#check TopComb.Cech.IsOddSphereProduct.free_finite
/-- info: 'TopComb.Cech.IsOddSphereProduct.free_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.free_finite

#check TopComb.Cech.IsOddSphereProduct.prod_of_hasSphereBasis
/-- info: 'TopComb.Cech.IsOddSphereProduct.prod_of_hasSphereBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.prod_of_hasSphereBasis

#check TopComb.Cech.isOddSphereProduct_punit
/-- info: 'TopComb.Cech.isOddSphereProduct_punit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_punit

#check TopComb.Cech.isOddSphereProduct_int_of_free
/-- info: 'TopComb.Cech.isOddSphereProduct_int_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_int_of_free

#check TopComb.Cech.free_finite_directSum
/-- info: 'TopComb.Cech.free_finite_directSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.free_finite_directSum

#check TopComb.Cech.free_finite_sphere
/-- info: 'TopComb.Cech.free_finite_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.free_finite_sphere

#check TopComb.Cech.IsOddSphereProduct.sphere_prod
/-- info: 'TopComb.Cech.IsOddSphereProduct.sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.sphere_prod

#check TopComb.Cech.isOddSphereProduct_spheres
/-- info: 'TopComb.Cech.isOddSphereProduct_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_spheres
