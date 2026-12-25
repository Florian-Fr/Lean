module

import TopComb.ConfigurationProducts.PolynomialRing

/-! # Audit of the homology ring of the unordered configurations of little cubes

The statements and the axioms of the theorems on the ring structure in
`TopComb.ConfigurationProducts`.
-/

namespace TopComb.ConfigurationProducts

#check @cubeSet_injective
/--
info: 'TopComb.ConfigurationProducts.cubeSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeSet_injective

#check @pairUnion
/--
info: 'TopComb.ConfigurationProducts.pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion

#check @pairUnion_proj
/--
info: 'TopComb.ConfigurationProducts.pairUnion_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion_proj

#check @cubeSet_pairUnion
/--
info: 'TopComb.ConfigurationProducts.cubeSet_pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeSet_pairUnion

#check @pairUnion_eq_comp
/--
info: 'TopComb.ConfigurationProducts.pairUnion_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion_eq_comp

#check @joined_pair
/--
info: 'TopComb.ConfigurationProducts.joined_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joined_pair

#check @homotopic_pairUnion
/--
info: 'TopComb.ConfigurationProducts.homotopic_pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homotopic_pairUnion

#check @pairUnion_assoc
/--
info: 'TopComb.ConfigurationProducts.pairUnion_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion_assoc

#check @pairUnion_swap
/--
info: 'TopComb.ConfigurationProducts.pairUnion_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion_swap

#check @homotopic_insertCube
/--
info: 'TopComb.ConfigurationProducts.homotopic_insertCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homotopic_insertCube

#check @pairUnion_zero
/--
info: 'TopComb.ConfigurationProducts.pairUnion_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairUnion_zero

#check @finite_cohomology_cubes
/--
info: 'TopComb.ConfigurationProducts.finite_cohomology_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_cohomology_cubes

#check @cubesProduct
/--
info: 'TopComb.ConfigurationProducts.cubesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProduct

#check @cubesProduct_eq
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProduct_eq

#check @cubesProduct_one_left
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProduct_one_left

#check @cubesProduct_comm
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProduct_comm

#check @cubesProduct_assoc
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProduct_assoc

#check @cubesGCommRing
/--
info: 'TopComb.ConfigurationProducts.cubesGCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesGCommRing

#check @cubesGAlgebra
/--
info: 'TopComb.ConfigurationProducts.cubesGAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesGAlgebra

#check @ofCubes_mul_ofCubes
/--
info: 'TopComb.ConfigurationProducts.ofCubes_mul_ofCubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofCubes_mul_ofCubes

#check @bidegreePart_bidegreeClass
/--
info: 'TopComb.ConfigurationProducts.bidegreePart_bidegreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bidegreePart_bidegreeClass

#check @bidegreePart_bidegreeClass_of_ne
/--
info: 'TopComb.ConfigurationProducts.bidegreePart_bidegreeClass_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bidegreePart_bidegreeClass_of_ne

#check @ext_bidegreePart
/--
info: 'TopComb.ConfigurationProducts.ext_bidegreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ext_bidegreePart

#check @bidegreeClass_mul
/--
info: 'TopComb.ConfigurationProducts.bidegreeClass_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bidegreeClass_mul

#check @finrank_jointKernel_le
/--
info: 'TopComb.ConfigurationProducts.finrank_jointKernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_jointKernel_le

#check @homotopic_spherePairAt
/--
info: 'TopComb.ConfigurationProducts.homotopic_spherePairAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homotopic_spherePairAt

#check @evaluation_cubesProduct
/--
info: 'TopComb.ConfigurationProducts.evaluation_cubesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evaluation_cubesProduct

#check @pull_pairUnion_eq_zero
/--
info: 'TopComb.ConfigurationProducts.pull_pairUnion_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_pairUnion_eq_zero

#check @finrank_homology_cubes
/--
info: 'TopComb.ConfigurationProducts.finrank_homology_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_homology_cubes

#check @finrank_le_decomposables_add
/--
info: 'TopComb.ConfigurationProducts.finrank_le_decomposables_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_le_decomposables_add

#check @exists_indecomposables
/--
info: 'TopComb.ConfigurationProducts.exists_indecomposables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_indecomposables

#check @injective_aeval_of_surjective
/--
info: 'TopComb.ConfigurationProducts.injective_aeval_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injective_aeval_of_surjective

#check @finrank_eq_card_monomials
/--
info: 'TopComb.ConfigurationProducts.finrank_eq_card_monomials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_eq_card_monomials

#check @exists_polynomialMap_monomial
/--
info: 'TopComb.ConfigurationProducts.exists_polynomialMap_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_polynomialMap_monomial

#check @polynomialMap_surjective
/--
info: 'TopComb.ConfigurationProducts.polynomialMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polynomialMap_surjective

#check @polynomialMap_bijective
/--
info: 'TopComb.ConfigurationProducts.polynomialMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polynomialMap_bijective

#check @exists_generatesIndecomposables
/--
info: 'TopComb.ConfigurationProducts.exists_generatesIndecomposables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_generatesIndecomposables

#check @eq_pointClass
/--
info: 'TopComb.ConfigurationProducts.eq_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_pointClass

#check @exists_polynomialRing
/--
info: 'TopComb.ConfigurationProducts.exists_polynomialRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_polynomialRing

end TopComb.ConfigurationProducts

namespace TopComb.Height

#check @eq_of_crossRing
/--
info: 'TopComb.Height.eq_of_crossRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_crossRing

#check @eq_zero_of_crossSum
/--
info: 'TopComb.Height.eq_zero_of_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_crossSum

#check @pushSum_prodMap_crossSum
/--
info: 'TopComb.Height.pushSum_prodMap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushSum_prodMap_crossSum

#check @pushSum_prodSwap_crossSum
/--
info: 'TopComb.Height.pushSum_prodSwap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushSum_prodSwap_crossSum

#check @pushSum_prodAssocMap_crossSum
/--
info: 'TopComb.Height.pushSum_prodAssocMap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushSum_prodAssocMap_crossSum

#check @pushSum_snd_crossSum
/--
info: 'TopComb.Height.pushSum_snd_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushSum_snd_crossSum

#check @eq_smul_pointClass
/--
info: 'TopComb.Height.eq_smul_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_smul_pointClass

#check @pushSumEquiv
/--
info: 'TopComb.Height.pushSumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushSumEquiv

end TopComb.Height

namespace TopComb.ConfigurationProducts

/-! The bidegrees of the variables for the sequences `()`, `(1)`, `(1, 1)` and `(1, 2)`. -/

example : sequenceBidegree (emptySequence 2) = (1, 0) := rfl

example : sequenceBidegree (k := 2) ⟨[1], by simp⟩ = (2, 1) := rfl

example : sequenceBidegree (k := 2) ⟨[1, 1], by simp⟩ = (4, 3) := rfl

example : sequenceBidegree (k := 2) ⟨[1, 2], by simp⟩ = (4, 5) := rfl

/-! The ring for the plane has no zero divisors. -/

example : NoZeroDivisors (CubesRing 0) := by
  obtain ⟨-, e, -⟩ := exists_polynomialRing 0
  exact e.symm.injective.noZeroDivisors e.symm (map_zero _) (map_mul _)

end TopComb.ConfigurationProducts
