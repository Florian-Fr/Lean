module

import TopComb.ConfigurationProducts.PolynomialRing

/-! # Audit of the homology ring of the unordered configurations of little cubes

The statements and the axioms of the theorems on the ring structure in
`TopComb.ConfigurationProducts`.
-/

namespace TopComb.ConfigurationProducts

#check @TopComb.ConfigurationProducts.cubeSet_injective
/--
info: 'TopComb.ConfigurationProducts.cubeSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubeSet_injective

#check @TopComb.ConfigurationProducts.pairUnion
/--
info: 'TopComb.ConfigurationProducts.pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion

#check @TopComb.ConfigurationProducts.pairUnion_proj
/--
info: 'TopComb.ConfigurationProducts.pairUnion_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion_proj

#check @TopComb.ConfigurationProducts.cubeSet_pairUnion
/--
info: 'TopComb.ConfigurationProducts.cubeSet_pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubeSet_pairUnion

#check @TopComb.ConfigurationProducts.pairUnion_eq_comp
/--
info: 'TopComb.ConfigurationProducts.pairUnion_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion_eq_comp

#check @TopComb.ConfigurationProducts.joined_pair
/--
info: 'TopComb.ConfigurationProducts.joined_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.joined_pair

#check @TopComb.ConfigurationProducts.homotopic_pairUnion
/--
info: 'TopComb.ConfigurationProducts.homotopic_pairUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.homotopic_pairUnion

#check @TopComb.ConfigurationProducts.pairUnion_assoc
/--
info: 'TopComb.ConfigurationProducts.pairUnion_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion_assoc

#check @TopComb.ConfigurationProducts.pairUnion_swap
/--
info: 'TopComb.ConfigurationProducts.pairUnion_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion_swap

#check @TopComb.ConfigurationProducts.homotopic_insertCube
/--
info: 'TopComb.ConfigurationProducts.homotopic_insertCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.homotopic_insertCube

#check @TopComb.ConfigurationProducts.pairUnion_zero
/--
info: 'TopComb.ConfigurationProducts.pairUnion_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pairUnion_zero

#check @TopComb.ConfigurationProducts.finite_cohomology_cubes
/--
info: 'TopComb.ConfigurationProducts.finite_cohomology_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.finite_cohomology_cubes

#check @TopComb.ConfigurationProducts.cubesProduct
/--
info: 'TopComb.ConfigurationProducts.cubesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesProduct

#check @TopComb.ConfigurationProducts.cubesProduct_eq
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesProduct_eq

#check @TopComb.ConfigurationProducts.cubesProduct_one_left
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesProduct_one_left

#check @TopComb.ConfigurationProducts.cubesProduct_comm
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesProduct_comm

#check @TopComb.ConfigurationProducts.cubesProduct_assoc
/--
info: 'TopComb.ConfigurationProducts.cubesProduct_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesProduct_assoc

#check @TopComb.ConfigurationProducts.cubesGCommRing
/--
info: 'TopComb.ConfigurationProducts.cubesGCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesGCommRing

#check @TopComb.ConfigurationProducts.cubesGAlgebra
/--
info: 'TopComb.ConfigurationProducts.cubesGAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.cubesGAlgebra

#check @TopComb.ConfigurationProducts.ofCubes_mul_ofCubes
/--
info: 'TopComb.ConfigurationProducts.ofCubes_mul_ofCubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.ofCubes_mul_ofCubes

#check @TopComb.ConfigurationProducts.bidegreePart_bidegreeClass
/--
info: 'TopComb.ConfigurationProducts.bidegreePart_bidegreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.bidegreePart_bidegreeClass

#check @TopComb.ConfigurationProducts.bidegreePart_bidegreeClass_of_ne
/--
info: 'TopComb.ConfigurationProducts.bidegreePart_bidegreeClass_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.bidegreePart_bidegreeClass_of_ne

#check @TopComb.ConfigurationProducts.ext_bidegreePart
/--
info: 'TopComb.ConfigurationProducts.ext_bidegreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.ext_bidegreePart

#check @TopComb.ConfigurationProducts.bidegreeClass_mul
/--
info: 'TopComb.ConfigurationProducts.bidegreeClass_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.bidegreeClass_mul

#check @TopComb.ConfigurationProducts.finrank_jointKernel_le
/--
info: 'TopComb.ConfigurationProducts.finrank_jointKernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.finrank_jointKernel_le

#check @TopComb.ConfigurationProducts.homotopic_spherePairAt
/--
info: 'TopComb.ConfigurationProducts.homotopic_spherePairAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.homotopic_spherePairAt

#check @TopComb.ConfigurationProducts.evaluation_cubesProduct
/--
info: 'TopComb.ConfigurationProducts.evaluation_cubesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.evaluation_cubesProduct

#check @TopComb.ConfigurationProducts.pull_pairUnion_eq_zero
/--
info: 'TopComb.ConfigurationProducts.pull_pairUnion_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.pull_pairUnion_eq_zero

#check @TopComb.ConfigurationProducts.finrank_homology_cubes
/--
info: 'TopComb.ConfigurationProducts.finrank_homology_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.finrank_homology_cubes

#check @TopComb.ConfigurationProducts.finrank_le_decomposables_add
/--
info: 'TopComb.ConfigurationProducts.finrank_le_decomposables_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.finrank_le_decomposables_add

#check @TopComb.ConfigurationProducts.exists_indecomposables
/--
info: 'TopComb.ConfigurationProducts.exists_indecomposables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.exists_indecomposables

#check @TopComb.ConfigurationProducts.injective_aeval_of_surjective
/--
info: 'TopComb.ConfigurationProducts.injective_aeval_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.injective_aeval_of_surjective

#check @TopComb.ConfigurationProducts.finrank_eq_card_monomials
/--
info: 'TopComb.ConfigurationProducts.finrank_eq_card_monomials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.finrank_eq_card_monomials

#check @TopComb.ConfigurationProducts.exists_polynomialMap_monomial
/--
info: 'TopComb.ConfigurationProducts.exists_polynomialMap_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.exists_polynomialMap_monomial

#check @TopComb.ConfigurationProducts.polynomialMap_surjective
/--
info: 'TopComb.ConfigurationProducts.polynomialMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.polynomialMap_surjective

#check @TopComb.ConfigurationProducts.polynomialMap_bijective
/--
info: 'TopComb.ConfigurationProducts.polynomialMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.polynomialMap_bijective

#check @TopComb.ConfigurationProducts.exists_generatesIndecomposables
/--
info: 'TopComb.ConfigurationProducts.exists_generatesIndecomposables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.exists_generatesIndecomposables

#check @TopComb.ConfigurationProducts.eq_pointClass
/--
info: 'TopComb.ConfigurationProducts.eq_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.eq_pointClass

#check @TopComb.ConfigurationProducts.exists_polynomialRing
/--
info: 'TopComb.ConfigurationProducts.exists_polynomialRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationProducts.exists_polynomialRing

end TopComb.ConfigurationProducts

namespace TopComb.Height

#check @TopComb.Height.eq_of_crossRing
/--
info: 'TopComb.Height.eq_of_crossRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.eq_of_crossRing

#check @TopComb.Height.eq_zero_of_crossSum
/--
info: 'TopComb.Height.eq_zero_of_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.eq_zero_of_crossSum

#check @TopComb.Height.pushSum_prodMap_crossSum
/--
info: 'TopComb.Height.pushSum_prodMap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pushSum_prodMap_crossSum

#check @TopComb.Height.pushSum_prodSwap_crossSum
/--
info: 'TopComb.Height.pushSum_prodSwap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pushSum_prodSwap_crossSum

#check @TopComb.Height.pushSum_prodAssocMap_crossSum
/--
info: 'TopComb.Height.pushSum_prodAssocMap_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pushSum_prodAssocMap_crossSum

#check @TopComb.Height.pushSum_snd_crossSum
/--
info: 'TopComb.Height.pushSum_snd_crossSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pushSum_snd_crossSum

#check @TopComb.Height.eq_smul_pointClass
/--
info: 'TopComb.Height.eq_smul_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.eq_smul_pointClass

#check @TopComb.Height.pushSumEquiv
/--
info: 'TopComb.Height.pushSumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pushSumEquiv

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
