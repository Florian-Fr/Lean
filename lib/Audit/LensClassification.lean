module

import TopComb.TransformationGroups.LensClassificationSigma
import TopComb.TransformationGroups.LensClassificationBrieskorn
import TopComb.TransformationGroups.LensClassificationTheorem

/-! # Axiom audit of the library: the classification by `H₁` of `F(O(n-2), ·)`

Prints the results used for Theorem V.6.4 and Theorem V.9.2 of Bredon's *Introduction to Compact
Transformation Groups* (`H₁(F(O(n-2), Σ_k^{2n-1}); ℤ) ≅ ℤ_k`, `F(O(n-2), W_k^{2n-1}) ≅ W_k^3`, the
index of `W_k^{2n-1}`, the classification of the `O(n)`-spaces over `D²`, and
`Σ_k^{2n-1} ≅ W_k^{2n-1}`) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/LensClassification.lean`. -/

/-! ## `LensClassificationSigma` -/

#check TopComb.fixedPointsHomeomorph
/-- info: 'TopComb.fixedPointsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsHomeomorph

#check TopComb.coe_fixedPointsHomeomorph
/-- info: 'TopComb.coe_fixedPointsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedPointsHomeomorph

#check TopComb.eq_of_addEquiv_zmod
/-- info: 'TopComb.eq_of_addEquiv_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_addEquiv_zmod

#check TopComb.nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace

#check TopComb.nonempty_addEquiv_singularH₁_fixedPoints
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_fixedPoints

#check TopComb.nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent

#check TopComb.sigmaSpaceOver_equivalent_iff_eq
/-- info: 'TopComb.sigmaSpaceOver_equivalent_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_iff_eq

#check TopComb.equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints
/-- info: 'TopComb.equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints

/-! ## `LensClassificationBrieskorn` -/

#check TopComb.complexExtend
/-- info: 'TopComb.complexExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexExtend

#check TopComb.continuous_complexExtend
/-- info: 'TopComb.continuous_complexExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_complexExtend

#check TopComb.orthInvariant_complexExtend
/-- info: 'TopComb.orthInvariant_complexExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthInvariant_complexExtend

#check TopComb.norm_complexExtend
/-- info: 'TopComb.norm_complexExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_complexExtend

#check TopComb.sum_sq_complexExtend
/-- info: 'TopComb.sum_sq_complexExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_sq_complexExtend

#check TopComb.complexExtend_injective
/-- info: 'TopComb.complexExtend_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexExtend_injective

#check TopComb.forall_orthSmul_eq_iff
/-- info: 'TopComb.forall_orthSmul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_orthSmul_eq_iff

#check TopComb.OrthBrieskorn.extendMap
/-- info: 'TopComb.OrthBrieskorn.extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.extendMap

#check TopComb.OrthBrieskorn.coe_extendMap
/-- info: 'TopComb.OrthBrieskorn.coe_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.coe_extendMap

#check TopComb.OrthBrieskorn.extendMap_injective
/-- info: 'TopComb.OrthBrieskorn.extendMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.extendMap_injective

#check TopComb.OrthBrieskorn.range_extendMap
/-- info: 'TopComb.OrthBrieskorn.range_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.range_extendMap

#check TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph
/-- info: 'TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph

#check TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph_apply
/-- info: 'TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph_apply

#check TopComb.nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn

#check TopComb.eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn
/-- info: 'TopComb.eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn

#check TopComb.eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver
/-- info: 'TopComb.eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver

/-! ## `LensClassificationTheorem` -/

#check TopComb.existsUnique_sigmaSpaceOver_equivalent
/-- info: 'TopComb.existsUnique_sigmaSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_sigmaSpaceOver_equivalent

#check TopComb.exists_sigmaSpaceOver_equivalent_addEquiv
/-- info: 'TopComb.exists_sigmaSpaceOver_equivalent_addEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sigmaSpaceOver_equivalent_addEquiv

#check TopComb.equivalent_iff_nonempty_addEquiv_singularH₁
/-- info: 'TopComb.equivalent_iff_nonempty_addEquiv_singularH₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_iff_nonempty_addEquiv_singularH₁

#check TopComb.sigmaSpaceOver_equivalent_orthBrieskornSpaceOver
/-- info: 'TopComb.sigmaSpaceOver_equivalent_orthBrieskornSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_orthBrieskornSpaceOver

#check TopComb.nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn
/-- info: 'TopComb.nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn
