module

import TopComb.OddMaps.BukhCox.Code
import TopComb.OddMaps.BukhCox.Gram
import TopComb.OddMaps.BukhCox.MUB
import TopComb.OddMaps.BukhCox.Asymptotic
import TopComb.OddMaps.BukhCox.CharacterSum
import TopComb.OddMaps.BukhCox.RealMUB
import TopComb.OddMaps.BukhCox.Kerdock
import TopComb.OddMaps.BukhCox.Bound

/-!
# Axiom audit of the Bukh–Cox code constructions

Real Lemmas 16 and 20 of arXiv:1803.02949 and the monotonicity in `d` used in its Section 3, the
quadratic character sums and the Cameron–Seidel real mutually unbiased bases, the Kerdock set,
and Theorem 21 of arXiv:1803.02949 as Theorem 6 of arXiv:2106.14677. The projective-code bounds
use the conventions of arXiv:2106.14677. Every public declaration has a statement check and an
axiom guard (80 here). The step `TopComb.OddMaps.exists_code_orthogonal_append` of
`OddMaps/BlockSimplex.lean` is checked in `Audit/OddMaps.lean`.
-/

#check TopComb.OddMaps.BukhCox.HasCode
/--
info: 'TopComb.OddMaps.BukhCox.HasCode' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.HasCode

#check TopComb.OddMaps.BukhCox.HasCode.of_family
/--
info: 'TopComb.OddMaps.BukhCox.HasCode.of_family' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.HasCode.of_family

#check TopComb.OddMaps.BukhCox.HasCode.mono_coherence
/--
info: 'TopComb.OddMaps.BukhCox.HasCode.mono_coherence' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.HasCode.mono_coherence

#check TopComb.OddMaps.BukhCox.HasCode.pad
/--
info: 'TopComb.OddMaps.BukhCox.HasCode.pad' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.HasCode.pad

#check TopComb.OddMaps.BukhCox.HasCode.arccos_le_projCode
/--
info: 'TopComb.OddMaps.BukhCox.HasCode.arccos_le_projCode' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.HasCode.arccos_le_projCode

#check TopComb.OddMaps.BukhCox.one_le_of_psd_gap
/--
info: 'TopComb.OddMaps.BukhCox.one_le_of_psd_gap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.one_le_of_psd_gap

#check TopComb.OddMaps.BukhCox.allOnes
/--
info: 'TopComb.OddMaps.BukhCox.allOnes' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.allOnes

#check TopComb.OddMaps.BukhCox.gramMatrix
/--
info: 'TopComb.OddMaps.BukhCox.gramMatrix' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.gramMatrix

#check TopComb.OddMaps.BukhCox.hasCode_of_psd_gap
/--
info: 'TopComb.OddMaps.BukhCox.hasCode_of_psd_gap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.hasCode_of_psd_gap

#check TopComb.OddMaps.BukhCox.hasCode_sub_of_psd_gap
/--
info: 'TopComb.OddMaps.BukhCox.hasCode_sub_of_psd_gap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.hasCode_sub_of_psd_gap

#check TopComb.OddMaps.BukhCox.IsMutuallyUnbiased
/--
info: 'TopComb.OddMaps.BukhCox.IsMutuallyUnbiased' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.IsMutuallyUnbiased

#check TopComb.OddMaps.BukhCox.basisUnionGram
/--
info: 'TopComb.OddMaps.BukhCox.basisUnionGram' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisUnionGram

#check TopComb.OddMaps.BukhCox.mubMatrix
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix

#check TopComb.OddMaps.BukhCox.mubEigenvalue
/--
info: 'TopComb.OddMaps.BukhCox.mubEigenvalue' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubEigenvalue

#check TopComb.OddMaps.BukhCox.basisUnionGram_isHermitian
/--
info: 'TopComb.OddMaps.BukhCox.basisUnionGram_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisUnionGram_isHermitian

#check TopComb.OddMaps.BukhCox.basisUnionGram_diag
/--
info: 'TopComb.OddMaps.BukhCox.basisUnionGram_diag' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisUnionGram_diag

#check TopComb.OddMaps.BukhCox.basisUnionGram_mul_self
/--
info: 'TopComb.OddMaps.BukhCox.basisUnionGram_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisUnionGram_mul_self

#check TopComb.OddMaps.BukhCox.mubMatrix_diag
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix_diag' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix_diag

#check TopComb.OddMaps.BukhCox.mubMatrix_abs_le_one
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix_abs_le_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix_abs_le_one

#check TopComb.OddMaps.BukhCox.mubMatrix_gap_eq
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix_gap_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix_gap_eq

#check TopComb.OddMaps.BukhCox.mubMatrix_gap_posSemidef
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix_gap_posSemidef' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix_gap_posSemidef

#check TopComb.OddMaps.BukhCox.basisAnalysis
/--
info: 'TopComb.OddMaps.BukhCox.basisAnalysis' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisAnalysis

#check TopComb.OddMaps.BukhCox.basisAnalysis_injective
/--
info: 'TopComb.OddMaps.BukhCox.basisAnalysis_injective' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.basisAnalysis_injective

#check TopComb.OddMaps.BukhCox.mubMatrix_kernel_finrank
/--
info: 'TopComb.OddMaps.BukhCox.mubMatrix_kernel_finrank' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubMatrix_kernel_finrank

#check TopComb.OddMaps.BukhCox.one_le_mubEigenvalue
/--
info: 'TopComb.OddMaps.BukhCox.one_le_mubEigenvalue' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.one_le_mubEigenvalue

#check TopComb.OddMaps.BukhCox.mubEigenvalue_pos
/--
info: 'TopComb.OddMaps.BukhCox.mubEigenvalue_pos' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubEigenvalue_pos

#check TopComb.OddMaps.BukhCox.one_lt_mul_mubEigenvalue
/--
info: 'TopComb.OddMaps.BukhCox.one_lt_mul_mubEigenvalue' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.one_lt_mul_mubEigenvalue

#check TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased_replicated
/--
info: 'TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased_replicated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased_replicated

#check TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased
/--
info: 'TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.hasCode_of_mutuallyUnbiased

#check TopComb.OddMaps.BukhCox.arccos_le_projCode_of_mutuallyUnbiased
/--
info: 'TopComb.OddMaps.BukhCox.arccos_le_projCode_of_mutuallyUnbiased' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.arccos_le_projCode_of_mutuallyUnbiased

#check TopComb.OddMaps.BukhCox.quotientCoherence
/--
info: 'TopComb.OddMaps.BukhCox.quotientCoherence' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.quotientCoherence

#check TopComb.OddMaps.BukhCox.tendsto_mul_quotientCoherence
/--
info: 'TopComb.OddMaps.BukhCox.tendsto_mul_quotientCoherence' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.tendsto_mul_quotientCoherence

#check TopComb.OddMaps.BukhCox.eventually_hasCode_of_arithmetic_progression
/--
info: 'TopComb.OddMaps.BukhCox.eventually_hasCode_of_arithmetic_progression' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.eventually_hasCode_of_arithmetic_progression

#check TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_eventually_hasCode
/--
info: 'TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_eventually_hasCode' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_eventually_hasCode

#check TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_arithmetic_progression
/--
info: 'TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_arithmetic_progression' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_arithmetic_progression

#check TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_psd_gap
/--
info: 'TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_psd_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_psd_gap

#check TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_mutuallyUnbiased
/--
info: 'TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_mutuallyUnbiased' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_projective_asymptotic_of_mutuallyUnbiased

#check TopComb.OddMaps.BukhCox.sgn2
/--
info: 'TopComb.OddMaps.BukhCox.sgn2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sgn2

#check TopComb.OddMaps.BukhCox.sgn2_zero
/--
info: 'TopComb.OddMaps.BukhCox.sgn2_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sgn2_zero

#check TopComb.OddMaps.BukhCox.sgn2_one
/--
info: 'TopComb.OddMaps.BukhCox.sgn2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sgn2_one

#check TopComb.OddMaps.BukhCox.zmod_two_cases
/--
info: 'TopComb.OddMaps.BukhCox.zmod_two_cases' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.zmod_two_cases

#check TopComb.OddMaps.BukhCox.sgn2_add
/--
info: 'TopComb.OddMaps.BukhCox.sgn2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sgn2_add

#check TopComb.OddMaps.BukhCox.sgn2_mul_self
/--
info: 'TopComb.OddMaps.BukhCox.sgn2_mul_self' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sgn2_mul_self

#check TopComb.OddMaps.BukhCox.abs_sgn2
/--
info: 'TopComb.OddMaps.BukhCox.abs_sgn2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.abs_sgn2

#check TopComb.OddMaps.BukhCox.zmod_two_eq_one_of_ne_zero
/--
info: 'TopComb.OddMaps.BukhCox.zmod_two_eq_one_of_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.zmod_two_eq_one_of_ne_zero

#check TopComb.OddMaps.BukhCox.sum_sgn2_linear
/--
info: 'TopComb.OddMaps.BukhCox.sum_sgn2_linear' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sum_sgn2_linear

#check TopComb.OddMaps.BukhCox.sum_sgn2_sq
/--
info: 'TopComb.OddMaps.BukhCox.sum_sgn2_sq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.sum_sgn2_sq

#check TopComb.OddMaps.BukhCox.abs_sum_sgn2
/--
info: 'TopComb.OddMaps.BukhCox.abs_sum_sgn2' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.abs_sum_sgn2

#check TopComb.OddMaps.BukhCox.bilin_symm_of_alt
/--
info: 'TopComb.OddMaps.BukhCox.bilin_symm_of_alt' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.bilin_symm_of_alt

#check TopComb.OddMaps.BukhCox.exists_quadratic_refinement
/--
info: 'TopComb.OddMaps.BukhCox.exists_quadratic_refinement' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_quadratic_refinement

#check TopComb.OddMaps.BukhCox.charVec
/--
info: 'TopComb.OddMaps.BukhCox.charVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.charVec

#check TopComb.OddMaps.BukhCox.charVec_apply
/--
info: 'TopComb.OddMaps.BukhCox.charVec_apply' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.charVec_apply

#check TopComb.OddMaps.BukhCox.inner_charVec
/--
info: 'TopComb.OddMaps.BukhCox.inner_charVec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.inner_charVec

#check TopComb.OddMaps.BukhCox.orthonormal_charVec
/--
info: 'TopComb.OddMaps.BukhCox.orthonormal_charVec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.orthonormal_charVec

#check TopComb.OddMaps.BukhCox.charBasis
/--
info: 'TopComb.OddMaps.BukhCox.charBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.charBasis

#check TopComb.OddMaps.BukhCox.charBasis_apply
/--
info: 'TopComb.OddMaps.BukhCox.charBasis_apply' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.charBasis_apply

#check TopComb.OddMaps.BukhCox.abs_inner_charVec
/--
info: 'TopComb.OddMaps.BukhCox.abs_inner_charVec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.abs_inner_charVec

#check TopComb.OddMaps.BukhCox.abs_inner_single_charVec
/--
info: 'TopComb.OddMaps.BukhCox.abs_inner_single_charVec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.abs_inner_single_charVec

#check TopComb.OddMaps.BukhCox.mubFamily
/--
info: 'TopComb.OddMaps.BukhCox.mubFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.mubFamily

#check TopComb.OddMaps.BukhCox.abs_inner_mubFamily
/--
info: 'TopComb.OddMaps.BukhCox.abs_inner_mubFamily' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.abs_inner_mubFamily

#check TopComb.OddMaps.BukhCox.exists_mutuallyUnbiased_of_quadratic
/--
info: 'TopComb.OddMaps.BukhCox.exists_mutuallyUnbiased_of_quadratic' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_mutuallyUnbiased_of_quadratic

#check TopComb.OddMaps.BukhCox.Kerdock.tr
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.tr' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.tr

#check TopComb.OddMaps.BukhCox.Kerdock.tr_sq
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.tr_sq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.tr_sq

#check TopComb.OddMaps.BukhCox.Kerdock.tr_algebraMap_mul
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.tr_algebraMap_mul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.tr_algebraMap_mul

#check TopComb.OddMaps.BukhCox.Kerdock.tr_one
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.tr_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.tr_one

#check TopComb.OddMaps.BukhCox.Kerdock.tr_nondegenerate
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.tr_nondegenerate' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.tr_nondegenerate

#check TopComb.OddMaps.BukhCox.Kerdock.zmod_two_mul_self
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.zmod_two_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.zmod_two_mul_self

#check TopComb.OddMaps.BukhCox.Kerdock.zmod_two_eq_of_add_eq_zero
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.zmod_two_eq_of_add_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.zmod_two_eq_of_add_eq_zero

#check TopComb.OddMaps.BukhCox.Kerdock.Space
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.Space' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.Space

#check TopComb.OddMaps.BukhCox.Kerdock.form
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.form' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.form

#check TopComb.OddMaps.BukhCox.Kerdock.form_apply
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.form_apply' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.form_apply

#check TopComb.OddMaps.BukhCox.Kerdock.form_self
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.form_self' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.form_self

#check TopComb.OddMaps.BukhCox.Kerdock.form_add_nondegenerate
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.form_add_nondegenerate' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.form_add_nondegenerate

#check TopComb.OddMaps.BukhCox.Kerdock.pair
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.pair' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.pair

#check TopComb.OddMaps.BukhCox.Kerdock.pair_nondegenerate
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.pair_nondegenerate' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.pair_nondegenerate

#check TopComb.OddMaps.BukhCox.Kerdock.exists_mutuallyUnbiased
/--
info: 'TopComb.OddMaps.BukhCox.Kerdock.exists_mutuallyUnbiased' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.Kerdock.exists_mutuallyUnbiased

#check TopComb.OddMaps.BukhCox.projCode_antitone
/--
info: 'TopComb.OddMaps.BukhCox.projCode_antitone' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.projCode_antitone

#check TopComb.OddMaps.BukhCox.exists_four_pow
/--
info: 'TopComb.OddMaps.BukhCox.exists_four_pow' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_four_pow

#check TopComb.OddMaps.BukhCox.kerdock_coeff_le
/--
info: 'TopComb.OddMaps.BukhCox.kerdock_coeff_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.kerdock_coeff_le

#check TopComb.OddMaps.BukhCox.exists_projective_bound
/--
info: 'TopComb.OddMaps.BukhCox.exists_projective_bound' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.BukhCox.exists_projective_bound
