module

import TopComb.Cech.SegmentSuspensionCup
import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryQuotient
import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryQuotientRing
import TopComb.CechBorel.InvolutionExamples.SymmetricUnitaryColumn

/-!
# Axiom audit of the library: the symmetric space `SU(3)/SO(3)`

The public definitions and results on the canonical involution and the mod 2 cohomology ring of
`SU(3)/SO(3)` (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 414). Run with
`lake env lean -DwarningAsError=true Audit/SpecialUnitaryQuotient.lean`; the guards require that
nothing depends on axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.Cech.segTopRel
/-- info: 'TopComb.Cech.segTopRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segTopRel

#check TopComb.Cech.segTopRel_subset
/-- info: 'TopComb.Cech.segTopRel_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segTopRel_subset

#check TopComb.Cech.segBot_preimage_segTopRel
/-- info: 'TopComb.Cech.segBot_preimage_segTopRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBot_preimage_segTopRel

#check TopComb.Cech.segBot_mem_segRel
/-- info: 'TopComb.Cech.segBot_mem_segRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBot_mem_segRel

#check TopComb.Cech.subsingleton_cohomology_segTopRel
/-- info: 'TopComb.Cech.subsingleton_cohomology_segTopRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_segTopRel

#check TopComb.Cech.exists_segSuspension_cup
/-- info: 'TopComb.Cech.exists_segSuspension_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_segSuspension_cup

#check TopComb.specialUnitaryConj
/-- info: 'TopComb.specialUnitaryConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialUnitaryConj

#check TopComb.coe_specialUnitaryConj
/-- info: 'TopComb.coe_specialUnitaryConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_specialUnitaryConj

#check TopComb.specialUnitaryConj_conj
/-- info: 'TopComb.specialUnitaryConj_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialUnitaryConj_conj

#check TopComb.continuous_specialUnitaryConj
/-- info: 'TopComb.continuous_specialUnitaryConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_specialUnitaryConj

#check TopComb.SymmetricUnitary
/-- info: 'TopComb.SymmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary

#check TopComb.SymmetricUnitary.mk'
/-- info: 'TopComb.SymmetricUnitary.mk'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.mk'

#check TopComb.SymmetricUnitary.apply_comm
/-- info: 'TopComb.SymmetricUnitary.apply_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.apply_comm

#check TopComb.SymmetricUnitary.adjugate_apply
/-- info: 'TopComb.SymmetricUnitary.adjugate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.adjugate_apply

#check TopComb.SymmetricUnitary.sum_mul_star
/-- info: 'TopComb.SymmetricUnitary.sum_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.sum_mul_star

#check TopComb.SymmetricUnitary.column
/-- info: 'TopComb.SymmetricUnitary.column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.column

#check TopComb.SymmetricUnitary.column_apply
/-- info: 'TopComb.SymmetricUnitary.column_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.column_apply

#check TopComb.firstAxis
/-- info: 'TopComb.firstAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstAxis

#check TopComb.SymmetricUnitary.ext_apply
/-- info: 'TopComb.SymmetricUnitary.ext_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricUnitary.ext_apply

#check TopComb.mul_star_add_ne_zero
/-- info: 'TopComb.mul_star_add_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_star_add_ne_zero

#check TopComb.mem_preimage_firstAxis
/-- info: 'TopComb.mem_preimage_firstAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_preimage_firstAxis

#check TopComb.injOn_symmetricColumn
/-- info: 'TopComb.injOn_symmetricColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_symmetricColumn

#check TopComb.Circle.mul_star_self
/-- info: 'TopComb.Circle.mul_star_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.mul_star_self

#check TopComb.halfCircle
/-- info: 'TopComb.halfCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfCircle

#check TopComb.continuous_halfCircle
/-- info: 'TopComb.continuous_halfCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfCircle

#check TopComb.star_halfCircle_sq
/-- info: 'TopComb.star_halfCircle_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_halfCircle_sq

#check TopComb.exists_halfCircle_eq
/-- info: 'TopComb.exists_halfCircle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfCircle_eq

#check TopComb.halfCircle_eq_iff
/-- info: 'TopComb.halfCircle_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfCircle_eq_iff

#check TopComb.star_halfCircle_sq_eq_one_iff
/-- info: 'TopComb.star_halfCircle_sq_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_halfCircle_sq_eq_one_iff

#check TopComb.blockSet
/-- info: 'TopComb.blockSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSet

#check TopComb.entries_of_mem_blockSet
/-- info: 'TopComb.entries_of_mem_blockSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.entries_of_mem_blockSet

#check TopComb.eq_of_mem_blockSet
/-- info: 'TopComb.eq_of_mem_blockSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_mem_blockSet

#check TopComb.invSqrtTwo
/-- info: 'TopComb.invSqrtTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invSqrtTwo

#check TopComb.two_mul_invSqrtTwo_sq
/-- info: 'TopComb.two_mul_invSqrtTwo_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_invSqrtTwo_sq

#check TopComb.star_invSqrtTwo
/-- info: 'TopComb.star_invSqrtTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_invSqrtTwo

#check TopComb.UnitVectorTwo
/-- info: 'TopComb.UnitVectorTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitVectorTwo

#check TopComb.hopfFst
/-- info: 'TopComb.hopfFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfFst

#check TopComb.hopfSnd
/-- info: 'TopComb.hopfSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfSnd

#check TopComb.sum_mul_star_unitVectorTwo
/-- info: 'TopComb.sum_mul_star_unitVectorTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mul_star_unitVectorTwo

#check TopComb.star_hopfFst
/-- info: 'TopComb.star_hopfFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_hopfFst

#check TopComb.star_hopfSnd
/-- info: 'TopComb.star_hopfSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_hopfSnd

#check TopComb.sum_mul_star_frame
/-- info: 'TopComb.sum_mul_star_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mul_star_frame

#check TopComb.frame_injective
/-- info: 'TopComb.frame_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_injective

#check TopComb.hopfMatrix
/-- info: 'TopComb.hopfMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfMatrix

#check TopComb.sqrt_one_sub_sq
/-- info: 'TopComb.sqrt_one_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrt_one_sub_sq

#check TopComb.quarterCircle
/-- info: 'TopComb.quarterCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quarterCircle

#check TopComb.quarterCircle_sq
/-- info: 'TopComb.quarterCircle_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quarterCircle_sq

#check TopComb.arcMatrix
/-- info: 'TopComb.arcMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcMatrix

#check TopComb.congruent
/-- info: 'TopComb.congruent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.congruent

#check TopComb.coe_congruent
/-- info: 'TopComb.coe_congruent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_congruent

#check TopComb.cylinderPoint
/-- info: 'TopComb.cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint

#check TopComb.cylinderPoint_zero_zero
/-- info: 'TopComb.cylinderPoint_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_zero_zero

#check TopComb.cylinderPoint_one_zero
/-- info: 'TopComb.cylinderPoint_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_one_zero

#check TopComb.cylinderPoint_two_zero
/-- info: 'TopComb.cylinderPoint_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_two_zero

#check TopComb.exists_hopf_eq
/-- info: 'TopComb.exists_hopf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hopf_eq

#check TopComb.cylinderPoint_one
/-- info: 'TopComb.cylinderPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_one

#check TopComb.cylinderPoint_smul
/-- info: 'TopComb.cylinderPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_smul

#check TopComb.exists_smul_eq_of_cylinderPoint_eq
/-- info: 'TopComb.exists_smul_eq_of_cylinderPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_cylinderPoint_eq

#check TopComb.exists_frame_eq
/-- info: 'TopComb.exists_frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frame_eq

#check TopComb.nonnegSet
/-- info: 'TopComb.nonnegSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonnegSet

#check TopComb.one_sub_sq_pos
/-- info: 'TopComb.one_sub_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_sq_pos

#check TopComb.exists_cylinderPoint_eq
/-- info: 'TopComb.exists_cylinderPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderPoint_eq

#check TopComb.norm_star_halfCircle_mul
/-- info: 'TopComb.norm_star_halfCircle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_star_halfCircle_mul

#check TopComb.exists_cylinderPoint
/-- info: 'TopComb.exists_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderPoint

#check TopComb.cylinderPoint_mem_nonnegSet
/-- info: 'TopComb.cylinderPoint_mem_nonnegSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_mem_nonnegSet

#check TopComb.cylinderPoint_eq
/-- info: 'TopComb.cylinderPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_eq

#check TopComb.segment_eq_of_cylinderPoint_eq
/-- info: 'TopComb.segment_eq_of_cylinderPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segment_eq_of_cylinderPoint_eq

#check TopComb.continuous_cylinderPoint
/-- info: 'TopComb.continuous_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cylinderPoint

#check TopComb.realSpecialUnitary
/-- info: 'TopComb.realSpecialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realSpecialUnitary

#check TopComb.mem_realSpecialUnitary
/-- info: 'TopComb.mem_realSpecialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_realSpecialUnitary

#check TopComb.isClosed_realSpecialUnitary
/-- info: 'TopComb.isClosed_realSpecialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_realSpecialUnitary

#check TopComb.specialOrthogonalHom
/-- info: 'TopComb.specialOrthogonalHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOrthogonalHom

#check TopComb.range_specialOrthogonalHom
/-- info: 'TopComb.range_specialOrthogonalHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_specialOrthogonalHom

#check TopComb.symmetricSquare
/-- info: 'TopComb.symmetricSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricSquare

#check TopComb.coe_symmetricSquare
/-- info: 'TopComb.coe_symmetricSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_symmetricSquare

#check TopComb.continuous_symmetricSquare
/-- info: 'TopComb.continuous_symmetricSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_symmetricSquare

#check TopComb.symmetricSquare_eq_iff
/-- info: 'TopComb.symmetricSquare_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricSquare_eq_iff

#check TopComb.star_symmetricUnitary
/-- info: 'TopComb.star_symmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_symmetricUnitary

#check TopComb.surjective_symmetricSquare
/-- info: 'TopComb.surjective_symmetricSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_symmetricSquare

#check TopComb.quotientSymmetric
/-- info: 'TopComb.quotientSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientSymmetric

#check TopComb.quotientSymmetric_mk
/-- info: 'TopComb.quotientSymmetric_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientSymmetric_mk

#check TopComb.quotientSymmetricHomeomorph
/-- info: 'TopComb.quotientSymmetricHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientSymmetricHomeomorph

#check TopComb.canonicalInvolution
/-- info: 'TopComb.canonicalInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.canonicalInvolution

#check TopComb.canonicalInvolution_mk
/-- info: 'TopComb.canonicalInvolution_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.canonicalInvolution_mk

#check TopComb.canonicalInvolution_involutive
/-- info: 'TopComb.canonicalInvolution_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.canonicalInvolution_involutive

#check TopComb.continuous_canonicalInvolution
/-- info: 'TopComb.continuous_canonicalInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_canonicalInvolution

#check TopComb.contMDiff_canonicalInvolution
/-- info: 'TopComb.contMDiff_canonicalInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_canonicalInvolution

#check TopComb.quotientSymmetric_canonicalInvolution
/-- info: 'TopComb.quotientSymmetric_canonicalInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientSymmetric_canonicalInvolution

#check TopComb.realUnitVector
/-- info: 'TopComb.realUnitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realUnitVector

#check TopComb.realUnitVector_apply
/-- info: 'TopComb.realUnitVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realUnitVector_apply

#check TopComb.continuous_realUnitVector
/-- info: 'TopComb.continuous_realUnitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_realUnitVector

#check TopComb.exists_ne_zero_of_unit
/-- info: 'TopComb.exists_ne_zero_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_zero_of_unit

#check TopComb.lineReflection_real_eq_iff
/-- info: 'TopComb.lineReflection_real_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineReflection_real_eq_iff

#check TopComb.exists_real_lineReflection_eq
/-- info: 'TopComb.exists_real_lineReflection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_real_lineReflection_eq

#check TopComb.realReflection
/-- info: 'TopComb.realReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realReflection

#check TopComb.fixedConjMap
/-- info: 'TopComb.fixedConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedConjMap

#check TopComb.fixedConjMap_mk
/-- info: 'TopComb.fixedConjMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedConjMap_mk

#check TopComb.continuous_fixedConjMap
/-- info: 'TopComb.continuous_fixedConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedConjMap

#check TopComb.injective_fixedConjMap
/-- info: 'TopComb.injective_fixedConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_fixedConjMap

#check TopComb.range_fixedConjMap
/-- info: 'TopComb.range_fixedConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_fixedConjMap

#check TopComb.fixedConjHomeomorph
/-- info: 'TopComb.fixedConjHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedConjHomeomorph

#check TopComb.HopfCylinder
/-- info: 'TopComb.HopfCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfCylinder

#check TopComb.hopfCyl
/-- info: 'TopComb.hopfCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfCyl

#check TopComb.exists_hopfCyl_eq
/-- info: 'TopComb.exists_hopfCyl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hopfCyl_eq

#check TopComb.hopfCylProd
/-- info: 'TopComb.hopfCylProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfCylProd

#check TopComb.isQuotientMap_hopfCylProd
/-- info: 'TopComb.isQuotientMap_hopfCylProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_hopfCylProd

#check TopComb.cylinderPoint_eq_of_hopfCyl_eq
/-- info: 'TopComb.cylinderPoint_eq_of_hopfCyl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPoint_eq_of_hopfCyl_eq

#check TopComb.hopfCyl_eq_of_cylinderPoint_eq
/-- info: 'TopComb.hopfCyl_eq_of_cylinderPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfCyl_eq_of_cylinderPoint_eq

#check TopComb.cylinderPointMap
/-- info: 'TopComb.cylinderPointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPointMap

#check TopComb.factorsThrough_cylinderPointMap
/-- info: 'TopComb.factorsThrough_cylinderPointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorsThrough_cylinderPointMap

#check TopComb.cylinderMap
/-- info: 'TopComb.cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderMap

#check TopComb.cylinderMap_mk
/-- info: 'TopComb.cylinderMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderMap_mk

#check TopComb.surjective_cylinderMap
/-- info: 'TopComb.surjective_cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cylinderMap

#check TopComb.cylinderMap_preimage
/-- info: 'TopComb.cylinderMap_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderMap_preimage

#check TopComb.injOn_cylinderMap
/-- info: 'TopComb.injOn_cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_cylinderMap

#check TopComb.cylinderEnd
/-- info: 'TopComb.cylinderEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderEnd

#check TopComb.isClosedEmbedding_cylinderEnd
/-- info: 'TopComb.isClosedEmbedding_cylinderEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_cylinderEnd

#check TopComb.range_cylinderEnd
/-- info: 'TopComb.range_cylinderEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_cylinderEnd

#check TopComb.modTwo
/-- info: 'TopComb.modTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modTwo

#check TopComb.hopfCylinderEquiv
/-- info: 'TopComb.hopfCylinderEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfCylinderEquiv

#check TopComb.cohomology_hopfCylinder
/-- info: 'TopComb.cohomology_hopfCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_hopfCylinder

#check TopComb.exists_thomClass_cup_ne_zero
/-- info: 'TopComb.exists_thomClass_cup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_thomClass_cup_ne_zero

#check TopComb.cylinderPull
/-- info: 'TopComb.cylinderPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPull

#check TopComb.bijective_cylinderPull
/-- info: 'TopComb.bijective_cylinderPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cylinderPull

#check TopComb.cohomology_nonnegSet
/-- info: 'TopComb.cohomology_nonnegSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_nonnegSet

#check TopComb.symmetricForget
/-- info: 'TopComb.symmetricForget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricForget

#check TopComb.symmetricRestrict
/-- info: 'TopComb.symmetricRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricRestrict

#check TopComb.injective_symmetricRestrict
/-- info: 'TopComb.injective_symmetricRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_symmetricRestrict

#check TopComb.surjective_symmetricForget
/-- info: 'TopComb.surjective_symmetricForget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_symmetricForget

#check TopComb.injective_symmetricForget
/-- info: 'TopComb.injective_symmetricForget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_symmetricForget

#check TopComb.subsingleton_symmetricUnitary
/-- info: 'TopComb.subsingleton_symmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_symmetricUnitary

#check TopComb.not_subsingleton_two_and_three
/-- info: 'TopComb.not_subsingleton_two_and_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_subsingleton_two_and_three

#check TopComb.exists_ringCup_ne_zero_symmetricUnitary
/-- info: 'TopComb.exists_ringCup_ne_zero_symmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ringCup_ne_zero_symmetricUnitary

#check TopComb.isCohomologySphereProduct_specialUnitaryQuotient
/-- info: 'TopComb.isCohomologySphereProduct_specialUnitaryQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohomologySphereProduct_specialUnitaryQuotient

#check TopComb.compactSpace_hopfCylinder
/-- info: 'TopComb.compactSpace_hopfCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_hopfCylinder

#check TopComb.t2Space_hopfQuotient
/-- info: 'TopComb.t2Space_hopfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_hopfQuotient

#check TopComb.t2Space_hopfCylinder
/-- info: 'TopComb.t2Space_hopfCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_hopfCylinder

#check TopComb.compactSpace_symmetricUnitary
/-- info: 'TopComb.compactSpace_symmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_symmetricUnitary

#check TopComb.connectedSpace_symmetricUnitary
/-- info: 'TopComb.connectedSpace_symmetricUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_symmetricUnitary
