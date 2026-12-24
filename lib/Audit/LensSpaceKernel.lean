module

import TopComb.KTheory.LensSpaceKernelAlgebra
import TopComb.KTheory.LensSpaceKernelLines
import TopComb.KTheory.LensSpaceKernel
import TopComb.KTheory.LensSpaceKernelBundles
import TopComb.KTheory.LensSpaceKernelRestriction
import TopComb.KTheory.LensSpaceKernelCharacters
import TopComb.TransformationGroups.SuspensionKTheoryHomotopy
import TopComb.TransformationGroups.SuspensionKTheorySpace
import TopComb.TransformationGroups.SuspensionKTheory

/-! Audit of the equivariant K-theory of suspensions, spheres and lens spaces (Bredon, *Introduction
to Compact Transformation Groups*, Section VI.10): each `#print axioms` is guarded to list only
axioms among Lean's three standard ones. -/

/-! ### `TopComb.KTheory.LensSpaceKernelAlgebra` -/

#check TopComb.KTheory.exists_one_sub_X_pow_prime
/-- info: 'TopComb.KTheory.exists_one_sub_X_pow_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_one_sub_X_pow_prime

#check TopComb.KTheory.prime_mul_one_sub_dvd
/-- info: 'TopComb.KTheory.prime_mul_one_sub_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.prime_mul_one_sub_dvd

#check TopComb.KTheory.one_sub_pow_prime_dvd
/-- info: 'TopComb.KTheory.one_sub_pow_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_pow_prime_dvd

#check TopComb.KTheory.prime_pow_mul_one_sub_dvd
/-- info: 'TopComb.KTheory.prime_pow_mul_one_sub_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.prime_pow_mul_one_sub_dvd

#check TopComb.KTheory.one_sub_pow_dvd_prime_pow_mul
/-- info: 'TopComb.KTheory.one_sub_pow_dvd_prime_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_pow_dvd_prime_pow_mul

#check TopComb.KTheory.prime_pow_dvd_of_one_sub_pow_dvd
/-- info: 'TopComb.KTheory.prime_pow_dvd_of_one_sub_pow_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.prime_pow_dvd_of_one_sub_pow_dvd

#check TopComb.KTheory.CyclicRepRing
/-- info: 'TopComb.KTheory.CyclicRepRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing

#check TopComb.KTheory.CyclicRepRing.gen
/-- info: 'TopComb.KTheory.CyclicRepRing.gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.gen

#check TopComb.KTheory.CyclicRepRing.gen_pow
/-- info: 'TopComb.KTheory.CyclicRepRing.gen_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.gen_pow

#check TopComb.KTheory.CyclicRepRing.augmentation
/-- info: 'TopComb.KTheory.CyclicRepRing.augmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.augmentation

#check TopComb.KTheory.CyclicRepRing.augmentation_gen
/-- info: 'TopComb.KTheory.CyclicRepRing.augmentation_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.augmentation_gen

#check TopComb.KTheory.CyclicRepRing.one_sub_gen_dvd_iff
/-- info: 'TopComb.KTheory.CyclicRepRing.one_sub_gen_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.one_sub_gen_dvd_iff

#check TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_mul

#check TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_pow_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.eq_zero_of_one_sub_gen_pow_mul

#check TopComb.KTheory.CyclicRepRing.one_sub_pow_dvd_iff
/-- info: 'TopComb.KTheory.CyclicRepRing.one_sub_pow_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.one_sub_pow_dvd_iff

/-! ### `TopComb.KTheory.LensSpaceKernelLines` -/

#check TopComb.KTheory.PowSection
/-- info: 'TopComb.KTheory.PowSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection

#check TopComb.KTheory.unit_zpow_mul_star
/-- info: 'TopComb.KTheory.unit_zpow_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.unit_zpow_mul_star

#check TopComb.KTheory.PowSection.lineMap
/-- info: 'TopComb.KTheory.PowSection.lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.lineMap

#check TopComb.KTheory.PowSection.lineMap_mk
/-- info: 'TopComb.KTheory.PowSection.lineMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.lineMap_mk

#check TopComb.KTheory.PowSection.line
/-- info: 'TopComb.KTheory.PowSection.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.line

#check TopComb.KTheory.PowSection.line_mk
/-- info: 'TopComb.KTheory.PowSection.line_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.line_mk

#check TopComb.KTheory.PowSection.line_isLine
/-- info: 'TopComb.KTheory.PowSection.line_isLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.line_isLine

#check TopComb.KTheory.PowSection.transition
/-- info: 'TopComb.KTheory.PowSection.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.transition

#check TopComb.KTheory.PowSection.transition_mk
/-- info: 'TopComb.KTheory.PowSection.transition_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.transition_mk

#check TopComb.KTheory.PowSection.mvnEquiv_line
/-- info: 'TopComb.KTheory.PowSection.mvnEquiv_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.mvnEquiv_line

#check TopComb.KTheory.PowSection.toK_line_eq
/-- info: 'TopComb.KTheory.PowSection.toK_line_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.toK_line_eq

#check TopComb.KTheory.PowSection.kron
/-- info: 'TopComb.KTheory.PowSection.kron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.kron

#check TopComb.KTheory.PowSection.line_kron
/-- info: 'TopComb.KTheory.PowSection.line_kron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.line_kron

#check TopComb.KTheory.PowSection.one
/-- info: 'TopComb.KTheory.PowSection.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.one

#check TopComb.KTheory.PowSection.toK_line_one
/-- info: 'TopComb.KTheory.PowSection.toK_line_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.toK_line_one

#check TopComb.KTheory.PowSection.taut
/-- info: 'TopComb.KTheory.PowSection.taut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.taut

#check TopComb.KTheory.PowSection.line_taut
/-- info: 'TopComb.KTheory.PowSection.line_taut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.line_taut

#check TopComb.KTheory.conjPow
/-- info: 'TopComb.KTheory.conjPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjPow

#check TopComb.KTheory.continuous_conjPow
/-- info: 'TopComb.KTheory.continuous_conjPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuous_conjPow

#check TopComb.KTheory.conjPow_natCast
/-- info: 'TopComb.KTheory.conjPow_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjPow_natCast

#check TopComb.KTheory.norm_conjPow
/-- info: 'TopComb.KTheory.norm_conjPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.norm_conjPow

#check TopComb.KTheory.conjPow_mul
/-- info: 'TopComb.KTheory.conjPow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjPow_mul

#check TopComb.KTheory.powVec
/-- info: 'TopComb.KTheory.powVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powVec

#check TopComb.KTheory.continuous_powVec
/-- info: 'TopComb.KTheory.continuous_powVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuous_powVec

#check TopComb.KTheory.powVec_ne_zero
/-- info: 'TopComb.KTheory.powVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powVec_ne_zero

#check TopComb.KTheory.powVec_smul
/-- info: 'TopComb.KTheory.powVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powVec_smul

#check TopComb.KTheory.norm_unit_zpow
/-- info: 'TopComb.KTheory.norm_unit_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.norm_unit_zpow

#check TopComb.KTheory.powSection
/-- info: 'TopComb.KTheory.powSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powSection

#check TopComb.KTheory.powSection_apply
/-- info: 'TopComb.KTheory.powSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powSection_apply

#check TopComb.KTheory.powLine
/-- info: 'TopComb.KTheory.powLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLine

#check TopComb.KTheory.PowSection.toK_line
/-- info: 'TopComb.KTheory.PowSection.toK_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.toK_line

#check TopComb.KTheory.powLine_add
/-- info: 'TopComb.KTheory.powLine_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLine_add

#check TopComb.KTheory.powLine_zero
/-- info: 'TopComb.KTheory.powLine_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLine_zero

#check TopComb.KTheory.powLine_one
/-- info: 'TopComb.KTheory.powLine_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLine_one

#check TopComb.KTheory.powLineUnit
/-- info: 'TopComb.KTheory.powLineUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLineUnit

#check TopComb.KTheory.powLineHom
/-- info: 'TopComb.KTheory.powLineHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLineHom

#check TopComb.KTheory.powLineUnit_zpow
/-- info: 'TopComb.KTheory.powLineUnit_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.powLineUnit_zpow

#check TopComb.KTheory.laurentHom
/-- info: 'TopComb.KTheory.laurentHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom

#check TopComb.KTheory.laurentHom_T
/-- info: 'TopComb.KTheory.laurentHom_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom_T

#check TopComb.KTheory.laurentHom_toLaurent
/-- info: 'TopComb.KTheory.laurentHom_toLaurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom_toLaurent

#check TopComb.KTheory.exists_eq_T_mul_aeval
/-- info: 'TopComb.KTheory.exists_eq_T_mul_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_T_mul_aeval

#check TopComb.KTheory.laurentHom_T_mul_aeval
/-- info: 'TopComb.KTheory.laurentHom_T_mul_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom_T_mul_aeval

#check TopComb.KTheory.laurentHom_surjective
/-- info: 'TopComb.KTheory.laurentHom_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom_surjective

#check TopComb.KTheory.laurentHom_eq_zero_iff
/-- info: 'TopComb.KTheory.laurentHom_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentHom_eq_zero_iff

/-! ### `TopComb.KTheory.LensSpaceKernel` -/

#check TopComb.KTheory.exists_unit_pow_eq
/-- info: 'TopComb.KTheory.exists_unit_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_unit_pow_eq

#check TopComb.KTheory.norm_toLp_of_dotProduct_star
/-- info: 'TopComb.KTheory.norm_toLp_of_dotProduct_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.norm_toLp_of_dotProduct_star

#check TopComb.KTheory.PowSection.sphereMap
/-- info: 'TopComb.KTheory.PowSection.sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.sphereMap

#check TopComb.KTheory.PowSection.sphereProj_sphereMap
/-- info: 'TopComb.KTheory.PowSection.sphereProj_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.sphereProj_sphereMap

#check TopComb.KTheory.PowSection.sphereMap_eq_iff
/-- info: 'TopComb.KTheory.PowSection.sphereMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.sphereMap_eq_iff

#check TopComb.KTheory.PowSection.surjective_sphereMap
/-- info: 'TopComb.KTheory.PowSection.surjective_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.PowSection.surjective_sphereMap

#check TopComb.KTheory.lensMap
/-- info: 'TopComb.KTheory.lensMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.lensMap

#check TopComb.KTheory.lensMap_apply
/-- info: 'TopComb.KTheory.lensMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.lensMap_apply

#check TopComb.KTheory.lensHomeomorph
/-- info: 'TopComb.KTheory.lensHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.lensHomeomorph

#check TopComb.KTheory.lensHomeomorph_apply
/-- info: 'TopComb.KTheory.lensHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.lensHomeomorph_apply

#check TopComb.KTheory.pull_eq_zero_iff_of_lens
/-- info: 'TopComb.KTheory.pull_eq_zero_iff_of_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_eq_zero_iff_of_lens

#check TopComb.KTheory.pull_laurentHom_eq_zero_iff
/-- info: 'TopComb.KTheory.pull_laurentHom_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_laurentHom_eq_zero_iff

#check TopComb.KTheory.CyclicRepRing.pull_powLine_pow
/-- info: 'TopComb.KTheory.CyclicRepRing.pull_powLine_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.pull_powLine_pow

#check TopComb.KTheory.CyclicRepRing.toK
/-- info: 'TopComb.KTheory.CyclicRepRing.toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.toK

#check TopComb.KTheory.CyclicRepRing.toK_mk
/-- info: 'TopComb.KTheory.CyclicRepRing.toK_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.toK_mk

#check TopComb.KTheory.CyclicRepRing.toK_gen
/-- info: 'TopComb.KTheory.CyclicRepRing.toK_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.toK_gen

#check TopComb.KTheory.CyclicRepRing.toK_eq_zero_iff
/-- info: 'TopComb.KTheory.CyclicRepRing.toK_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.toK_eq_zero_iff

/-! ### `TopComb.KTheory.LensSpaceKernelBundles` -/

#check TopComb.TopVectorBundle.coordinateBundle
/-- info: 'TopComb.TopVectorBundle.coordinateBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.coordinateBundle

#check TopComb.TopVectorBundle.matrixHom
/-- info: 'TopComb.TopVectorBundle.matrixHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.matrixHom

#check TopComb.TopVectorBundle.coordinateMap
/-- info: 'TopComb.TopVectorBundle.coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.coordinateMap

#check TopComb.TopVectorBundle.coordinateMap_matrixHom
/-- info: 'TopComb.TopVectorBundle.coordinateMap_matrixHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.coordinateMap_matrixHom

#check TopComb.TopVectorBundle.continuous_coordinateMap
/-- info: 'TopComb.TopVectorBundle.continuous_coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.continuous_coordinateMap

#check TopComb.TopVectorBundle.homMatrix
/-- info: 'TopComb.TopVectorBundle.homMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.homMatrix

#check TopComb.TopVectorBundle.homMatrix_mulVec
/-- info: 'TopComb.TopVectorBundle.homMatrix_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.homMatrix_mulVec

#check TopComb.TopVectorBundle.coordinateHom_ext
/-- info: 'TopComb.TopVectorBundle.coordinateHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.coordinateHom_ext

#check TopComb.TopVectorBundle.matrixHom_homMatrix
/-- info: 'TopComb.TopVectorBundle.matrixHom_homMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.matrixHom_homMatrix

#check TopComb.TopVectorBundle.matrixHom_comp
/-- info: 'TopComb.TopVectorBundle.matrixHom_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.matrixHom_comp

#check TopComb.TopVectorBundle.homMatrix_eq_of
/-- info: 'TopComb.TopVectorBundle.homMatrix_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.homMatrix_eq_of

#check TopComb.TopVectorBundle.homMatrix_comp
/-- info: 'TopComb.TopVectorBundle.homMatrix_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.homMatrix_comp

#check TopComb.TopVectorBundle.Splits
/-- info: 'TopComb.TopVectorBundle.Splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits

#check TopComb.TopVectorBundle.Splits.mul_self
/-- info: 'TopComb.TopVectorBundle.Splits.mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.mul_self

#check TopComb.TopVectorBundle.Splits.nonempty_iso
/-- info: 'TopComb.TopVectorBundle.Splits.nonempty_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.nonempty_iso

#check TopComb.TopVectorBundle.Splits.of_iso
/-- info: 'TopComb.TopVectorBundle.Splits.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.of_iso

#check TopComb.TopVectorBundle.Splits.equivalent
/-- info: 'TopComb.TopVectorBundle.Splits.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.equivalent

#check TopComb.TopVectorBundle.Splits.of_equivalent
/-- info: 'TopComb.TopVectorBundle.Splits.of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.of_equivalent

#check TopComb.TopVectorBundle.blockSum_mulVec
/-- info: 'TopComb.TopVectorBundle.blockSum_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.blockSum_mulVec

#check TopComb.TopVectorBundle.Splits.whitneySum
/-- info: 'TopComb.TopVectorBundle.Splits.whitneySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.whitneySum

#check TopComb.TopVectorBundle.ofProj
/-- info: 'TopComb.TopVectorBundle.ofProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.ofProj

#check TopComb.TopVectorBundle.splits_ofProj
/-- info: 'TopComb.TopVectorBundle.splits_ofProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.splits_ofProj

#check TopComb.TopVectorBundle.exists_splits_of_retraction
/-- info: 'TopComb.TopVectorBundle.exists_splits_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_splits_of_retraction

#check TopComb.TopVectorBundle.exists_splits
/-- info: 'TopComb.TopVectorBundle.exists_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_splits

#check TopComb.KTheory.toVect_eq_iff_of_splits
/-- info: 'TopComb.KTheory.toVect_eq_iff_of_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toVect_eq_iff_of_splits

#check TopComb.KTheory.vectBundleEquiv
/-- info: 'TopComb.KTheory.vectBundleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.vectBundleEquiv

#check TopComb.KTheory.vectBundleEquiv_toVect
/-- info: 'TopComb.KTheory.vectBundleEquiv_toVect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.vectBundleEquiv_toVect

#check TopComb.KTheory.kBundleEquiv
/-- info: 'TopComb.KTheory.kBundleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundleEquiv

#check TopComb.KTheory.kBundleEquiv_toK
/-- info: 'TopComb.KTheory.kBundleEquiv_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundleEquiv_toK

/-! ### `TopComb.KTheory.LensSpaceKernelRestriction` -/

#check TopComb.KTheory.CharacterSpace
/-- info: 'TopComb.KTheory.CharacterSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CharacterSpace

#check TopComb.KTheory.CharacterSpace.val
/-- info: 'TopComb.KTheory.CharacterSpace.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CharacterSpace.val

#check TopComb.KTheory.CharacterSpace.val_smul
/-- info: 'TopComb.KTheory.CharacterSpace.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CharacterSpace.val_smul

#check TopComb.KTheory.laurentRep
/-- info: 'TopComb.KTheory.laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep

#check TopComb.KTheory.laurentRep_C_mul_T
/-- info: 'TopComb.KTheory.laurentRep_C_mul_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_C_mul_T

#check TopComb.KTheory.laurentRep_T
/-- info: 'TopComb.KTheory.laurentRep_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_T

#check TopComb.KTheory.laurent_addHom_ext
/-- info: 'TopComb.KTheory.laurent_addHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurent_addHom_ext

#check TopComb.KTheory.lieGroup_of_injective_character
/-- info: 'TopComb.KTheory.lieGroup_of_injective_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.lieGroup_of_injective_character

#check TopComb.KTheory.exists_character_eq_of_pow_eq_one
/-- info: 'TopComb.KTheory.exists_character_eq_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_character_eq_of_pow_eq_one

#check TopComb.KTheory.unitOfCircle
/-- info: 'TopComb.KTheory.unitOfCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.unitOfCircle

#check TopComb.KTheory.surjective_unitOfCircle
/-- info: 'TopComb.KTheory.surjective_unitOfCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.surjective_unitOfCircle

#check TopComb.KTheory.mk_eq_of_orbitRel
/-- info: 'TopComb.KTheory.mk_eq_of_orbitRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.mk_eq_of_orbitRel

#check TopComb.KTheory.orbitToProjective
/-- info: 'TopComb.KTheory.orbitToProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.orbitToProjective

#check TopComb.KTheory.orbitToProjective_mk
/-- info: 'TopComb.KTheory.orbitToProjective_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.orbitToProjective_mk

#check TopComb.KTheory.nonempty_characterBundleIso
/-- info: 'TopComb.KTheory.nonempty_characterBundleIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_characterBundleIso

#check TopComb.KTheory.eq_one_of_smul_eq_of_character
/-- info: 'TopComb.KTheory.eq_one_of_smul_eq_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_one_of_smul_eq_of_character

#check TopComb.KTheory.hasEquivariantCharts_of_character
/-- info: 'TopComb.KTheory.hasEquivariantCharts_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasEquivariantCharts_of_character

#check TopComb.KTheory.kBundle_pointPullback_laurentRep
/-- info: 'TopComb.KTheory.kBundle_pointPullback_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundle_pointPullback_laurentRep

#check TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff
/-- info: 'TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff

#check TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_bijective
/-- info: 'TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_bijective

#check TopComb.KTheory.orbitRel_mk_eq_iff_of_finite
/-- info: 'TopComb.KTheory.orbitRel_mk_eq_iff_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.orbitRel_mk_eq_iff_of_finite

#check TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_pull
/-- info: 'TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_pull

#check TopComb.KTheory.t2Space_orbit_of_finite
/-- info: 'TopComb.KTheory.t2Space_orbit_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.t2Space_orbit_of_finite

#check TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_finite
/-- info: 'TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_laurentRep_eq_zero_iff_of_finite

/-! ### `TopComb.KTheory.LensSpaceKernelCharacters` -/

#check TopComb.KTheory.pointTrace
/-- info: 'TopComb.KTheory.pointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointTrace

#check TopComb.KTheory.pointTrace_eq
/-- info: 'TopComb.KTheory.pointTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointTrace_eq

#check TopComb.KTheory.pointTrace_eq_of_iso
/-- info: 'TopComb.KTheory.pointTrace_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointTrace_eq_of_iso

#check TopComb.KTheory.pointTrace_whitneySum
/-- info: 'TopComb.KTheory.pointTrace_whitneySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointTrace_whitneySum

#check TopComb.KTheory.traceHom
/-- info: 'TopComb.KTheory.traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.traceHom

#check TopComb.KTheory.traceHom_of
/-- info: 'TopComb.KTheory.traceHom_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.traceHom_of

#check TopComb.KTheory.cls_eq_of_linearEquiv
/-- info: 'TopComb.KTheory.cls_eq_of_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cls_eq_of_linearEquiv

#check TopComb.KTheory.pointFiberRep_characterSpace
/-- info: 'TopComb.KTheory.pointFiberRep_characterSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointFiberRep_characterSpace

#check TopComb.KTheory.pointTrace_characterSpace
/-- info: 'TopComb.KTheory.pointTrace_characterSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointTrace_characterSpace

#check TopComb.KTheory.traceHom_laurentRep
/-- info: 'TopComb.KTheory.traceHom_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.traceHom_laurentRep

#check TopComb.KTheory.eval_eq_zero_of_laurentRep
/-- info: 'TopComb.KTheory.eval_eq_zero_of_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eval_eq_zero_of_laurentRep

#check TopComb.KTheory.laurentRep_eq_zero_iff_of_infinite
/-- info: 'TopComb.KTheory.laurentRep_eq_zero_iff_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_eq_zero_iff_of_infinite

#check TopComb.KTheory.X_pow_sub_one_dvd_of_laurentRep
/-- info: 'TopComb.KTheory.X_pow_sub_one_dvd_of_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.X_pow_sub_one_dvd_of_laurentRep

#check TopComb.KTheory.laurentRep_T_mul
/-- info: 'TopComb.KTheory.laurentRep_T_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_T_mul

#check TopComb.KTheory.laurentRep_eq_zero_iff_of_finite
/-- info: 'TopComb.KTheory.laurentRep_eq_zero_iff_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_eq_zero_iff_of_finite

#check TopComb.KTheory.exists_character_of_irrepModel
/-- info: 'TopComb.KTheory.exists_character_of_irrepModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_character_of_irrepModel

#check TopComb.KTheory.laurentRep_surjective
/-- info: 'TopComb.KTheory.laurentRep_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_surjective

#check TopComb.KTheory.exists_zpow_eq_of_bijective
/-- info: 'TopComb.KTheory.exists_zpow_eq_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_zpow_eq_of_bijective

#check TopComb.KTheory.circleRepEquiv
/-- info: 'TopComb.KTheory.circleRepEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.circleRepEquiv

#check TopComb.KTheory.circleRepEquiv_apply
/-- info: 'TopComb.KTheory.circleRepEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.circleRepEquiv_apply

#check TopComb.KTheory.exists_zpow_eq_of_finite
/-- info: 'TopComb.KTheory.exists_zpow_eq_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_zpow_eq_of_finite

#check TopComb.KTheory.laurentRep_toLaurent_eq_zero_iff
/-- info: 'TopComb.KTheory.laurentRep_toLaurent_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.laurentRep_toLaurent_eq_zero_iff

#check TopComb.KTheory.cyclicRepHom
/-- info: 'TopComb.KTheory.cyclicRepHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicRepHom

#check TopComb.KTheory.cyclicRepHom_mk
/-- info: 'TopComb.KTheory.cyclicRepHom_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicRepHom_mk

#check TopComb.KTheory.bijective_cyclicRepHom
/-- info: 'TopComb.KTheory.bijective_cyclicRepHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bijective_cyclicRepHom

#check TopComb.KTheory.cyclicRepEquiv
/-- info: 'TopComb.KTheory.cyclicRepEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicRepEquiv

#check TopComb.KTheory.cyclicRepEquiv_mk
/-- info: 'TopComb.KTheory.cyclicRepEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicRepEquiv_mk

#check TopComb.KTheory.traceHom_one_cyclicRepEquiv
/-- info: 'TopComb.KTheory.traceHom_one_cyclicRepEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.traceHom_one_cyclicRepEquiv

#check TopComb.KTheory.pointPullback_circleRepEquiv_eq_zero_iff
/-- info: 'TopComb.KTheory.pointPullback_circleRepEquiv_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_circleRepEquiv_eq_zero_iff

#check TopComb.KTheory.pointPullback_cyclicRepEquiv_eq_zero_iff
/-- info: 'TopComb.KTheory.pointPullback_cyclicRepEquiv_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pointPullback_cyclicRepEquiv_eq_zero_iff

/-! ### `TopComb.TransformationGroups.SuspensionKTheoryHomotopy` -/

#check TopComb.EquivariantVectorBundle.IsInverse.exists_retraction
/-- info: 'TopComb.EquivariantVectorBundle.IsInverse.exists_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsInverse.exists_retraction

#check TopComb.EquivariantVectorBundle.retractionAt
/-- info: 'TopComb.EquivariantVectorBundle.retractionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.retractionAt

#check TopComb.EquivariantVectorBundle.inclusionAt
/-- info: 'TopComb.EquivariantVectorBundle.inclusionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.inclusionAt

#check TopComb.EquivariantVectorBundle.retractionAt_inclusionAt
/-- info: 'TopComb.EquivariantVectorBundle.retractionAt_inclusionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.retractionAt_inclusionAt

#check TopComb.EquivariantVectorBundle.coordinates
/-- info: 'TopComb.EquivariantVectorBundle.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.coordinates

#check TopComb.EquivariantVectorBundle.projectionFamily
/-- info: 'TopComb.EquivariantVectorBundle.projectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.projectionFamily

#check TopComb.EquivariantVectorBundle.projectionFamily_apply
/-- info: 'TopComb.EquivariantVectorBundle.projectionFamily_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.projectionFamily_apply

#check TopComb.EquivariantVectorBundle.injective_retractionAt_inclusionAt
/-- info: 'TopComb.EquivariantVectorBundle.injective_retractionAt_inclusionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.injective_retractionAt_inclusionAt

#check TopComb.EquivariantVectorBundle.comparison
/-- info: 'TopComb.EquivariantVectorBundle.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.comparison

#check TopComb.EquivariantVectorBundle.fiberMap_comparison
/-- info: 'TopComb.EquivariantVectorBundle.fiberMap_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_comparison

#check TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_norm_sub_lt
/-- info: 'TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_norm_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_norm_sub_lt

#check TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy_of_retraction
/-- info: 'TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy_of_retraction

#check TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy
/-- info: 'TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy

#check TopComb.EquivariantVectorBundle.pullbackClasses_eq_of_homotopy
/-- info: 'TopComb.EquivariantVectorBundle.pullbackClasses_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullbackClasses_eq_of_homotopy

/-! ### `TopComb.TransformationGroups.SuspensionKTheorySpace` -/

#check TopComb.Suspension.representative
/-- info: 'TopComb.Suspension.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.representative

#check TopComb.Suspension.representative_zero
/-- info: 'TopComb.Suspension.representative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.representative_zero

#check TopComb.Suspension.representative_one
/-- info: 'TopComb.Suspension.representative_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.representative_one

#check TopComb.Suspension.representative_of_ne
/-- info: 'TopComb.Suspension.representative_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.representative_of_ne

#check TopComb.Suspension.apply_representative
/-- info: 'TopComb.Suspension.apply_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.apply_representative

#check TopComb.Suspension
/-- info: 'TopComb.Suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension

#check TopComb.Suspension.proj
/-- info: 'TopComb.Suspension.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.proj

#check TopComb.Suspension.proj_eq_proj_iff
/-- info: 'TopComb.Suspension.proj_eq_proj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.proj_eq_proj_iff

#check TopComb.Suspension.surjective_proj
/-- info: 'TopComb.Suspension.surjective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.surjective_proj

#check TopComb.Suspension.bot
/-- info: 'TopComb.Suspension.bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.bot

#check TopComb.Suspension.top
/-- info: 'TopComb.Suspension.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.top

#check TopComb.Suspension.mk
/-- info: 'TopComb.Suspension.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.mk

#check TopComb.Suspension.mk_zero
/-- info: 'TopComb.Suspension.mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.mk_zero

#check TopComb.Suspension.mk_one
/-- info: 'TopComb.Suspension.mk_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.mk_one

#check TopComb.Suspension.ind
/-- info: 'TopComb.Suspension.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.ind

#check TopComb.Suspension.lift
/-- info: 'TopComb.Suspension.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.lift

#check TopComb.Suspension.lift_bot
/-- info: 'TopComb.Suspension.lift_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.lift_bot

#check TopComb.Suspension.lift_top
/-- info: 'TopComb.Suspension.lift_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.lift_top

#check TopComb.Suspension.lift_mk
/-- info: 'TopComb.Suspension.lift_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.lift_mk

#check TopComb.Suspension.height
/-- info: 'TopComb.Suspension.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.height

#check TopComb.Suspension.height_bot
/-- info: 'TopComb.Suspension.height_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.height_bot

#check TopComb.Suspension.height_top
/-- info: 'TopComb.Suspension.height_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.height_top

#check TopComb.Suspension.height_mk
/-- info: 'TopComb.Suspension.height_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.height_mk

#check TopComb.Suspension.eq_bot_of_height
/-- info: 'TopComb.Suspension.eq_bot_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.eq_bot_of_height

#check TopComb.Suspension.eq_top_of_height
/-- info: 'TopComb.Suspension.eq_top_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.eq_top_of_height

#check TopComb.Suspension.continuous_proj
/-- info: 'TopComb.Suspension.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_proj

#check TopComb.Suspension.continuous_mk
/-- info: 'TopComb.Suspension.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_mk

#check TopComb.Suspension.continuous_iff
/-- info: 'TopComb.Suspension.continuous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_iff

#check TopComb.Suspension.continuous_height
/-- info: 'TopComb.Suspension.continuous_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_height

#check TopComb.Suspension.bump
/-- info: 'TopComb.Suspension.bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.bump

#check TopComb.Suspension.continuous_bump
/-- info: 'TopComb.Suspension.continuous_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_bump

#check TopComb.Suspension.continuous_prod
/-- info: 'TopComb.Suspension.continuous_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_prod

#check TopComb.Suspension.translate
/-- info: 'TopComb.Suspension.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.translate

#check TopComb.Suspension.smul_bot
/-- info: 'TopComb.Suspension.smul_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.smul_bot

#check TopComb.Suspension.smul_top
/-- info: 'TopComb.Suspension.smul_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.smul_top

#check TopComb.Suspension.smul_mk
/-- info: 'TopComb.Suspension.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.smul_mk

/-! ### `TopComb.TransformationGroups.SuspensionKTheory` -/

#check TopComb.EquivariantVectorBundle.PointFiber
/-- info: 'TopComb.EquivariantVectorBundle.PointFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.PointFiber

#check TopComb.EquivariantVectorBundle.pointFiberRep
/-- info: 'TopComb.EquivariantVectorBundle.pointFiberRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointFiberRep

#check TopComb.EquivariantVectorBundle.pointMk
/-- info: 'TopComb.EquivariantVectorBundle.pointMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointMk

#check TopComb.EquivariantVectorBundle.isEmbedding_pointMk
/-- info: 'TopComb.EquivariantVectorBundle.isEmbedding_pointMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEmbedding_pointMk

#check TopComb.EquivariantVectorBundle.pointMk_smul
/-- info: 'TopComb.EquivariantVectorBundle.pointMk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointMk_smul

#check TopComb.EquivariantVectorBundle.pointIso
/-- info: 'TopComb.EquivariantVectorBundle.pointIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointIso

#check TopComb.EquivariantVectorBundle.const_smul_eq
/-- info: 'TopComb.EquivariantVectorBundle.const_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.const_smul_eq

#check TopComb.EquivariantVectorBundle.trivialPullbackIso
/-- info: 'TopComb.EquivariantVectorBundle.trivialPullbackIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialPullbackIso

#check TopComb.EquivariantVectorBundle.trivialHomAt
/-- info: 'TopComb.EquivariantVectorBundle.trivialHomAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomAt

#check TopComb.EquivariantVectorBundle.trivialHomAt_eq
/-- info: 'TopComb.EquivariantVectorBundle.trivialHomAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomAt_eq

#check TopComb.EquivariantVectorBundle.continuous_trivialHomAt
/-- info: 'TopComb.EquivariantVectorBundle.continuous_trivialHomAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_trivialHomAt

#check TopComb.EquivariantVectorBundle.trivialHomAt_smul
/-- info: 'TopComb.EquivariantVectorBundle.trivialHomAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomAt_smul

#check TopComb.EquivariantVectorBundle.trivialHomAt_inv_hom
/-- info: 'TopComb.EquivariantVectorBundle.trivialHomAt_inv_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomAt_inv_hom

#check TopComb.EquivariantVectorBundle.trivialHomAt_hom_inv
/-- info: 'TopComb.EquivariantVectorBundle.trivialHomAt_hom_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomAt_hom_inv

#check TopComb.EquivariantVectorBundle.clutchRoot
/-- info: 'TopComb.EquivariantVectorBundle.clutchRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchRoot

#check TopComb.EquivariantVectorBundle.clutchRoot_mul_self
/-- info: 'TopComb.EquivariantVectorBundle.clutchRoot_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchRoot_mul_self

#check TopComb.EquivariantVectorBundle.clutchRoot_zero
/-- info: 'TopComb.EquivariantVectorBundle.clutchRoot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchRoot_zero

#check TopComb.EquivariantVectorBundle.clutchRoot_one
/-- info: 'TopComb.EquivariantVectorBundle.clutchRoot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchRoot_one

#check TopComb.EquivariantVectorBundle.continuous_clutchRoot
/-- info: 'TopComb.EquivariantVectorBundle.continuous_clutchRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_clutchRoot

#check TopComb.EquivariantVectorBundle.clutchLinear
/-- info: 'TopComb.EquivariantVectorBundle.clutchLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchLinear

#check TopComb.EquivariantVectorBundle.clutchLinear_apply
/-- info: 'TopComb.EquivariantVectorBundle.clutchLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchLinear_apply

#check TopComb.EquivariantVectorBundle.clutchLinear_clutchLinear
/-- info: 'TopComb.EquivariantVectorBundle.clutchLinear_clutchLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchLinear_clutchLinear

#check TopComb.EquivariantVectorBundle.clutchFamily
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily

#check TopComb.EquivariantVectorBundle.clutchFamily_bot
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily_bot

#check TopComb.EquivariantVectorBundle.clutchFamily_top
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily_top

#check TopComb.EquivariantVectorBundle.clutchFamily_mk
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily_mk

#check TopComb.EquivariantVectorBundle.clutchFamily_clutchFamily
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily_clutchFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily_clutchFamily

#check TopComb.EquivariantVectorBundle.clutchFamily_smul
/-- info: 'TopComb.EquivariantVectorBundle.clutchFamily_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchFamily_smul

#check TopComb.EquivariantVectorBundle.continuous_clutchFamily
/-- info: 'TopComb.EquivariantVectorBundle.continuous_clutchFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_clutchFamily

#check TopComb.EquivariantVectorBundle.clutchIdempotent
/-- info: 'TopComb.EquivariantVectorBundle.clutchIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchIdempotent

#check TopComb.EquivariantVectorBundle.fiberMap_clutchIdempotent
/-- info: 'TopComb.EquivariantVectorBundle.fiberMap_clutchIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_clutchIdempotent

#check TopComb.EquivariantVectorBundle.clutchIdempotent_comp_self
/-- info: 'TopComb.EquivariantVectorBundle.clutchIdempotent_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchIdempotent_comp_self

#check TopComb.EquivariantVectorBundle.clutchBundle
/-- info: 'TopComb.EquivariantVectorBundle.clutchBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchBundle

#check TopComb.EquivariantVectorBundle.clutchBundleFixedIso
/-- info: 'TopComb.EquivariantVectorBundle.clutchBundleFixedIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.clutchBundleFixedIso

#check TopComb.EquivariantVectorBundle.nonempty_clutchBundleBotIso
/-- info: 'TopComb.EquivariantVectorBundle.nonempty_clutchBundleBotIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.nonempty_clutchBundleBotIso

#check TopComb.EquivariantVectorBundle.nonempty_clutchBundleTopIso
/-- info: 'TopComb.EquivariantVectorBundle.nonempty_clutchBundleTopIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.nonempty_clutchBundleTopIso

#check TopComb.EquivariantVectorBundle.pointPullback
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback

#check TopComb.EquivariantVectorBundle.fixedPointPullback
/-- info: 'TopComb.EquivariantVectorBundle.fixedPointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedPointPullback

#check TopComb.EquivariantVectorBundle.fixedPointPullback_of
/-- info: 'TopComb.EquivariantVectorBundle.fixedPointPullback_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedPointPullback_of

#check TopComb.EquivariantVectorBundle.pointPullback_of
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback_of

#check TopComb.EquivariantVectorBundle.fixedPointPullback_pointPullback
/-- info: 'TopComb.EquivariantVectorBundle.fixedPointPullback_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fixedPointPullback_pointPullback

#check TopComb.EquivariantVectorBundle.pointPullback_fixedPointPullback
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback_fixedPointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback_fixedPointPullback

#check TopComb.EquivariantVectorBundle.suspensionBeta
/-- info: 'TopComb.EquivariantVectorBundle.suspensionBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.suspensionBeta

#check TopComb.EquivariantVectorBundle.suspensionBeta_apply
/-- info: 'TopComb.EquivariantVectorBundle.suspensionBeta_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.suspensionBeta_apply

#check TopComb.EquivariantVectorBundle.suspensionBeta_pointPullback
/-- info: 'TopComb.EquivariantVectorBundle.suspensionBeta_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.suspensionBeta_pointPullback

#check TopComb.EquivariantVectorBundle.pointPullback_suspensionBeta
/-- info: 'TopComb.EquivariantVectorBundle.pointPullback_suspensionBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointPullback_suspensionBeta

#check TopComb.EquivariantVectorBundle.exact_suspensionBeta_pointPullback
/-- info: 'TopComb.EquivariantVectorBundle.exact_suspensionBeta_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exact_suspensionBeta_pointPullback
