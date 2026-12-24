module

import TopComb.CechBorel.InvolutionExamples.SkewInvolutions
import TopComb.CechBorel.InvolutionExamples.TwoSpheres
import TopComb.CechBorel.InvolutionExamples.QuaternionFrames
import TopComb.CechBorel.InvolutionExamples.TangentSpheres
import TopComb.CechBorel.InvolutionExamples.FourSphere
import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryInverse
import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryCohomology

/-! # Axiom audit of the library: examples of involutions on products of spheres

Prints the statements on the examples of smooth involutions on `Sⁿ × Sᵐ` and on the involution
`A ↦ A⁻¹` of `SU(3)` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.8,
pp. 413-415) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionExamples.lean`. -/

#check TopComb.SkewInvolution
/-- info: 'TopComb.SkewInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkewInvolution

#check TopComb.SkewInvolution.congr
/-- info: 'TopComb.SkewInvolution.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkewInvolution.congr

#check TopComb.SkewInvolution.contMDiff_toMap
/-- info: 'TopComb.SkewInvolution.contMDiff_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkewInvolution.contMDiff_toMap

#check TopComb.SkewInvolution.involutive_toMap
/-- info: 'TopComb.SkewInvolution.involutive_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkewInvolution.involutive_toMap

#check TopComb.SkewInvolution.toMap
/-- info: 'TopComb.SkewInvolution.toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkewInvolution.toMap

#check TopComb.homeomorphRangeEq
/-- info: 'TopComb.homeomorphRangeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphRangeEq

#check TopComb.initialIncl
/-- info: 'TopComb.initialIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.initialIncl

#check TopComb.quotientHomeomorphRangeEq
/-- info: 'TopComb.quotientHomeomorphRangeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientHomeomorphRangeEq

#check TopComb.signIsometry
/-- info: 'TopComb.signIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signIsometry

#check TopComb.exists_twoSpheresInvolution
/-- info: 'TopComb.exists_twoSpheresInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twoSpheresInvolution

#check TopComb.fixedTwoSpheresHomeomorph
/-- info: 'TopComb.fixedTwoSpheresHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTwoSpheresHomeomorph

#check TopComb.eq_or_eq_neg_of_conj_eq
/-- info: 'TopComb.eq_or_eq_neg_of_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_neg_of_conj_eq

#check TopComb.exists_conj_i_eq
/-- info: 'TopComb.exists_conj_i_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conj_i_eq

#check TopComb.exists_conj_i_j_eq
/-- info: 'TopComb.exists_conj_i_j_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conj_i_j_eq

#check TopComb.imQuat
/-- info: 'TopComb.imQuat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imQuat

#check TopComb.mul_i_eq_iff
/-- info: 'TopComb.mul_i_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_i_eq_iff

#check TopComb.fixedTangentHomeomorph
/-- info: 'TopComb.fixedTangentHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTangentHomeomorph

#check TopComb.tangentInvolution_toMap_eq_self_iff
/-- info: 'TopComb.tangentInvolution_toMap_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentInvolution_toMap_eq_self_iff

#check TopComb.fixedFourSphereHomeomorph
/-- info: 'TopComb.fixedFourSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedFourSphereHomeomorph

#check TopComb.exists_fourSphereInvolution
/-- info: 'TopComb.exists_fourSphereInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fourSphereInvolution

#check TopComb.exists_lineReflection_eq
/-- info: 'TopComb.exists_lineReflection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lineReflection_eq

#check TopComb.fixedInverseHomeomorph
/-- info: 'TopComb.fixedInverseHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedInverseHomeomorph

#check TopComb.lineReflection
/-- info: 'TopComb.lineReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineReflection

#check TopComb.lineReflection_eq_iff
/-- info: 'TopComb.lineReflection_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineReflection_eq_iff

#check TopComb.Cech.cohomology_of_quaternion_action
/-- info: 'TopComb.Cech.cohomology_of_quaternion_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomology_of_quaternion_action

#check TopComb.Cech.isCohomologySphereProduct_specialUnitaryGroup_three
/-- info: 'TopComb.Cech.isCohomologySphereProduct_specialUnitaryGroup_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologySphereProduct_specialUnitaryGroup_three

#check TopComb.Cech.isOddSphereProduct_specialUnitaryGroup_three
/-- info: 'TopComb.Cech.isOddSphereProduct_specialUnitaryGroup_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOddSphereProduct_specialUnitaryGroup_three

#check TopComb.blockOrbitHomeomorph
/-- info: 'TopComb.blockOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockOrbitHomeomorph

#check TopComb.specialUnitaryBlock
/-- info: 'TopComb.specialUnitaryBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialUnitaryBlock

#check TopComb.Cech.nonempty_cohomology_sphere_top
/-- info: 'TopComb.Cech.nonempty_cohomology_sphere_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_cohomology_sphere_top

#check TopComb.Cech.cohomology_orbit_five
/-- info: 'TopComb.Cech.cohomology_orbit_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomology_orbit_five

#check TopComb.Cech.exists_ringCup_ne_zero_of_quaternion_action
/-- info: 'TopComb.Cech.exists_ringCup_ne_zero_of_quaternion_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ringCup_ne_zero_of_quaternion_action
