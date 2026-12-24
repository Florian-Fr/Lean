module

import TopComb.TransformationGroups.SigmaHomology.ComplementaryArc
import TopComb.TransformationGroups.SigmaHomology.DoubleCylinder
import TopComb.TransformationGroups.SigmaHomology.Homology
import TopComb.TransformationGroups.SigmaHomology.Integral
import TopComb.TransformationGroups.SigmaHomology.IntervalSelfEquivalences
import TopComb.TransformationGroups.SigmaHomology.IntervalUniqueness
import TopComb.TransformationGroups.SigmaHomology.KnotManifoldHomology
import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology
import TopComb.TransformationGroups.SigmaHomology.NonOrthogonal
import TopComb.TransformationGroups.SigmaHomology.SphereProducts
import TopComb.TransformationGroups.SigmaHomology.Theta
import TopComb.TransformationGroups.SigmaHomology.TorusMap

/-! # Axiom audit of the library: the homology of the spaces `Σ_k^{2n-1}`

Prints the statements of `TopComb/TransformationGroups/SigmaHomology/` on the spaces `Σ_k^{2n-1}` of
Section I.7 of Bredon's *Introduction to Compact Transformation Groups* and on the complements to
Theorems V.2.1 and V.11.5 and Example V.7.4, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SigmaHomology.lean`. -/

/-! ## `TopComb/TransformationGroups/SigmaHomology/Integral.lean` -/

#check TopComb.IntegralHomology.fromBiprod_apply
/-- info: 'TopComb.IntegralHomology.fromBiprod_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.fromBiprod_apply

#check TopComb.IntegralHomology.push_const
/-- info: 'TopComb.IntegralHomology.push_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_const

#check TopComb.IntegralHomology.push_eq_push_iff_of_cover
/-- info: 'TopComb.IntegralHomology.push_eq_push_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_eq_push_iff_of_cover

#check TopComb.IntegralHomology.exists_connecting
/-- info: 'TopComb.IntegralHomology.exists_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.exists_connecting

#check TopComb.IntegralHomology.equivOfHomotopyEquiv_apply
/-- info: 'TopComb.IntegralHomology.equivOfHomotopyEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.equivOfHomotopyEquiv_apply

#check TopComb.IntegralHomology.push_congr_of_homotopic
/-- info: 'TopComb.IntegralHomology.push_congr_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_congr_of_homotopic

#check TopComb.IntegralHomology.exists_connecting_of_cover
/-- info: 'TopComb.IntegralHomology.exists_connecting_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.exists_connecting_of_cover

#check TopComb.IntegralHomology.push_prod_add
/-- info: 'TopComb.IntegralHomology.push_prod_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_prod_add

#check TopComb.IntegralHomology.push_comp
/-- info: 'TopComb.IntegralHomology.push_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_comp

#check TopComb.IntegralHomology.push_id
/-- info: 'TopComb.IntegralHomology.push_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_id

#check TopComb.IntegralHomology.push_eq_smul_of_reduced
/-- info: 'TopComb.IntegralHomology.push_eq_smul_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_eq_smul_of_reduced

#check TopComb.IntegralHomology.toBiprod_apply_eq_zero_iff
/-- info: 'TopComb.IntegralHomology.toBiprod_apply_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.toBiprod_apply_eq_zero_iff

#check TopComb.IntegralHomology.nonempty_addEquiv_int_of_finrank
/-- info: 'TopComb.IntegralHomology.nonempty_addEquiv_int_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.nonempty_addEquiv_int_of_finrank

#check TopComb.IntegralHomology.push_eq_push_iff
/-- info: 'TopComb.IntegralHomology.push_eq_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.push_eq_push_iff

#check TopComb.IntegralHomology.nonempty_addEquiv_zero
/-- info: 'TopComb.IntegralHomology.nonempty_addEquiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.nonempty_addEquiv_zero

#check TopComb.IntegralHomology.exists_biprod_mk
/-- info: 'TopComb.IntegralHomology.exists_biprod_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.exists_biprod_mk

#check TopComb.IntegralHomology.biprod_total_apply
/-- info: 'TopComb.IntegralHomology.biprod_total_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.biprod_total_apply

#check TopComb.IntegralHomology.exists_addEquiv_zero
/-- info: 'TopComb.IntegralHomology.exists_addEquiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.exists_addEquiv_zero

#check TopComb.IntegralHomology.bijective_push_zero
/-- info: 'TopComb.IntegralHomology.bijective_push_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralHomology.bijective_push_zero

/-! ## `TopComb/TransformationGroups/SigmaHomology/SphereProducts.lean` -/

#check TopComb.SigmaTorus.nonempty_addEquiv_int
/-- info: 'TopComb.SigmaTorus.nonempty_addEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.nonempty_addEquiv_int

#check TopComb.UnitSph.nonempty_addEquiv_int
/-- info: 'TopComb.UnitSph.nonempty_addEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.nonempty_addEquiv_int

#check TopComb.UnitSph.pathConnectedSpace
/-- info: 'TopComb.UnitSph.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.pathConnectedSpace

#check TopComb.UnitSph.isZero_singH
/-- info: 'TopComb.UnitSph.isZero_singH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.isZero_singH

#check TopComb.UnitSph.subsingleton_homology
/-- info: 'TopComb.UnitSph.subsingleton_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.subsingleton_homology

#check TopComb.UnitSph.nonempty_linearEquiv_int
/-- info: 'TopComb.UnitSph.nonempty_linearEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.nonempty_linearEquiv_int

#check TopComb.UnitSph.free_finite_prod
/-- info: 'TopComb.UnitSph.free_finite_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.free_finite_prod

#check TopComb.UnitSph.free_finite
/-- info: 'TopComb.UnitSph.free_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.free_finite

#check TopComb.SigmaTorus.subsingleton_homology
/-- info: 'TopComb.SigmaTorus.subsingleton_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.subsingleton_homology

#check TopComb.SigmaTorus.pathConnectedSpace
/-- info: 'TopComb.SigmaTorus.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.pathConnectedSpace

/-! ## `TopComb/TransformationGroups/SigmaHomology/TorusMap.lean` -/

#check TopComb.UnitSph.norm_coe
/-- info: 'TopComb.UnitSph.norm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.norm_coe

#check TopComb.SigmaTorus.coe_sndMap
/-- info: 'TopComb.SigmaTorus.coe_sndMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.coe_sndMap

#check TopComb.reflection_eq_sigmaTheta
/-- info: 'TopComb.reflection_eq_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflection_eq_sigmaTheta

#check TopComb.push_sigmaPhi_inrSphere
/-- info: 'TopComb.push_sigmaPhi_inrSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhi_inrSphere

#check TopComb.push_sndMap_sigmaPhi
/-- info: 'TopComb.push_sndMap_sigmaPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sndMap_sigmaPhi

#check TopComb.push_sigmaPhiMap_zero
/-- info: 'TopComb.push_sigmaPhiMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhiMap_zero

#check TopComb.SigmaTorus.map_eq_add
/-- info: 'TopComb.SigmaTorus.map_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.map_eq_add

#check TopComb.SigmaTorus.coe_fstMap
/-- info: 'TopComb.SigmaTorus.coe_fstMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.coe_fstMap

#check TopComb.map_sigmaTheta_left
/-- info: 'TopComb.map_sigmaTheta_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_sigmaTheta_left

#check TopComb.SigmaTorus.map_sndMap_inlSphere
/-- info: 'TopComb.SigmaTorus.map_sndMap_inlSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.map_sndMap_inlSphere

#check TopComb.SigmaTorus.homology_ext
/-- info: 'TopComb.SigmaTorus.homology_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.homology_ext

#check TopComb.push_sigmaPhi_zpow_of_odd
/-- info: 'TopComb.push_sigmaPhi_zpow_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhi_zpow_of_odd

#check TopComb.SigmaTorus.inlSphere_fst
/-- info: 'TopComb.SigmaTorus.inlSphere_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.inlSphere_fst

#check TopComb.SigmaTorus.map_sndMap_inrSphere
/-- info: 'TopComb.SigmaTorus.map_sndMap_inrSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.map_sndMap_inrSphere

#check TopComb.push_sigmaPhi_inlSphere
/-- info: 'TopComb.push_sigmaPhi_inlSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhi_inlSphere

#check TopComb.push_sigmaPhi_zpow_of_even
/-- info: 'TopComb.push_sigmaPhi_zpow_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhi_zpow_of_even

#check TopComb.SigmaTorus.inrSphere_fst
/-- info: 'TopComb.SigmaTorus.inrSphere_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.inrSphere_fst

#check TopComb.UnitSph.isConnBelow
/-- info: 'TopComb.UnitSph.isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.isConnBelow

#check TopComb.SigmaTorus.map_fstMap_inrSphere
/-- info: 'TopComb.SigmaTorus.map_fstMap_inrSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.map_fstMap_inrSphere

#check TopComb.coe_sigmaThetaMap
/-- info: 'TopComb.coe_sigmaThetaMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sigmaThetaMap

#check TopComb.SigmaTorus.inlSphere_snd
/-- info: 'TopComb.SigmaTorus.inlSphere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.inlSphere_snd

#check TopComb.push_sigmaPhiMap_add
/-- info: 'TopComb.push_sigmaPhiMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_sigmaPhiMap_add

#check TopComb.map_sigmaTheta_right
/-- info: 'TopComb.map_sigmaTheta_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_sigmaTheta_right

#check TopComb.SigmaTorus.homologyEquiv
/-- info: 'TopComb.SigmaTorus.homologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.homologyEquiv

#check TopComb.SigmaTorus.map_fstMap_inlSphere
/-- info: 'TopComb.SigmaTorus.map_fstMap_inlSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.map_fstMap_inlSphere

#check TopComb.SigmaTorus.inrSphere_snd
/-- info: 'TopComb.SigmaTorus.inrSphere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.inrSphere_snd

#check TopComb.push_fstMap_sigmaPhi
/-- info: 'TopComb.push_fstMap_sigmaPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_fstMap_sigmaPhi

/-! ## `TopComb/TransformationGroups/SigmaHomology/DoubleCylinder.lean` -/

#check TopComb.CylinderPresentation.surjective_right
/-- info: 'TopComb.CylinderPresentation.surjective_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.surjective_right

#check TopComb.CylinderPresentation.ofMiddle_apply
/-- info: 'TopComb.CylinderPresentation.ofMiddle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.ofMiddle_apply

#check TopComb.CylinderPresentation.surjective_left
/-- info: 'TopComb.CylinderPresentation.surjective_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.surjective_left

#check TopComb.CylinderPresentation.isOpen_upper
/-- info: 'TopComb.CylinderPresentation.isOpen_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isOpen_upper

#check TopComb.CylinderPresentation.isQuotientMap_prod
/-- info: 'TopComb.CylinderPresentation.isQuotientMap_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isQuotientMap_prod

#check TopComb.CylinderPresentation.squeeze_zero
/-- info: 'TopComb.CylinderPresentation.squeeze_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.squeeze_zero

#check TopComb.CylinderPresentation.deform_proj
/-- info: 'TopComb.CylinderPresentation.deform_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.deform_proj

#check TopComb.CylinderPresentation.snd_eq
/-- info: 'TopComb.CylinderPresentation.snd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.snd_eq

#check TopComb.CylinderPresentation.squeeze_one
/-- info: 'TopComb.CylinderPresentation.squeeze_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.squeeze_one

#check TopComb.CylinderPresentation.zero_squeeze
/-- info: 'TopComb.CylinderPresentation.zero_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.zero_squeeze

#check TopComb.CylinderPresentation.squeeze_lt
/-- info: 'TopComb.CylinderPresentation.squeeze_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.squeeze_lt

#check TopComb.CylinderPresentation.one_iff
/-- info: 'TopComb.CylinderPresentation.one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.one_iff

#check TopComb.CylinderPresentation.isQuotientMap_left
/-- info: 'TopComb.CylinderPresentation.isQuotientMap_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isQuotientMap_left

#check TopComb.CylinderPresentation.exists_connecting
/-- info: 'TopComb.CylinderPresentation.exists_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.exists_connecting

#check TopComb.CylinderPresentation.proj_half_mem
/-- info: 'TopComb.CylinderPresentation.proj_half_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.proj_half_mem

#check TopComb.CylinderPresentation.height_symm
/-- info: 'TopComb.CylinderPresentation.height_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.height_symm

#check TopComb.CylinderPresentation.isOpen_lower
/-- info: 'TopComb.CylinderPresentation.isOpen_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isOpen_lower

#check TopComb.CylinderPresentation.one_squeeze
/-- info: 'TopComb.CylinderPresentation.one_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.one_squeeze

#check TopComb.CylinderPresentation.homotopic_lower
/-- info: 'TopComb.CylinderPresentation.homotopic_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.homotopic_lower

#check TopComb.CylinderPresentation.end₁_apply
/-- info: 'TopComb.CylinderPresentation.end₁_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.end₁_apply

#check TopComb.CylinderPresentation.ofLower_apply
/-- info: 'TopComb.CylinderPresentation.ofLower_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.ofLower_apply

#check TopComb.CylinderPresentation.isConnBelow
/-- info: 'TopComb.CylinderPresentation.isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isConnBelow

#check TopComb.CylinderPresentation.push_end₀_eq_push_end₁_iff
/-- info: 'TopComb.CylinderPresentation.push_end₀_eq_push_end₁_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.push_end₀_eq_push_end₁_iff

#check TopComb.CylinderPresentation.homotopic_upper
/-- info: 'TopComb.CylinderPresentation.homotopic_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.homotopic_upper

#check Topology.IsQuotientMap.lift_map_apply
/-- info: 'Topology.IsQuotientMap.lift_map_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Topology.IsQuotientMap.lift_map_apply

#check TopComb.CylinderPresentation.proj_mem_middle
/-- info: 'TopComb.CylinderPresentation.proj_mem_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.proj_mem_middle

#check TopComb.CylinderPresentation.zero_iff
/-- info: 'TopComb.CylinderPresentation.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.zero_iff

#check TopComb.CylinderPresentation.symm_proj
/-- info: 'TopComb.CylinderPresentation.symm_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.symm_proj

#check TopComb.CylinderPresentation.isQuotientMap
/-- info: 'TopComb.CylinderPresentation.isQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isQuotientMap

#check TopComb.CylinderPresentation.end₀_apply
/-- info: 'TopComb.CylinderPresentation.end₀_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.end₀_apply

#check TopComb.CylinderPresentation.simplyConnectedSpace
/-- info: 'TopComb.CylinderPresentation.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.simplyConnectedSpace

#check TopComb.CylinderPresentation.continuous_squeeze
/-- info: 'TopComb.CylinderPresentation.continuous_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.continuous_squeeze

#check TopComb.CylinderPresentation.symm_lower
/-- info: 'TopComb.CylinderPresentation.symm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.symm_lower

#check TopComb.CylinderPresentation.lower_union_upper
/-- info: 'TopComb.CylinderPresentation.lower_union_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.lower_union_upper

#check TopComb.CylinderPresentation.surjective
/-- info: 'TopComb.CylinderPresentation.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.surjective

#check TopComb.CylinderPresentation.isQuotientMap_restrict
/-- info: 'TopComb.CylinderPresentation.isQuotientMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.isQuotientMap_restrict

#check TopComb.CylinderPresentation.height_proj
/-- info: 'TopComb.CylinderPresentation.height_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.height_proj

#check TopComb.CylinderPresentation.end₀_mem
/-- info: 'TopComb.CylinderPresentation.end₀_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.end₀_mem

#check TopComb.CylinderPresentation.fst_eq
/-- info: 'TopComb.CylinderPresentation.fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPresentation.fst_eq

/-! ## `TopComb/TransformationGroups/SigmaHomology/Homology.lean` -/

#check TopComb.SigmaSpace.level_cylinderMap
/-- info: 'TopComb.SigmaSpace.level_cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.level_cylinderMap

#check TopComb.SigmaTorus.exists_shrink
/-- info: 'TopComb.SigmaTorus.exists_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.exists_shrink

#check TopComb.SigmaTorus.shrink_injective
/-- info: 'TopComb.SigmaTorus.shrink_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.shrink_injective

#check TopComb.SigmaSpace.cylinderMap_of_le
/-- info: 'TopComb.SigmaSpace.cylinderMap_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.cylinderMap_of_le

#check TopComb.SigmaSpace.nonempty_addEquiv_int_zero
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_int_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_int_zero

#check TopComb.SigmaSpace.exists_push_right
/-- info: 'TopComb.SigmaSpace.exists_push_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.exists_push_right

#check TopComb.SigmaSpace.subsingleton_homology_of_odd
/-- info: 'TopComb.SigmaSpace.subsingleton_homology_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.subsingleton_homology_of_odd

#check TopComb.SigmaSpace.radius_of_ge
/-- info: 'TopComb.SigmaSpace.radius_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.radius_of_ge

#check TopComb.SigmaTorus.shrink_zero_eq_iff
/-- info: 'TopComb.SigmaTorus.shrink_zero_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.shrink_zero_eq_iff

#check TopComb.SigmaTorus.norm_shrink_snd
/-- info: 'TopComb.SigmaTorus.norm_shrink_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.norm_shrink_snd

#check TopComb.SigmaTorus.shrink_one
/-- info: 'TopComb.SigmaTorus.shrink_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.shrink_one

#check TopComb.SigmaSpace.nonempty_addEquiv_zmod_coeff
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_zmod_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_zmod_coeff

#check TopComb.SigmaSpace.radius_symm
/-- info: 'TopComb.SigmaSpace.radius_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.radius_symm

#check TopComb.SigmaSpace.subsingleton_homology_of_coeff_ne
/-- info: 'TopComb.SigmaSpace.subsingleton_homology_of_coeff_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.subsingleton_homology_of_coeff_ne

#check TopComb.SigmaSpace.pathConnectedSpace
/-- info: 'TopComb.SigmaSpace.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.pathConnectedSpace

#check TopComb.SigmaSpace.nonempty_addEquiv_zmod
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_zmod

#check TopComb.SigmaSpace.nonempty_addEquiv_int
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_int

#check TopComb.SigmaSpace.radius_of_le
/-- info: 'TopComb.SigmaSpace.radius_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.radius_of_le

#check TopComb.SigmaTorus.shrink_notMem
/-- info: 'TopComb.SigmaTorus.shrink_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.shrink_notMem

#check TopComb.SigmaSpace.simplyConnectedSpace
/-- info: 'TopComb.SigmaSpace.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.simplyConnectedSpace

#check TopComb.SigmaSpace.continuous_radius
/-- info: 'TopComb.SigmaSpace.continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_radius

#check TopComb.instCompactSpaceSigmaTorus
/-- info: 'TopComb.instCompactSpaceSigmaTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instCompactSpaceSigmaTorus

#check TopComb.SigmaSpace.cylinderMap_of_ge
/-- info: 'TopComb.SigmaSpace.cylinderMap_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.cylinderMap_of_ge

#check TopComb.SigmaSpace.exists_injective_connecting
/-- info: 'TopComb.SigmaSpace.exists_injective_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.exists_injective_connecting

#check TopComb.SigmaSpace.subsingleton_homology_self
/-- info: 'TopComb.SigmaSpace.subsingleton_homology_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.subsingleton_homology_self

#check TopComb.SigmaSpace.nonempty_addEquiv_int_of_coeff_eq
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_int_of_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_int_of_coeff_eq

#check TopComb.SigmaSpace.subsingleton_homology
/-- info: 'TopComb.SigmaSpace.subsingleton_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.subsingleton_homology

#check TopComb.SigmaTorus.continuous_shrink
/-- info: 'TopComb.SigmaTorus.continuous_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.continuous_shrink

#check TopComb.SigmaSpace.nonempty_addEquiv_int_top
/-- info: 'TopComb.SigmaSpace.nonempty_addEquiv_int_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_addEquiv_int_top

#check AddMonoidHom.nonempty_addEquiv_zmod
/-- info: 'AddMonoidHom.nonempty_addEquiv_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AddMonoidHom.nonempty_addEquiv_zmod

#check TopComb.SigmaSpace.isConnBelow
/-- info: 'TopComb.SigmaSpace.isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isConnBelow

/-! ## `TopComb/TransformationGroups/SigmaHomology/NonOrthogonal.lean` -/

#check TopComb.SigmaSpace.orbit_special_eq
/-- info: 'TopComb.SigmaSpace.orbit_special_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.orbit_special_eq

#check TopComb.specialStabilizer_antitone
/-- info: 'TopComb.specialStabilizer_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialStabilizer_antitone

#check TopComb.UnitSph.subsingleton_or_nonempty_addEquiv
/-- info: 'TopComb.UnitSph.subsingleton_or_nonempty_addEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.subsingleton_or_nonempty_addEquiv

#check TopComb.UnitSph.subsingleton_homology_of_ne
/-- info: 'TopComb.UnitSph.subsingleton_homology_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSph.subsingleton_homology_of_ne

#check TopComb.not_isOrthogonalSphere_specialStabilizer
/-- info: 'TopComb.not_isOrthogonalSphere_specialStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isOrthogonalSphere_specialStabilizer

#check TopComb.det_coordReflection
/-- info: 'TopComb.det_coordReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_coordReflection

#check TopComb.coordReflection_smul_apply
/-- info: 'TopComb.coordReflection_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordReflection_smul_apply

#check TopComb.isOrthogonalSphere_sigmaSpace_iff
/-- info: 'TopComb.isOrthogonalSphere_sigmaSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrthogonalSphere_sigmaSpace_iff

#check TopComb.not_isOrthogonalSphere_orthogonalStabilizer
/-- info: 'TopComb.not_isOrthogonalSphere_orthogonalStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isOrthogonalSphere_orthogonalStabilizer

#check TopComb.forall_specialStabilizer_smul_eq_iff
/-- info: 'TopComb.forall_specialStabilizer_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_specialStabilizer_smul_eq_iff

#check TopComb.IsOrthogonalSphere.exists_fixedPoints_homeomorph
/-- info: 'TopComb.IsOrthogonalSphere.exists_fixedPoints_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalSphere.exists_fixedPoints_homeomorph

#check TopComb.mem_specialStabilizer
/-- info: 'TopComb.mem_specialStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_specialStabilizer

#check TopComb.not_isOrthogonalSphere_sigmaSpace
/-- info: 'TopComb.not_isOrthogonalSphere_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isOrthogonalSphere_sigmaSpace

#check TopComb.SigmaPiece.exists_det_neg_one_smul_eq
/-- info: 'TopComb.SigmaPiece.exists_det_neg_one_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.exists_det_neg_one_smul_eq

#check TopComb.SigmaSpace.isEmpty_homeomorph_unitSph
/-- info: 'TopComb.SigmaSpace.isEmpty_homeomorph_unitSph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isEmpty_homeomorph_unitSph

#check TopComb.isOrthogonalSphere_sigmaSpace_one
/-- info: 'TopComb.isOrthogonalSphere_sigmaSpace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrthogonalSphere_sigmaSpace_one

#check TopComb.nonempty_homeomorph_unitSph
/-- info: 'TopComb.nonempty_homeomorph_unitSph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_unitSph

/-! ## `TopComb/TransformationGroups/SigmaHomology/Theta.lean` -/

#check TopComb.SigmaSpace.continuous_circleMk
/-- info: 'TopComb.SigmaSpace.continuous_circleMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_circleMk

#check TopComb.SigmaSpace.nonempty_homeomorph_two_circles
/-- info: 'TopComb.SigmaSpace.nonempty_homeomorph_two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_homeomorph_two_circles

#check TopComb.sigmaPhi_one_sq
/-- info: 'TopComb.sigmaPhi_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_one_sq

#check TopComb.SigmaSpace.norm_sq_dim_one
/-- info: 'TopComb.SigmaSpace.norm_sq_dim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.norm_sq_dim_one

#check TopComb.SigmaSpace.continuous_lineVec
/-- info: 'TopComb.SigmaSpace.continuous_lineVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_lineVec

#check TopComb.SigmaSpace.nonempty_homeomorph_of_zpow_eq
/-- info: 'TopComb.SigmaSpace.nonempty_homeomorph_of_zpow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_homeomorph_of_zpow_eq

#check TopComb.equivariant_theta_iff
/-- info: 'TopComb.equivariant_theta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariant_theta_iff

#check TopComb.continuous_orthogonalGroup_of_forall_smul
/-- info: 'TopComb.continuous_orthogonalGroup_of_forall_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalGroup_of_forall_smul

#check TopComb.sigmaTheta_cases_distinct
/-- info: 'TopComb.sigmaTheta_cases_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTheta_cases_distinct

#check TopComb.exists_smul_eq_neg_sigmaTheta
/-- info: 'TopComb.exists_smul_eq_neg_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_neg_sigmaTheta

#check TopComb.smul_eq_add_smul
/-- info: 'TopComb.smul_eq_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_add_smul

#check TopComb.continuous_sigmaThetaOrthogonal
/-- info: 'TopComb.continuous_sigmaThetaOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sigmaThetaOrthogonal

#check TopComb.SigmaSpace.re_sq_add_im_sq
/-- info: 'TopComb.SigmaSpace.re_sq_add_im_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.re_sq_add_im_sq

#check TopComb.cases_of_commute_stabilizer
/-- info: 'TopComb.cases_of_commute_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cases_of_commute_stabilizer

#check TopComb.sigmaTheta_of_dim_one
/-- info: 'TopComb.sigmaTheta_of_dim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTheta_of_dim_one

#check TopComb.SigmaSpace.nonempty_homeomorph_circle
/-- info: 'TopComb.SigmaSpace.nonempty_homeomorph_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_homeomorph_circle

#check TopComb.exists_smul_eq_of_norm_eq_one
/-- info: 'TopComb.exists_smul_eq_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_norm_eq_one

#check TopComb.SigmaSpace.lineVec_apply
/-- info: 'TopComb.SigmaSpace.lineVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.lineVec_apply

#check TopComb.eigen_of_commute_stabilizer
/-- info: 'TopComb.eigen_of_commute_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eigen_of_commute_stabilizer

#check TopComb.sigmaThetaOrthogonal_smul
/-- info: 'TopComb.sigmaThetaOrthogonal_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaThetaOrthogonal_smul

/-! ## `TopComb/TransformationGroups/SigmaHomology/ManifoldHomology.lean` -/

#check TopComb.Cech.IsModCohomologySphere.subsingleton_of_ne
/-- info: 'TopComb.Cech.IsModCohomologySphere.subsingleton_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.subsingleton_of_ne

#check TopComb.IsLinearSlice.exists_isLocallyEuclideanAt
/-- info: 'TopComb.IsLinearSlice.exists_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSlice.exists_isLocallyEuclideanAt

#check TopComb.finite_and_odd_of_two
/-- info: 'TopComb.finite_and_odd_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_and_odd_of_two

#check TopComb.Cech.finite_and_odd_cohomology
/-- info: 'TopComb.Cech.finite_and_odd_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_and_odd_cohomology

#check TopComb.Cech.nonempty_intCohomology_zero_equiv
/-- info: 'TopComb.Cech.nonempty_intCohomology_zero_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_intCohomology_zero_equiv

#check TopComb.subsingleton_integralHomology_of_lt
/-- info: 'TopComb.subsingleton_integralHomology_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_integralHomology_of_lt

#check TopComb.nonempty_cohomology_equiv_integralHomology
/-- info: 'TopComb.nonempty_cohomology_equiv_integralHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_equiv_integralHomology

/-! ## `TopComb/TransformationGroups/SigmaHomology/KnotManifoldHomology.lean` -/

#check TopComb.nonempty_homology_knotSpace_equiv
/-- info: 'TopComb.nonempty_homology_knotSpace_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_knotSpace_equiv

#check TopComb.homology_knotSpace_of_odd
/-- info: 'TopComb.homology_knotSpace_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homology_knotSpace_of_odd

#check TopComb.finite_and_odd_cohomology_knotSpace
/-- info: 'TopComb.finite_and_odd_cohomology_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_and_odd_cohomology_knotSpace

#check TopComb.isLocallyEuclidean_knotSpace
/-- info: 'TopComb.isLocallyEuclidean_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_knotSpace

#check TopComb.isModCohomologySphere_knot
/-- info: 'TopComb.isModCohomologySphere_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologySphere_knot

#check TopComb.isLocallyEuclidean_and_subsingleton_branched
/-- info: 'TopComb.isLocallyEuclidean_and_subsingleton_branched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_and_subsingleton_branched

/-! ## `TopComb/TransformationGroups/SigmaHomology/ComplementaryArc.lean` -/

#check TopComb.subsingleton_of_isAcyclicPair
/-- info: 'TopComb.subsingleton_of_isAcyclicPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_isAcyclicPair

#check TopComb.suspensionProd_eq
/-- info: 'TopComb.suspensionProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionProd_eq

#check TopComb.isOpenCell_compl_orbit
/-- info: 'TopComb.isOpenCell_compl_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenCell_compl_orbit

#check TopComb.SuspensionSphere.meridian_zero
/-- info: 'TopComb.SuspensionSphere.meridian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.meridian_zero

#check TopComb.exists_suspension_map
/-- info: 'TopComb.exists_suspension_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_suspension_map

#check TopComb.smul_section_eq_iff
/-- info: 'TopComb.smul_section_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_section_eq_iff

#check TopComb.exists_homeomorph_of_isolated
/-- info: 'TopComb.exists_homeomorph_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_isolated

#check TopComb.exists_orbit_homeomorph_of_suspension
/-- info: 'TopComb.exists_orbit_homeomorph_of_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbit_homeomorph_of_suspension

#check TopComb.SuspensionSphere.meridian_inj_snd
/-- info: 'TopComb.SuspensionSphere.meridian_inj_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.meridian_inj_snd

#check TopComb.SuspensionSphere.meridian_inj_fst
/-- info: 'TopComb.SuspensionSphere.meridian_inj_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.meridian_inj_fst

#check TopComb.exists_suspension_homeomorph
/-- info: 'TopComb.exists_suspension_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_suspension_homeomorph

#check TopComb.SuspensionSphere.simplyConnectedSpace_iff
/-- info: 'TopComb.SuspensionSphere.simplyConnectedSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.simplyConnectedSpace_iff

#check TopComb.exists_arc_section
/-- info: 'TopComb.exists_arc_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_arc_section

#check TopComb.SuspensionSphere.exists_meridian_eq
/-- info: 'TopComb.SuspensionSphere.exists_meridian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.exists_meridian_eq

#check TopComb.eq_of_smul_section_eq
/-- info: 'TopComb.eq_of_smul_section_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_smul_section_eq

#check TopComb.SuspensionSphere.meridian_one
/-- info: 'TopComb.SuspensionSphere.meridian_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.meridian_one

#check TopComb.surjective_sweepProd
/-- info: 'TopComb.surjective_sweepProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_sweepProd

#check TopComb.suspensionProd_apply
/-- info: 'TopComb.suspensionProd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionProd_apply

#check TopComb.SuspensionSphere.mem_iff
/-- info: 'TopComb.SuspensionSphere.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.mem_iff

#check TopComb.exists_sphere_of_isolated
/-- info: 'TopComb.exists_sphere_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphere_of_isolated

#check TopComb.SuspensionSphere.isOpenCell_compl_singleton
/-- info: 'TopComb.SuspensionSphere.isOpenCell_compl_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.isOpenCell_compl_singleton

#check TopComb.exists_fixedPoints_eq_pair
/-- info: 'TopComb.exists_fixedPoints_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_eq_pair

#check TopComb.SuspensionSphere.sin_pos
/-- info: 'TopComb.SuspensionSphere.sin_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.sin_pos

#check TopComb.exists_homeomorph_of_arc
/-- info: 'TopComb.exists_homeomorph_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_arc

#check TopComb.isQuotientMap_sweepProd
/-- info: 'TopComb.isQuotientMap_sweepProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_sweepProd

#check TopComb.SuspensionSphere.finrank_eq
/-- info: 'TopComb.SuspensionSphere.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionSphere.finrank_eq

#check TopComb.connectedSpace_orbitSpace
/-- info: 'TopComb.connectedSpace_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_orbitSpace

#check TopComb.mem_fixedPoints_of_isOpenCell_compl
/-- info: 'TopComb.mem_fixedPoints_of_isOpenCell_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_of_isOpenCell_compl

/-! ## `TopComb/TransformationGroups/SigmaHomology/IntervalSelfEquivalences.lean` -/

#check TopComb.continuous_of_pairMove
/-- info: 'TopComb.continuous_of_pairMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_pairMove

#check TopComb.pairMove_torusSection
/-- info: 'TopComb.pairMove_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairMove_torusSection

#check TopComb.frameFst_smul
/-- info: 'TopComb.frameFst_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameFst_smul

#check TopComb.pairClassesSelfEquiv
/-- info: 'TopComb.pairClassesSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairClassesSelfEquiv

#check TopComb.surjective_pairSelfEquiv
/-- info: 'TopComb.surjective_pairSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pairSelfEquiv

#check TopComb.pairSelfEquiv_apply
/-- info: 'TopComb.pairSelfEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSelfEquiv_apply

#check TopComb.continuous_smul_unitPerp
/-- info: 'TopComb.continuous_smul_unitPerp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_smul_unitPerp

#check TopComb.isSelfEquivalence_pairMove
/-- info: 'TopComb.isSelfEquivalence_pairMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSelfEquivalence_pairMove

#check TopComb.inner_frame
/-- info: 'TopComb.inner_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_frame

#check TopComb.inner_pairMove
/-- info: 'TopComb.inner_pairMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_pairMove

#check TopComb.pairMove_smul
/-- info: 'TopComb.pairMove_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairMove_smul

#check TopComb.injective_pairSelfEquiv
/-- info: 'TopComb.injective_pairSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_pairSelfEquiv

#check TopComb.torusTime_of_perp
/-- info: 'TopComb.torusTime_of_perp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTime_of_perp

#check TopComb.frameSnd_smul
/-- info: 'TopComb.frameSnd_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameSnd_smul

#check TopComb.continuous_pairMove_right
/-- info: 'TopComb.continuous_pairMove_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairMove_right

#check TopComb.torusTime_smul
/-- info: 'TopComb.torusTime_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTime_smul

#check TopComb.exists_smul_torusSection
/-- info: 'TopComb.exists_smul_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_torusSection

#check TopComb.pairSelfEquiv
/-- info: 'TopComb.pairSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSelfEquiv

#check TopComb.continuous_pairMove
/-- info: 'TopComb.continuous_pairMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairMove

#check TopComb.torusTime_eq_of_inner
/-- info: 'TopComb.torusTime_eq_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusTime_eq_of_inner

#check TopComb.pairClassesSelfEquiv_mk
/-- info: 'TopComb.pairClassesSelfEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairClassesSelfEquiv_mk

#check TopComb.selfEquivalence_ext
/-- info: 'TopComb.selfEquivalence_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfEquivalence_ext

#check TopComb.O2.ent_one
/-- info: 'TopComb.O2.ent_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.O2.ent_one

/-! ## `TopComb/TransformationGroups/SigmaHomology/IntervalUniqueness.lean` -/

#check TopComb.exists_map_of_prod_interval
/-- info: 'TopComb.exists_map_of_prod_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_of_prod_interval

#check TopComb.stabilizer_intervalSection_le
/-- info: 'TopComb.stabilizer_intervalSection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_intervalSection_le

#check TopComb.intervalMap_intervalSection
/-- info: 'TopComb.intervalMap_intervalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalMap_intervalSection

#check TopComb.continuousSMul_prod_interval
/-- info: 'TopComb.continuousSMul_prod_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_prod_interval

#check TopComb.exists_frameElt
/-- info: 'TopComb.exists_frameElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frameElt

#check TopComb.continuous_frameElt
/-- info: 'TopComb.continuous_frameElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frameElt

#check TopComb.sigmaTorusSpaceOver_equivalent
/-- info: 'TopComb.sigmaTorusSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTorusSpaceOver_equivalent

#check TopComb.exists_section_half
/-- info: 'TopComb.exists_section_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_half
