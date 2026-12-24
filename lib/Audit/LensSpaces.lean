module

import TopComb.TransformationGroups.LensSpaceGluing
import TopComb.TransformationGroups.LensSpaceHomology
import TopComb.TransformationGroups.LensSpaceBrieskorn
import TopComb.TransformationGroups.LensSpaceSigma
import TopComb.TransformationGroups.LensSpaceBrieskornOrbit
import TopComb.TransformationGroups.LensSpaceBrieskornZero

/-! # Axiom audit of the library: lens spaces, `Σ_k^3` and `W_k^{2n-1}`

Prints the results on lens spaces used for Section V.6 and Section V.9 of Bredon's *Introduction
to Compact Transformation Groups* (`H₁(L(k, 1); ℤ) ≅ ℤ_k`, `Σ_k^3 ≅ L(k, 1)`, `W_k^3 ≅ L(k, 1)`,
`W_k^{2n-1}` as an `O(n)`-space over `D²`, Exercise V.4) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/LensSpaces.lean`. -/

/-! ## Two solid tori glued along `φ^k` form `L(k, 1)` -/

#check TopComb.solidTorusBoundary
/-- info: 'TopComb.solidTorusBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusBoundary

#check TopComb.nonempty_homeomorph_lensSpace_sigmaGluing
/-- info: 'TopComb.nonempty_homeomorph_lensSpace_sigmaGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_lensSpace_sigmaGluing

#check TopComb.sigmaTwist_one
/-- info: 'TopComb.sigmaTwist_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTwist_one

#check TopComb.nonempty_homeomorph_lensSpace_of_adjunction
/-- info: 'TopComb.nonempty_homeomorph_lensSpace_of_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_lensSpace_of_adjunction

#check TopComb.sigmaTwist
/-- info: 'TopComb.sigmaTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTwist

#check TopComb.lensMap_cover
/-- info: 'TopComb.lensMap_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensMap_cover

#check TopComb.lensLeftMap_boundaryInclusion
/-- info: 'TopComb.lensLeftMap_boundaryInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensLeftMap_boundaryInclusion

#check TopComb.lensLeft_twist
/-- info: 'TopComb.lensLeft_twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensLeft_twist

#check TopComb.lensRightMap_injective
/-- info: 'TopComb.lensRightMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensRightMap_injective

#check TopComb.lensLeftMap
/-- info: 'TopComb.lensLeftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensLeftMap

#check TopComb.sigmaGluing
/-- info: 'TopComb.sigmaGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaGluing

#check TopComb.SigmaGluing
/-- info: 'TopComb.SigmaGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaGluing

#check TopComb.boundaryToCircles
/-- info: 'TopComb.boundaryToCircles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryToCircles

#check TopComb.boundaryInclusion_boundaryToCircles
/-- info: 'TopComb.boundaryInclusion_boundaryToCircles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryInclusion_boundaryToCircles

#check TopComb.lensLeftMap_injective
/-- info: 'TopComb.lensLeftMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensLeftMap_injective

#check TopComb.sigmaTwist_apply
/-- info: 'TopComb.sigmaTwist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTwist_apply

#check TopComb.lensRightMap
/-- info: 'TopComb.lensRightMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensRightMap

#check TopComb.sigmaTwist_add
/-- info: 'TopComb.sigmaTwist_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTwist_add

#check TopComb.lensRight_twist
/-- info: 'TopComb.lensRight_twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensRight_twist

#check TopComb.lensLeftMap_apply
/-- info: 'TopComb.lensLeftMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensLeftMap_apply

#check TopComb.norm_eq_one_of_lensLeftMap_eq
/-- info: 'TopComb.norm_eq_one_of_lensLeftMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_eq_one_of_lensLeftMap_eq

#check TopComb.sigmaTwist_zero
/-- info: 'TopComb.sigmaTwist_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTwist_zero

/-! ## `H₁` of lens spaces and of `S¹ × S²` -/

#check TopComb.nonempty_addEquiv_singularH₁_lensSpace
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_lensSpace

#check TopComb.SingularH₁.nonempty_addEquiv_of_fundamentalGroup
/-- info: 'TopComb.SingularH₁.nonempty_addEquiv_of_fundamentalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SingularH₁.nonempty_addEquiv_of_fundamentalGroup

#check TopComb.SingularH₁.addEquivOfHomeomorph
/-- info: 'TopComb.SingularH₁.addEquivOfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SingularH₁.addEquivOfHomeomorph

#check TopComb.SingularH₁
/-- info: 'TopComb.SingularH₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SingularH₁

#check TopComb.nonempty_addEquiv_singularH₁_circle_prod_sphere
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_circle_prod_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_circle_prod_sphere

#check TopComb.nonempty_addEquiv_singularH₁_sphere_prod_sphere
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_sphere_prod_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_sphere_prod_sphere

/-! ## `L(k, 1)` as the Brieskorn variety `W_{(k, 2, 2)}` -/

#check TopComb.lensBrieskornMap_lensRotation
/-- info: 'TopComb.lensBrieskornMap_lensRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornMap_lensRotation

#check TopComb.exists_root_of_lensBrieskornPoly_eq
/-- info: 'TopComb.exists_root_of_lensBrieskornPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_root_of_lensBrieskornPoly_eq

#check TopComb.lensBrieskornNormalize_eq
/-- info: 'TopComb.lensBrieskornNormalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornNormalize_eq

#check TopComb.continuous_lensBrieskornPoly
/-- info: 'TopComb.continuous_lensBrieskornPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lensBrieskornPoly

#check TopComb.lensSpaceToBrieskorn
/-- info: 'TopComb.lensSpaceToBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensSpaceToBrieskorn

#check TopComb.lensBrieskornPoly_lensRotation
/-- info: 'TopComb.lensBrieskornPoly_lensRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_lensRotation

#check TopComb.lensSpaceToBrieskorn_mk
/-- info: 'TopComb.lensSpaceToBrieskorn_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensSpaceToBrieskorn_mk

#check TopComb.lensBrieskornNormalize
/-- info: 'TopComb.lensBrieskornNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornNormalize

#check TopComb.lensBrieskornNormalize_lensRotation
/-- info: 'TopComb.lensBrieskornNormalize_lensRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornNormalize_lensRotation

#check TopComb.lensBrieskornPoly_ne_zero
/-- info: 'TopComb.lensBrieskornPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_ne_zero

#check TopComb.lensBrieskornPoly_apply_two
/-- info: 'TopComb.lensBrieskornPoly_apply_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_apply_two

#check TopComb.lensSpaceHomeomorphBrieskorn
/-- info: 'TopComb.lensSpaceHomeomorphBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensSpaceHomeomorphBrieskorn

#check TopComb.lensBrieskornMap
/-- info: 'TopComb.lensBrieskornMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornMap

#check TopComb.lensSpaceHomeomorphBrieskorn_mk
/-- info: 'TopComb.lensSpaceHomeomorphBrieskorn_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensSpaceHomeomorphBrieskorn_mk

#check TopComb.lensBrieskornWeight_ne_zero
/-- info: 'TopComb.lensBrieskornWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornWeight_ne_zero

#check TopComb.lensBrieskornNormalize_mem
/-- info: 'TopComb.lensBrieskornNormalize_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornNormalize_mem

#check TopComb.surjective_lensSpaceToBrieskorn
/-- info: 'TopComb.surjective_lensSpaceToBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_lensSpaceToBrieskorn

#check TopComb.exists_lensBrieskornPoly_eq
/-- info: 'TopComb.exists_lensBrieskornPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lensBrieskornPoly_eq

#check TopComb.lensBrieskornPoly
/-- info: 'TopComb.lensBrieskornPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly

#check TopComb.lensBrieskornPoly_sum
/-- info: 'TopComb.lensBrieskornPoly_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_sum

#check TopComb.injective_lensSpaceToBrieskorn
/-- info: 'TopComb.injective_lensSpaceToBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_lensSpaceToBrieskorn

#check TopComb.continuous_lensSpaceToBrieskorn
/-- info: 'TopComb.continuous_lensSpaceToBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lensSpaceToBrieskorn

#check TopComb.lensBrieskornPoly_smul
/-- info: 'TopComb.lensBrieskornPoly_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_smul

#check TopComb.continuous_lensBrieskornMap
/-- info: 'TopComb.continuous_lensBrieskornMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lensBrieskornMap

#check TopComb.lensBrieskornPoly_apply_zero
/-- info: 'TopComb.lensBrieskornPoly_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_apply_zero

#check TopComb.lensBrieskornWeight
/-- info: 'TopComb.lensBrieskornWeight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornWeight

#check TopComb.lensBrieskornPoly_apply_one
/-- info: 'TopComb.lensBrieskornPoly_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lensBrieskornPoly_apply_one

/-! ## `Σ_k^3 ≅ L(k, 1)`, `Σ_0^3 ≅ S¹ × S²` and `H₁(Σ_k^3)` -/

#check TopComb.solidTorusHemisphere_apply_snd_two
/-- info: 'TopComb.solidTorusHemisphere_apply_snd_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusHemisphere_apply_snd_two

#check TopComb.nonempty_addEquiv_singularH₁_sigmaSpace_zero
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_sigmaSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_sigmaSpace_zero

#check TopComb.sigmaCircles_sigmaPhi_zpow
/-- info: 'TopComb.sigmaCircles_sigmaPhi_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCircles_sigmaPhi_zpow

#check TopComb.coe_sigmaPieceSolidTorus_fst
/-- info: 'TopComb.coe_sigmaPieceSolidTorus_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sigmaPieceSolidTorus_fst

#check TopComb.sigmaPieceSolidTorus_snd
/-- info: 'TopComb.sigmaPieceSolidTorus_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPieceSolidTorus_snd

#check TopComb.sigmaPieceSolidTorus_torus
/-- info: 'TopComb.sigmaPieceSolidTorus_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPieceSolidTorus_torus

#check TopComb.sigmaCircles
/-- info: 'TopComb.sigmaCircles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCircles

#check TopComb.coe_sigmaCircle
/-- info: 'TopComb.coe_sigmaCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sigmaCircle

#check TopComb.sigmaCircle
/-- info: 'TopComb.sigmaCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCircle

#check TopComb.nonempty_addEquiv_singularH₁_sigmaSpace
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_sigmaSpace

#check TopComb.solidTorusHemisphere
/-- info: 'TopComb.solidTorusHemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusHemisphere

#check TopComb.nonempty_homeomorph_circle_prod_sphere_of_adjunction
/-- info: 'TopComb.nonempty_homeomorph_circle_prod_sphere_of_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_circle_prod_sphere_of_adjunction

#check TopComb.sigmaComplex_sigmaTheta
/-- info: 'TopComb.sigmaComplex_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaComplex_sigmaTheta

#check TopComb.nonempty_homeomorph_sigmaSpace_lensSpace
/-- info: 'TopComb.nonempty_homeomorph_sigmaSpace_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sigmaSpace_lensSpace

#check TopComb.solidTorusHemisphere_injective
/-- info: 'TopComb.solidTorusHemisphere_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusHemisphere_injective

#check TopComb.sigmaCircles_sigmaPhi
/-- info: 'TopComb.sigmaCircles_sigmaPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCircles_sigmaPhi

#check TopComb.sigmaComplex
/-- info: 'TopComb.sigmaComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaComplex

#check TopComb.nonempty_homeomorph_sigmaSpace_zero
/-- info: 'TopComb.nonempty_homeomorph_sigmaSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sigmaSpace_zero

#check TopComb.sigmaPieceSolidTorus
/-- info: 'TopComb.sigmaPieceSolidTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPieceSolidTorus

/-! ## The `O(n)`-space `W_k^{2n-1}` over `D²` -/

#check TopComb.nonempty_homeomorph_orthBrieskorn_lensSpace
/-- info: 'TopComb.nonempty_homeomorph_orthBrieskorn_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_orthBrieskorn_lensSpace

#check TopComb.continuous_orthBrieskornDiskMap
/-- info: 'TopComb.continuous_orthBrieskornDiskMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthBrieskornDiskMap

#check TopComb.orthConsVec
/-- info: 'TopComb.orthConsVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthConsVec

#check TopComb.OrthBrieskorn.sq_add_pow_le
/-- info: 'TopComb.OrthBrieskorn.sq_add_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.sq_add_pow_le

#check TopComb.orthSmul
/-- info: 'TopComb.orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthSmul

#check TopComb.stabilizer_le_stabilizer_real_smul
/-- info: 'TopComb.stabilizer_le_stabilizer_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_le_stabilizer_real_smul

#check TopComb.orthBrieskornSpaceOver_proj
/-- info: 'TopComb.orthBrieskornSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornSpaceOver_proj

#check TopComb.OrthBrieskorn.norm_sum_sq
/-- info: 'TopComb.OrthBrieskorn.norm_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.norm_sum_sq

#check TopComb.orbitType_orthPairStabilizer_smul
/-- info: 'TopComb.orbitType_orthPairStabilizer_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_orthPairStabilizer_smul

#check TopComb.exists_orthRadial_eq
/-- info: 'TopComb.exists_orthRadial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthRadial_eq

#check TopComb.continuous_orthRadial
/-- info: 'TopComb.continuous_orthRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthRadial

#check TopComb.orthogonalGroup_smul_add_smul
/-- info: 'TopComb.orthogonalGroup_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_add_smul

#check TopComb.sum_sq_orthSmul
/-- info: 'TopComb.sum_sq_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_sq_orthSmul

#check TopComb.OrthBrieskorn.snd_ne_zero
/-- info: 'TopComb.OrthBrieskorn.snd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.snd_ne_zero

#check TopComb.orbitType_orthPairStabilizer_of_sq_eq
/-- info: 'TopComb.orbitType_orthPairStabilizer_of_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_orthPairStabilizer_of_sq_eq

#check TopComb.norm_orthSmul
/-- info: 'TopComb.norm_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_orthSmul

#check TopComb.OrthBrieskorn.sum_norm_sq
/-- info: 'TopComb.OrthBrieskorn.sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.sum_norm_sq

#check TopComb.exists_orthSmul_eq_of_orthInvariant_eq
/-- info: 'TopComb.exists_orthSmul_eq_of_orthInvariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthSmul_eq_of_orthInvariant_eq

#check TopComb.orthInvariant_orthSmul
/-- info: 'TopComb.orthInvariant_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthInvariant_orthSmul

#check TopComb.orthSmul_one
/-- info: 'TopComb.orthSmul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthSmul_one

#check TopComb.OrthBrieskorn.orbitTypeOf_eq_of_lt
/-- info: 'TopComb.OrthBrieskorn.orbitTypeOf_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.orbitTypeOf_eq_of_lt

#check TopComb.reVec_orthSmul
/-- info: 'TopComb.reVec_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reVec_orthSmul

#check TopComb.orthogonalStabilizer_one_eq
/-- info: 'TopComb.orthogonalStabilizer_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalStabilizer_one_eq

#check TopComb.orthRadial_injective
/-- info: 'TopComb.orthRadial_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthRadial_injective

#check TopComb.norm_sq_orthConsVec
/-- info: 'TopComb.norm_sq_orthConsVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_orthConsVec

#check TopComb.norm_orthRadial
/-- info: 'TopComb.norm_orthRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_orthRadial

#check TopComb.orthBrieskornOrbitHomeomorph
/-- info: 'TopComb.orthBrieskornOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornOrbitHomeomorph

#check TopComb.OrthBrieskorn.mem_stabilizer_iff_orthSmul
/-- info: 'TopComb.OrthBrieskorn.mem_stabilizer_iff_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.mem_stabilizer_iff_orthSmul

#check TopComb.OrthBrieskorn
/-- info: 'TopComb.OrthBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn

#check TopComb.orthBrieskornSet
/-- info: 'TopComb.orthBrieskornSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornSet

#check TopComb.orthRadial
/-- info: 'TopComb.orthRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthRadial

#check TopComb.orthBrieskornHomeomorph
/-- info: 'TopComb.orthBrieskornHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornHomeomorph

#check TopComb.orthBrieskornOrbitHomeomorph_mk
/-- info: 'TopComb.orthBrieskornOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornOrbitHomeomorph_mk

#check TopComb.orthSmul_mul
/-- info: 'TopComb.orthSmul_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthSmul_mul

#check TopComb.stabilizer_real_smul_eq
/-- info: 'TopComb.stabilizer_real_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_real_smul_eq

#check TopComb.orbitType_orthPairStabilizer_of_sq_lt
/-- info: 'TopComb.orbitType_orthPairStabilizer_of_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_orthPairStabilizer_of_sq_lt

#check TopComb.inner_single_single_of_ne
/-- info: 'TopComb.inner_single_single_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_single_single_of_ne

#check TopComb.orthBrieskornDiskMap
/-- info: 'TopComb.orthBrieskornDiskMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornDiskMap

#check TopComb.OrthBrieskorn.coe_smul
/-- info: 'TopComb.OrthBrieskorn.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.coe_smul

#check TopComb.orthogonalStabilizer_two_eq
/-- info: 'TopComb.orthogonalStabilizer_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalStabilizer_two_eq

#check TopComb.norm_sq_sum_sq_eq
/-- info: 'TopComb.norm_sq_sum_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_sum_sq_eq

#check TopComb.OrthBrieskorn.exists_fst_eq
/-- info: 'TopComb.OrthBrieskorn.exists_fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.exists_fst_eq

#check TopComb.imVec_orthSmul
/-- info: 'TopComb.imVec_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imVec_orthSmul

#check TopComb.OrthBrieskorn.norm_sq_add
/-- info: 'TopComb.OrthBrieskorn.norm_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.norm_sq_add

#check TopComb.OrthBrieskorn.orbitTypeOf_eq_of_eq
/-- info: 'TopComb.OrthBrieskorn.orbitTypeOf_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.orbitTypeOf_eq_of_eq

#check TopComb.continuous_orthSmul
/-- info: 'TopComb.continuous_orthSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthSmul

#check TopComb.orbitType_orthPairStabilizer_congr
/-- info: 'TopComb.orbitType_orthPairStabilizer_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_orthPairStabilizer_congr

#check TopComb.orthPairStabilizer
/-- info: 'TopComb.orthPairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthPairStabilizer

#check TopComb.OrthBrieskorn.stabilizer_eq
/-- info: 'TopComb.OrthBrieskorn.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.stabilizer_eq

#check TopComb.OrthBrieskorn.exists_smul_eq_iff
/-- info: 'TopComb.OrthBrieskorn.exists_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.exists_smul_eq_iff

#check TopComb.strictMonoOn_sq_add_pow
/-- info: 'TopComb.strictMonoOn_sq_add_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictMonoOn_sq_add_pow

#check TopComb.sum_norm_sq_eq
/-- info: 'TopComb.sum_norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_norm_sq_eq

#check TopComb.OrthBrieskorn.pow_add_sum
/-- info: 'TopComb.OrthBrieskorn.pow_add_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.pow_add_sum

#check TopComb.orthogonalGroup_smul_real_smul
/-- info: 'TopComb.orthogonalGroup_smul_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_real_smul

#check TopComb.sum_orthConsVec
/-- info: 'TopComb.sum_orthConsVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_orthConsVec

#check TopComb.OrthBrieskorn.isBounded_orthBrieskornSet
/-- info: 'TopComb.OrthBrieskorn.isBounded_orthBrieskornSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.isBounded_orthBrieskornSet

#check TopComb.OrthBrieskorn.isClosed_orthBrieskornSet
/-- info: 'TopComb.OrthBrieskorn.isClosed_orthBrieskornSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.isClosed_orthBrieskornSet

#check TopComb.orthBrieskornSpaceOver
/-- info: 'TopComb.orthBrieskornSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornSpaceOver

/-! ## Exercise V.4: `W_0^{2n-1} ≅ O(n) ×_{O(n-1)} Sⁿ` -/

#check TopComb.nonempty_equivariantHomeomorph_wZero
/-- info: 'TopComb.nonempty_equivariantHomeomorph_wZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_wZero

#check TopComb.OrthBrieskorn.norm_imVec_pos
/-- info: 'TopComb.OrthBrieskorn.norm_imVec_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.norm_imVec_pos

#check TopComb.OrthBrieskorn.norm_sq_add_reVec_imVec
/-- info: 'TopComb.OrthBrieskorn.norm_sq_add_reVec_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.norm_sq_add_reVec_imVec

#check TopComb.continuous_orthBrieskornZeroDir
/-- info: 'TopComb.continuous_orthBrieskornZeroDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthBrieskornZeroDir

#check TopComb.OrthBrieskorn.reVec_smul
/-- info: 'TopComb.OrthBrieskorn.reVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.reVec_smul

#check TopComb.orthBrieskornZeroFiber
/-- info: 'TopComb.orthBrieskornZeroFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroFiber

#check TopComb.orthBrieskornZeroSphereToFiber
/-- info: 'TopComb.orthBrieskornZeroSphereToFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroSphereToFiber

#check TopComb.sphereSmul
/-- info: 'TopComb.sphereSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmul

#check TopComb.orthBrieskornZeroFiberToSphere
/-- info: 'TopComb.orthBrieskornZeroFiberToSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroFiberToSphere

#check TopComb.OrthBrieskorn.inner_reVec_imVec
/-- info: 'TopComb.OrthBrieskorn.inner_reVec_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.inner_reVec_imVec

#check TopComb.complexProdSphereSet
/-- info: 'TopComb.complexProdSphereSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexProdSphereSet

#check TopComb.norm_sq_eq_reVec_imVec
/-- info: 'TopComb.norm_sq_eq_reVec_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_eq_reVec_imVec

#check TopComb.euclideanTail_euclideanConsZero
/-- info: 'TopComb.euclideanTail_euclideanConsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanTail_euclideanConsZero

#check TopComb.continuous_orthBrieskornZeroQuot
/-- info: 'TopComb.continuous_orthBrieskornZeroQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthBrieskornZeroQuot

#check TopComb.isRetraction_wZero
/-- info: 'TopComb.isRetraction_wZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRetraction_wZero

#check TopComb.orthBrieskornZeroRetraction
/-- info: 'TopComb.orthBrieskornZeroRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroRetraction

#check TopComb.continuous_euclideanTail
/-- info: 'TopComb.continuous_euclideanTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_euclideanTail

#check TopComb.nonempty_equivariantHomeomorph_orthBrieskornZero
/-- info: 'TopComb.nonempty_equivariantHomeomorph_orthBrieskornZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_orthBrieskornZero

#check TopComb.coe_stabilizer_smul_complexProdSphere
/-- info: 'TopComb.coe_stabilizer_smul_complexProdSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_stabilizer_smul_complexProdSphere

#check TopComb.wZeroBase
/-- info: 'TopComb.wZeroBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wZeroBase

#check TopComb.orthBrieskornZeroWZero_smul
/-- info: 'TopComb.orthBrieskornZeroWZero_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroWZero_smul

#check TopComb.euclideanTail
/-- info: 'TopComb.euclideanTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanTail

#check TopComb.orthogonalGroup_smul_zero
/-- info: 'TopComb.orthogonalGroup_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_zero

#check TopComb.euclideanTail_smul_smul
/-- info: 'TopComb.euclideanTail_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanTail_smul_smul

#check TopComb.OrthBrieskorn.norm_imVec_sq
/-- info: 'TopComb.OrthBrieskorn.norm_imVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.norm_imVec_sq

#check TopComb.val_wZeroBase
/-- info: 'TopComb.val_wZeroBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_wZeroBase

#check TopComb.orthBrieskornZeroDir
/-- info: 'TopComb.orthBrieskornZeroDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroDir

#check TopComb.continuous_euclideanConsZero
/-- info: 'TopComb.continuous_euclideanConsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_euclideanConsZero

#check TopComb.OrthBrieskorn.imVec_smul
/-- info: 'TopComb.OrthBrieskorn.imVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.imVec_smul

#check TopComb.inner_euclideanConsZero_sphereBasePoint
/-- info: 'TopComb.inner_euclideanConsZero_sphereBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_euclideanConsZero_sphereBasePoint

#check TopComb.val_orthBrieskornZeroWZero
/-- info: 'TopComb.val_orthBrieskornZeroWZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_orthBrieskornZeroWZero

#check TopComb.orthBrieskornZeroWZero
/-- info: 'TopComb.orthBrieskornZeroWZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroWZero

#check TopComb.orthBrieskornZeroFiberHomeomorph
/-- info: 'TopComb.orthBrieskornZeroFiberHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroFiberHomeomorph

#check TopComb.wZeroRetraction
/-- info: 'TopComb.wZeroRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wZeroRetraction

#check TopComb.norm_euclideanConsZero
/-- info: 'TopComb.norm_euclideanConsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_euclideanConsZero

#check TopComb.orthBrieskornZeroDir_point
/-- info: 'TopComb.orthBrieskornZeroDir_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroDir_point

#check TopComb.val_wZeroRetraction
/-- info: 'TopComb.val_wZeroRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_wZeroRetraction

#check TopComb.OrthBrieskornZeroFiber.reVec_zero
/-- info: 'TopComb.OrthBrieskornZeroFiber.reVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskornZeroFiber.reVec_zero

#check TopComb.isRetraction_orthBrieskornZero
/-- info: 'TopComb.isRetraction_orthBrieskornZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRetraction_orthBrieskornZero

#check TopComb.orthBrieskornZeroBase
/-- info: 'TopComb.orthBrieskornZeroBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroBase

#check TopComb.coe_orthBrieskornZeroDir_smul
/-- info: 'TopComb.coe_orthBrieskornZeroDir_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_orthBrieskornZeroDir_smul

#check TopComb.OrthBrieskorn.imVec_ne_zero
/-- info: 'TopComb.OrthBrieskorn.imVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskorn.imVec_ne_zero

#check TopComb.orthBrieskornZeroWZero_symm_smul
/-- info: 'TopComb.orthBrieskornZeroWZero_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroWZero_symm_smul

#check TopComb.orthBrieskornZeroQuot
/-- info: 'TopComb.orthBrieskornZeroQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroQuot

#check TopComb.orthBrieskornZeroFiberHomeomorph_smul
/-- info: 'TopComb.orthBrieskornZeroFiberHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroFiberHomeomorph_smul

#check TopComb.norm_sq_euclideanTail
/-- info: 'TopComb.norm_sq_euclideanTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_euclideanTail

#check TopComb.euclideanConsZero_euclideanTail
/-- info: 'TopComb.euclideanConsZero_euclideanTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanConsZero_euclideanTail

#check TopComb.mem_orthBrieskornSet_zero_iff
/-- info: 'TopComb.mem_orthBrieskornSet_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthBrieskornSet_zero_iff

#check TopComb.euclideanConsZero
/-- info: 'TopComb.euclideanConsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanConsZero

#check TopComb.OrthBrieskornZeroFiber.imVec_eq
/-- info: 'TopComb.OrthBrieskornZeroFiber.imVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthBrieskornZeroFiber.imVec_eq

#check TopComb.orthBrieskornZeroQuot_smul
/-- info: 'TopComb.orthBrieskornZeroQuot_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroQuot_smul

#check TopComb.orthBrieskornZeroPoint
/-- info: 'TopComb.orthBrieskornZeroPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroPoint

#check TopComb.sum_sq_eq_reVec_imVec
/-- info: 'TopComb.sum_sq_eq_reVec_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_sq_eq_reVec_imVec

#check TopComb.orthBrieskornZeroPoint_smul
/-- info: 'TopComb.orthBrieskornZeroPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroPoint_smul

#check TopComb.orthBrieskornZeroQuot_eq_one_iff
/-- info: 'TopComb.orthBrieskornZeroQuot_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthBrieskornZeroQuot_eq_one_iff

#check TopComb.coe_orthBrieskornZeroRetraction
/-- info: 'TopComb.coe_orthBrieskornZeroRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_orthBrieskornZeroRetraction

#check TopComb.ComplexProdSphere
/-- info: 'TopComb.ComplexProdSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProdSphere
