module

import TopComb.EquivariantRetracts.Quotients
import TopComb.BurnsideRing.UniversalInvariants.PointedRetracts
import TopComb.BurnsideRing.UniversalInvariants.PreimageComplexes
import TopComb.BurnsideRing.UniversalInvariants.RetractsRestriction

/-! # Axiom audit of products and restrictions of additive invariants for compact Lie groups

The definitions and results of `TopComb/EquivariantRetracts/Quotients.lean` and of the files
`PointedRetracts.lean`, `RetractsRestriction.lean` and `PreimageComplexes.lean` in
`TopComb/BurnsideRing/UniversalInvariants`: quotients and smash products of compact `G`-ENRs, the
ring `U(G)`, the homomorphisms `U(G; X) → U(Γ; X)`, the internal products, and the finite
`H`-complexes in finite `G`-complexes over `G/H`. Each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check @TopComb.IsGENR.exists_deformation_near
/--
info: 'TopComb.IsGENR.exists_deformation_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_deformation_near

#check @TopComb.IsGENR.collapse
/--
info: 'TopComb.IsGENR.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.collapse

#check @TopComb.IsGENR.fixedOrbitEulerChar_collapse
/--
info: 'TopComb.IsGENR.fixedOrbitEulerChar_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedOrbitEulerChar_collapse

#check @TopComb.PointedCompactGENR
/--
info: 'TopComb.PointedCompactGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR

#check @TopComb.PointedCompactGENR.ofComplex
/--
info: 'TopComb.PointedCompactGENR.ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.ofComplex

#check @TopComb.PointedCompactGENR.collapse
/--
info: 'TopComb.PointedCompactGENR.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.collapse

#check @TopComb.PointedCompactGENR.ofSub
/--
info: 'TopComb.PointedCompactGENR.ofSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.ofSub

#check @TopComb.PointedCompactGENR.wedge
/--
info: 'TopComb.PointedCompactGENR.wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.wedge

#check @TopComb.PointedCompactGENR.isClosed_wedge
/--
info: 'TopComb.PointedCompactGENR.isClosed_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.isClosed_wedge

#check @TopComb.PointedCompactGENR.basePoints
/--
info: 'TopComb.PointedCompactGENR.basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.basePoints

#check @TopComb.PointedCompactGENR.isClosed_basePoints
/--
info: 'TopComb.PointedCompactGENR.isClosed_basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.isClosed_basePoints

#check @TopComb.PointedCompactGENR.card_basePoints
/--
info: 'TopComb.PointedCompactGENR.card_basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.card_basePoints

#check @TopComb.PointedCompactGENR.smul_basePoints
/--
info: 'TopComb.PointedCompactGENR.smul_basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.smul_basePoints

#check @TopComb.PointedCompactGENR.isGENR_basePoints
/--
info: 'TopComb.PointedCompactGENR.isGENR_basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.isGENR_basePoints

#check @TopComb.PointedCompactGENR.exists_homeomorph_wedge
/--
info: 'TopComb.PointedCompactGENR.exists_homeomorph_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.exists_homeomorph_wedge

#check @TopComb.PointedCompactGENR.isGENR_wedge
/--
info: 'TopComb.PointedCompactGENR.isGENR_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.isGENR_wedge

#check @TopComb.PointedCompactGENR.smash
/--
info: 'TopComb.PointedCompactGENR.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedCompactGENR.smash

#check @TopComb.EulerClassGroup.eulerHom_one
/--
info: 'TopComb.EulerClassGroup.eulerHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerHom_one

#check @TopComb.EulerClassGroup.ofComplex_top
/--
info: 'TopComb.EulerClassGroup.ofComplex_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.ofComplex_top

#check @TopComb.EulerClassGroup.of_congr
/--
info: 'TopComb.EulerClassGroup.of_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_congr

#check @TopComb.EulerClassGroup.of_collapse
/--
info: 'TopComb.EulerClassGroup.of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_collapse

#check @TopComb.EulerClassGroup.of_basePoints
/--
info: 'TopComb.EulerClassGroup.of_basePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_basePoints

#check @TopComb.EulerClassGroup.of_wedge
/--
info: 'TopComb.EulerClassGroup.of_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_wedge

#check @TopComb.EulerClassGroup.of_smash
/--
info: 'TopComb.EulerClassGroup.of_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_smash

#check @TopComb.UniversalAdditiveGroup.retractClass
/--
info: 'TopComb.UniversalAdditiveGroup.retractClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractClass

#check @TopComb.UniversalAdditiveGroup.retractClass_ofComplex
/--
info: 'TopComb.UniversalAdditiveGroup.retractClass_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractClass_ofComplex

#check @TopComb.UniversalAdditiveGroup.universalEquiv_eq_add
/--
info: 'TopComb.UniversalAdditiveGroup.universalEquiv_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.universalEquiv_eq_add

#check @TopComb.UniversalAdditiveGroup.retractClass_congr
/--
info: 'TopComb.UniversalAdditiveGroup.retractClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractClass_congr

#check @TopComb.UniversalAdditiveGroup.retractClass_eq_add
/--
info: 'TopComb.UniversalAdditiveGroup.retractClass_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractClass_eq_add

#check @TopComb.UniversalAdditiveGroup.lieCommRing
/--
info: 'TopComb.UniversalAdditiveGroup.lieCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.lieCommRing

#check @TopComb.UniversalAdditiveGroup.retractRingEquiv
/--
info: 'TopComb.UniversalAdditiveGroup.retractRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractRingEquiv

#check @TopComb.UniversalAdditiveGroup.retractRingEquiv_apply
/--
info: 'TopComb.UniversalAdditiveGroup.retractRingEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractRingEquiv_apply

#check @TopComb.UniversalAdditiveGroup.retractRingEquiv_ofComplex
/--
info: 'TopComb.UniversalAdditiveGroup.retractRingEquiv_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractRingEquiv_ofComplex

#check @TopComb.UniversalAdditiveGroup.retractClass_smash
/--
info: 'TopComb.UniversalAdditiveGroup.retractClass_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.retractClass_smash

#check @TopComb.UniversalAdditiveGroup.of_mul_of_smash
/--
info: 'TopComb.UniversalAdditiveGroup.of_mul_of_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.of_mul_of_smash

#check @TopComb.UniversalAdditiveGroup.of_mul_of_eq
/--
info: 'TopComb.UniversalAdditiveGroup.of_mul_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.of_mul_of_eq

#check @TopComb.UniversalAdditiveGroup.eq_mul_of_smash
/--
info: 'TopComb.UniversalAdditiveGroup.eq_mul_of_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.eq_mul_of_smash

#check @TopComb.UniversalAdditiveGroup.lie_one_eq
/--
info: 'TopComb.UniversalAdditiveGroup.lie_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.lie_one_eq

#check @TopComb.UniversalAdditiveGroup.lieCommRing_eq
/--
info: 'TopComb.UniversalAdditiveGroup.lieCommRing_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.lieCommRing_eq

#check @TopComb.GSpaceCat.IsGCofibration.resHom
/--
info: 'TopComb.GSpaceCat.IsGCofibration.resHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.IsGCofibration.resHom

#check @TopComb.GSpaceCat.isPushout_resHom
/--
info: 'TopComb.GSpaceCat.isPushout_resHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isPushout_resHom

#check @TopComb.GSpaceCat.isGENR_res
/--
info: 'TopComb.GSpaceCat.isGENR_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGENR_res

#check @TopComb.CompactGENROver.res
/--
info: 'TopComb.CompactGENROver.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.res

#check @TopComb.UniversalAdditiveGroupOver.resClass
/--
info: 'TopComb.UniversalAdditiveGroupOver.resClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.resClass

#check @TopComb.UniversalAdditiveGroupOver.eulerHom_resClass
/--
info: 'TopComb.UniversalAdditiveGroupOver.eulerHom_resClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.eulerHom_resClass

#check @TopComb.UniversalAdditiveGroupOver.restrictInvariant
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrictInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrictInvariant

#check @TopComb.UniversalAdditiveGroupOver.restrictLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrictLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrictLie

#check @TopComb.UniversalAdditiveGroupOver.universalEquiv_restrictLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.universalEquiv_restrictLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.universalEquiv_restrictLie

#check @TopComb.UniversalAdditiveGroupOver.restrictLie_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrictLie_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrictLie_mk

#check @TopComb.UniversalAdditiveGroupOver.eq_restrictLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.eq_restrictLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.eq_restrictLie

#check @TopComb.UniversalAdditiveGroupOver.restrictLie_eq_restrict
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrictLie_eq_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrictLie_eq_restrict

#check @TopComb.CompactGENROver.diagProd
/--
info: 'TopComb.CompactGENROver.diagProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.diagProd

#check @TopComb.UniversalAdditiveGroupOver.diagMulLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.diagMulLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.diagMulLie

#check @TopComb.UniversalAdditiveGroupOver.diagMulLie_apply
/--
info: 'TopComb.UniversalAdditiveGroupOver.diagMulLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.diagMulLie_apply

#check @TopComb.UniversalAdditiveGroupOver.universalEquiv_diagMulLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.universalEquiv_diagMulLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.universalEquiv_diagMulLie

#check @TopComb.UniversalAdditiveGroupOver.eq_diagMulLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.eq_diagMulLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.eq_diagMulLie

#check @TopComb.UniversalAdditiveGroupOver.pointEquiv_eq
/--
info: 'TopComb.UniversalAdditiveGroupOver.pointEquiv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.pointEquiv_eq

#check @TopComb.UniversalAdditiveGroupOver.uniqueDiagProd
/--
info: 'TopComb.UniversalAdditiveGroupOver.uniqueDiagProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.uniqueDiagProd

#check @TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMulLie
/--
info: 'TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMulLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMulLie

#check @TopComb.exists_lift_normalizer
/--
info: 'TopComb.exists_lift_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_normalizer

#check @TopComb.exists_straightening
/--
info: 'TopComb.exists_straightening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_straightening

#check @TopComb.fibreSubMulAction
/--
info: 'TopComb.fibreSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreSubMulAction

#check @TopComb.fibreSpace
/--
info: 'TopComb.fibreSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreSpace

#check @TopComb.FiniteCellData.exists_straightening
/--
info: 'TopComb.FiniteCellData.exists_straightening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteCellData.exists_straightening

#check @TopComb.FiniteCellData.fibre
/--
info: 'TopComb.FiniteCellData.fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteCellData.fibre

#check @TopComb.FiniteGComplex.fibre
/--
info: 'TopComb.FiniteGComplex.fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.fibre

#check @TopComb.FiniteGComplex.fibre_space
/--
info: 'TopComb.FiniteGComplex.fibre_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.fibre_space

#check @TopComb.UniversalAdditiveGroupOver.preimageComplex
/--
info: 'TopComb.UniversalAdditiveGroupOver.preimageComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.preimageComplex

#check @TopComb.UniversalAdditiveGroupOver.mem_preimage_iff
/--
info: 'TopComb.UniversalAdditiveGroupOver.mem_preimage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.mem_preimage_iff

#check @TopComb.UniversalAdditiveGroupOver.preimageInclusion
/--
info: 'TopComb.UniversalAdditiveGroupOver.preimageInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.preimageInclusion

#check @TopComb.UniversalAdditiveGroupOver.preimageInclusion_smul
/--
info: 'TopComb.UniversalAdditiveGroupOver.preimageInclusion_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.preimageInclusion_smul

#check @TopComb.UniversalAdditiveGroupOver.preimageInclusion_injective
/--
info: 'TopComb.UniversalAdditiveGroupOver.preimageInclusion_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.preimageInclusion_injective

#check @TopComb.UniversalAdditiveGroupOver.mem_range_preimageInclusion
/--
info: 'TopComb.UniversalAdditiveGroupOver.mem_range_preimageInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.mem_range_preimageInclusion

#check @TopComb.UniversalAdditiveGroupOver.existsUnique_restriction
/--
info: 'TopComb.UniversalAdditiveGroupOver.existsUnique_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.existsUnique_restriction

#check @TopComb.UniversalAdditiveGroupOver.restriction
/--
info: 'TopComb.UniversalAdditiveGroupOver.restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restriction

#check @TopComb.UniversalAdditiveGroupOver.restriction_spec
/--
info: 'TopComb.UniversalAdditiveGroupOver.restriction_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restriction_spec

#check @TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk_restriction
/--
info: 'TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk_restriction
