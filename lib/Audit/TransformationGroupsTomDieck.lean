module

import TopComb.TransformationGroups.ProperActions
import TopComb.TransformationGroups.FixedPointSets
import TopComb.TransformationGroups.InductionAdjunction
import TopComb.GroupTheory.DoubleCosetOrbits
import TopComb.TransformationGroups.PrincipalBundleMaps
import TopComb.TransformationGroups.AdmissiblePairs
import TopComb.TransformationGroups.FamilyExtension
import TopComb.TransformationGroups.OrbitCategories
import TopComb.Algebra.CategoryModules.Tensor
import TopComb.Algebra.CategoryModules.Induction
import TopComb.TransformationGroups.MappingSpaces
import TopComb.TransformationGroups.InvariantPartitions
import TopComb.TransformationGroups.InductionFormulas
import TopComb.TransformationGroups.RankCovers
import TopComb.TransformationGroups.Coinduction
import TopComb.TransformationGroups.SmashProduct
import TopComb.TransformationGroups.PointedInduction
import TopComb.TransformationGroups.RepresentationSpheres
import TopComb.TransformationGroups.SphereHomogeneous
import TopComb.TransformationGroups.NumerableFamilies
import TopComb.Algebra.CategoryModules.Splitting

/-! Public statements of the library modules behind T. tom Dieck, *Transformation Groups*,
Chapter I, Sections 1–8, 10 and 11 (proper actions, fixed point sets, the induction adjunction,
orbits on products of coset spaces, translation functions and induced bundles, admissible pairs,
extension over one orbit type, orbit categories, modules over small categories, mapping spaces
and the homeomorphism group, invariant partitions of unity, spaces over `G/H` and the double coset
formula, numerable covers by ranks, coinduction and pull-backs, pointed spaces, smash products and
pointed induction, representation spheres and the necessity part of the Mostow–Palais theorem,
Dold's lemma and `𝔉`-numerable spaces, splitting functors over EI-categories) and their
transitive axioms. -/

#check TopComb.actionGraphMap_apply
/--
info: 'TopComb.actionGraphMap_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionGraphMap_apply

#check TopComb.properSMul_iff_isProperMap_actionGraphMap
/--
info: 'TopComb.properSMul_iff_isProperMap_actionGraphMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_iff_isProperMap_actionGraphMap

#check TopComb.continuous_actionGraphMap
/--
info: 'TopComb.continuous_actionGraphMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_actionGraphMap

#check TopComb.ProperSMul.isProperMap_smul_const
/--
info: 'TopComb.ProperSMul.isProperMap_smul_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isProperMap_smul_const

#check TopComb.ProperSMul.isCompact_stabilizer
/--
info: 'TopComb.ProperSMul.isCompact_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isCompact_stabilizer

#check TopComb.ProperSMul.isClosed_orbit
/--
info: 'TopComb.ProperSMul.isClosed_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isClosed_orbit

#check TopComb.range_ofQuotientStabilizer
/--
info: 'TopComb.range_ofQuotientStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_ofQuotientStabilizer

#check TopComb.continuous_ofQuotientStabilizer
/--
info: 'TopComb.continuous_ofQuotientStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ofQuotientStabilizer

#check TopComb.ProperSMul.isClosedEmbedding_ofQuotientStabilizer
/--
info: 'TopComb.ProperSMul.isClosedEmbedding_ofQuotientStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isClosedEmbedding_ofQuotientStabilizer

#check TopComb.actionGraphMap_injective
/--
info: 'TopComb.actionGraphMap_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionGraphMap_injective

#check TopComb.properSMul_iff_isClosed_range_and_continuous
/--
info: 'TopComb.properSMul_iff_isClosed_range_and_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_iff_isClosed_range_and_continuous

#check TopComb.properSMul_iff_forall_nhds_isCompact_closure
/--
info: 'TopComb.properSMul_iff_forall_nhds_isCompact_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_iff_forall_nhds_isCompact_closure

#check TopComb.properSMul_iff_forall_nhds_finite
/--
info: 'TopComb.properSMul_iff_forall_nhds_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_iff_forall_nhds_finite

#check TopComb.ProperSMul.finite_stabilizer
/--
info: 'TopComb.ProperSMul.finite_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.finite_stabilizer

#check TopComb.ProperSMul.exists_isOpen_disjoint_smul
/--
info: 'TopComb.ProperSMul.exists_isOpen_disjoint_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.exists_isOpen_disjoint_smul

#check TopComb.subOrbitMap_mk
/--
info: 'TopComb.subOrbitMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subOrbitMap_mk

#check TopComb.isOpenEmbedding_subOrbitMap
/--
info: 'TopComb.isOpenEmbedding_subOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_subOrbitMap

#check TopComb.ProperSMul.exists_isOpenEmbedding_subOrbitMap
/--
info: 'TopComb.ProperSMul.exists_isOpenEmbedding_subOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.exists_isOpenEmbedding_subOrbitMap

#check TopComb.ProperSMul.isQuotientCoveringMap_quotientMk
/--
info: 'TopComb.ProperSMul.isQuotientCoveringMap_quotientMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isQuotientCoveringMap_quotientMk

#check TopComb.ProperSMul.isCoveringMap_quotientMk
/--
info: 'TopComb.ProperSMul.isCoveringMap_quotientMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSMul.isCoveringMap_quotientMk

#check TopComb.mem_fixedPoints_iff_le_stabilizer
/--
info: 'TopComb.mem_fixedPoints_iff_le_stabilizer' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_iff_le_stabilizer

#check TopComb.setOf_lt_stabilizer_eq_iUnion
/--
info: 'TopComb.setOf_lt_stabilizer_eq_iUnion' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_lt_stabilizer_eq_iUnion

#check TopComb.rightTranslate_eq_self_iff
/--
info: 'TopComb.rightTranslate_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightTranslate_eq_self_iff

#check TopComb.fixedPoints_inter_fixedPoints
/--
info: 'TopComb.fixedPoints_inter_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_inter_fixedPoints

#check TopComb.normalQuotient_smul_mk
/--
info: 'TopComb.normalQuotient_smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalQuotient_smul_mk

#check TopComb.continuousSMul_normalQuotient
/--
info: 'TopComb.continuousSMul_normalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_normalQuotient

#check TopComb.TwistedProduct.restrictInduction_apply
/--
info: 'TopComb.TwistedProduct.restrictInduction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.restrictInduction_apply

#check TopComb.TwistedProduct.extendInduction_wd
/--
info: 'TopComb.TwistedProduct.extendInduction_wd' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.extendInduction_wd

#check TopComb.TwistedProduct.extendInduction_mk
/--
info: 'TopComb.TwistedProduct.extendInduction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.extendInduction_mk

#check TopComb.TwistedProduct.restrictInduction_mk
/--
info: 'TopComb.TwistedProduct.restrictInduction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.restrictInduction_mk

#check TopComb.TwistedProduct.inductionEquiv_apply
/--
info: 'TopComb.TwistedProduct.inductionEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionEquiv_apply

#check TopComb.TwistedProduct.inductionEquiv_symm_apply_mk
/--
info: 'TopComb.TwistedProduct.inductionEquiv_symm_apply_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionEquiv_symm_apply_mk

#check TopComb.TwistedProduct.extendInductionHomotopy_wd
/--
info: 'TopComb.TwistedProduct.extendInductionHomotopy_wd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.extendInductionHomotopy_wd

#check TopComb.TwistedProduct.extendInductionHomotopyFun_mk
/--
info: 'TopComb.TwistedProduct.extendInductionHomotopyFun_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.extendInductionHomotopyFun_mk

#check TopComb.TwistedProduct.inductionHomotopyEquiv_mk
/--
info: 'TopComb.TwistedProduct.inductionHomotopyEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionHomotopyEquiv_mk

#check TopComb.orbitQuotientEquivDoubleCoset_mk
/--
info: 'TopComb.orbitQuotientEquivDoubleCoset_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientEquivDoubleCoset_mk

#check TopComb.orbitProdQuotientEquiv_mk
/--
info: 'TopComb.orbitProdQuotientEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProdQuotientEquiv_mk

#check TopComb.translationFunction_eq
/--
info: 'TopComb.translationFunction_eq' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translationFunction_eq

#check TopComb.HasEquivariantCharts.continuous_translationFunction
/--
info: 'TopComb.HasEquivariantCharts.continuous_translationFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.continuous_translationFunction

#check TopComb.isHomeomorph_of_continuous_translationFunction
/--
info: 'TopComb.isHomeomorph_of_continuous_translationFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_of_continuous_translationFunction

#check TopComb.HasEquivariantCharts.inducedBundle
/--
info: 'TopComb.HasEquivariantCharts.inducedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.inducedBundle

#check TopComb.HasEquivariantCharts.isHomeomorph_toInducedBundle
/--
info: 'TopComb.HasEquivariantCharts.isHomeomorph_toInducedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isHomeomorph_toInducedBundle

#check TopComb.IsAdmissible.bijective_isotropyPairsSection
/--
info: 'TopComb.IsAdmissible.bijective_isotropyPairsSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdmissible.bijective_isotropyPairsSection

#check TopComb.IsAdmissible.equivariantHomotopic_iff
/--
info: 'TopComb.IsAdmissible.equivariantHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdmissible.equivariantHomotopic_iff

#check TopComb.isAdmissible_of_compactSpace
/--
info: 'TopComb.isAdmissible_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdmissible_of_compactSpace

#check TopComb.HasEquivariantCharts.isAdmissible
/--
info: 'TopComb.HasEquivariantCharts.isAdmissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isAdmissible

#check TopComb.IsAdmissible.prod_trivial
/--
info: 'TopComb.IsAdmissible.prod_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdmissible.prod_trivial

#check TopComb.isotropyPairsProj_prod
/--
info: 'TopComb.isotropyPairsProj_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyPairsProj_prod

#check TopComb.setOfStabilizerMem_familyAdjoin
/--
info: 'TopComb.setOfStabilizerMem_familyAdjoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOfStabilizerMem_familyAdjoin

#check TopComb.exists_extension_of_fixedPoints
/--
info: 'TopComb.exists_extension_of_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_fixedPoints

#check TopComb.eqOn_of_eqOn_fixedPoints
/--
info: 'TopComb.eqOn_of_eqOn_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqOn_of_eqOn_fixedPoints

#check TopComb.OrbitCat.nonempty_iso_iff
/--
info: 'TopComb.OrbitCat.nonempty_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCat.nonempty_iso_iff

#check TopComb.equivariantHomotopic_iff_joined
/--
info: 'TopComb.equivariantHomotopic_iff_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_iff_joined

#check TopComb.OrbitOver.isIso_iff
/--
info: 'TopComb.OrbitOver.isIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitOver.isIso_iff

#check TopComb.OrbitOver.comp_homogeneousMap_eq_iff
/--
info: 'TopComb.OrbitOver.comp_homogeneousMap_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitOver.comp_homogeneousMap_eq_iff

#check TopComb.Transport.isIso_iff
/--
info: 'TopComb.Transport.isIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transport.isIso_iff

#check TopComb.ComponentTransport.precomp_eq_iff
/--
info: 'TopComb.ComponentTransport.precomp_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.precomp_eq_iff

#check TopComb.conj_eq_conj_iff
/--
info: 'TopComb.conj_eq_conj_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_eq_conj_iff

#check TopComb.CatTensor.mk_balanced
/--
info: 'TopComb.CatTensor.mk_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.mk_balanced

#check TopComb.CatTensor.ext
/--
info: 'TopComb.CatTensor.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.ext

#check TopComb.CatTensor.lift_mk
/--
info: 'TopComb.CatTensor.lift_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.lift_mk

#check TopComb.CatTensor.homEquiv
/--
info: 'TopComb.CatTensor.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.homEquiv

#check TopComb.freeModule_hom_ext
/--
info: 'TopComb.freeModule_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeModule_hom_ext

#check TopComb.freeModuleDesc_basisElem
/--
info: 'TopComb.freeModuleDesc_basisElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeModuleDesc_basisElem

#check TopComb.projective_freeModule
/--
info: 'TopComb.projective_freeModule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_freeModule

#check TopComb.projective_freeYoneda
/--
info: 'TopComb.projective_freeYoneda' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_freeYoneda

#check TopComb.indHomEquiv_naturality_left
/--
info: 'TopComb.indHomEquiv_naturality_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indHomEquiv_naturality_left

#check TopComb.indAdjunction
/--
info: 'TopComb.indAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indAdjunction

#check TopComb.inductionFunctor_preservesColimits
/--
info: 'TopComb.inductionFunctor_preservesColimits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionFunctor_preservesColimits

#check TopComb.restrictionFunctor_comp
/--
info: 'TopComb.restrictionFunctor_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionFunctor_comp

#check TopComb.indCompIso
/--
info: 'TopComb.indCompIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indCompIso

#check TopComb.continuous_curry_of_t2Space
/--
info: 'TopComb.continuous_curry_of_t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_curry_of_t2Space

#check TopComb.isEmbedding_curry
/--
info: 'TopComb.isEmbedding_curry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_curry

#check TopComb.isHomeomorph_curry
/--
info: 'TopComb.isHomeomorph_curry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_curry

#check TopComb.CompactOpenHomeo.continuous_mul
/--
info: 'TopComb.CompactOpenHomeo.continuous_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_mul

#check TopComb.CompactOpenHomeo.continuous_eval
/--
info: 'TopComb.CompactOpenHomeo.continuous_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_eval

#check TopComb.CompactOpenHomeo.continuous_inv
/--
info: 'TopComb.CompactOpenHomeo.continuous_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_inv

#check TopComb.CompactOpenHomeo.continuous_actionHom
/--
info: 'TopComb.CompactOpenHomeo.continuous_actionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_actionHom

#check TopComb.CompactOpenHomeo.continuousSMul_of_continuous_actionHom
/--
info: 'TopComb.CompactOpenHomeo.continuousSMul_of_continuous_actionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuousSMul_of_continuous_actionHom

#check TopComb.forall_conjMap_eq_iff
/--
info: 'TopComb.forall_conjMap_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_conjMap_eq_iff

#check TopComb.continuous_conjMap
/--
info: 'TopComb.continuous_conjMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_conjMap

#check TopComb.fixedPointHomeomorph
/--
info: 'TopComb.fixedPointHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointHomeomorph

#check TopComb.exists_isOpen_superset_finite_of_locallyFinite
/--
info: 'TopComb.exists_isOpen_superset_finite_of_locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_superset_finite_of_locallyFinite

#check TopComb.invariantAverage_smul
/--
info: 'TopComb.invariantAverage_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantAverage_smul

#check TopComb.finsum_invariantAverage_eq_one
/--
info: 'TopComb.finsum_invariantAverage_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_invariantAverage_eq_one

#check TopComb.exists_invariant_partitionOfUnity_isSubordinate
/--
info: 'TopComb.exists_invariant_partitionOfUnity_isSubordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_partitionOfUnity_isSubordinate

#check TopComb.TwistedProduct.bijective_twistedSMul_fiber
/--
info: 'TopComb.TwistedProduct.bijective_twistedSMul_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.bijective_twistedSMul_fiber

#check TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber_of_hasLocalSection
/--
info: 'TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber_of_hasLocalSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber_of_hasLocalSection

#check TopComb.TwistedProduct.twistedProj_eq_one_iff
/--
info: 'TopComb.TwistedProduct.twistedProj_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.twistedProj_eq_one_iff

#check TopComb.TwistedProduct.isEmbedding_mk_one_fiber
/--
info: 'TopComb.TwistedProduct.isEmbedding_mk_one_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isEmbedding_mk_one_fiber

#check TopComb.TwistedProduct.bijective_restrictFiber
/--
info: 'TopComb.TwistedProduct.bijective_restrictFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.bijective_restrictFiber

#check TopComb.TwistedProduct.doubleCosetMap_injective
/--
info: 'TopComb.TwistedProduct.doubleCosetMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.doubleCosetMap_injective

#check TopComb.TwistedProduct.range_doubleCosetMap
/--
info: 'TopComb.TwistedProduct.range_doubleCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.range_doubleCosetMap

#check TopComb.TwistedProduct.exists_eq_of_mem_range_doubleCosetMap
/--
info: 'TopComb.TwistedProduct.exists_eq_of_mem_range_doubleCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.exists_eq_of_mem_range_doubleCosetMap

#check TopComb.TwistedProduct.isOpenEmbedding_doubleCosetMap
/--
info: 'TopComb.TwistedProduct.isOpenEmbedding_doubleCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isOpenEmbedding_doubleCosetMap

#check TopComb.eq_of_card_eq_of_rankSet
/--
info: 'TopComb.eq_of_card_eq_of_rankSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_card_eq_of_rankSet

#check TopComb.continuous_outMax
/--
info: 'TopComb.continuous_outMax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_outMax

#check TopComb.support_rankFun_subset
/--
info: 'TopComb.support_rankFun_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_rankFun_subset

#check TopComb.rankFun_pointSupport_pos
/--
info: 'TopComb.rankFun_pointSupport_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankFun_pointSupport_pos

#check TopComb.locallyFinite_support_rankFun
/--
info: 'TopComb.locallyFinite_support_rankFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyFinite_support_rankFun

#check TopComb.finsum_rankLevelFun
/--
info: 'TopComb.finsum_rankLevelFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_rankLevelFun

#check TopComb.support_rankPartition_subset
/--
info: 'TopComb.support_rankPartition_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_rankPartition_subset

#check TopComb.rankPartition_zero
/--
info: 'TopComb.rankPartition_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankPartition_zero

#check TopComb.rankPartition_apply_eq
/--
info: 'TopComb.rankPartition_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankPartition_apply_eq

#check TopComb.Coinduced.continuousSMul
/--
info: 'TopComb.Coinduced.continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.continuousSMul

#check TopComb.Coinduced.equiv
/--
info: 'TopComb.Coinduced.equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.equiv

#check TopComb.pullbackPushforwardHomeomorph
/--
info: 'TopComb.pullbackPushforwardHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackPushforwardHomeomorph

#check TopComb.pullbackPushforwardHomeomorph_smul
/--
info: 'TopComb.pullbackPushforwardHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackPushforwardHomeomorph_smul

#check TopComb.PointedEquivariantHomotopic.trans
/--
info: 'TopComb.PointedEquivariantHomotopic.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantHomotopic.trans

#check TopComb.PointedEquivariantHomotopyClasses.mk_eq_mk_iff
/--
info: 'TopComb.PointedEquivariantHomotopyClasses.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantHomotopyClasses.mk_eq_mk_iff

#check TopComb.Collapse.descendEquivariant_mk
/--
info: 'TopComb.Collapse.descendEquivariant_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.descendEquivariant_mk

#check TopComb.Collapse.descendEquivariant_pt
/--
info: 'TopComb.Collapse.descendEquivariant_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.descendEquivariant_pt

#check TopComb.Collapse.descendHomotopy
/--
info: 'TopComb.Collapse.descendHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.descendHomotopy

#check TopComb.Smash.mk_left
/--
info: 'TopComb.Smash.mk_left' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.mk_left

#check TopComb.Smash.mk_right
/--
info: 'TopComb.Smash.mk_right' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.mk_right

#check TopComb.Smash.smul_base
/--
info: 'TopComb.Smash.smul_base' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.smul_base

#check TopComb.AddBasepoint.continuousSMul
/--
info: 'TopComb.AddBasepoint.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.continuousSMul

#check TopComb.PointedInduced.mk_basepoint
/--
info: 'TopComb.PointedInduced.mk_basepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.mk_basepoint

#check TopComb.PointedInduced.smul_base
/--
info: 'TopComb.PointedInduced.smul_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.smul_base

#check TopComb.PointedInduced.continuousSMul
/--
info: 'TopComb.PointedInduced.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.continuousSMul

#check TopComb.PointedInduced.equiv
/--
info: 'TopComb.PointedInduced.equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.equiv

#check TopComb.PointedInduced.homotopyEquiv
/--
info: 'TopComb.PointedInduced.homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.homotopyEquiv

#check TopComb.PointedInduced.homotopyEquiv_mk
/--
info: 'TopComb.PointedInduced.homotopyEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.homotopyEquiv_mk

#check TopComb.PointedInduced.homotopyEquiv_symm_mk
/--
info: 'TopComb.PointedInduced.homotopyEquiv_symm_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.homotopyEquiv_symm_mk

#check TopComb.fixedSubspace
/--
info: 'TopComb.fixedSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubspace

#check TopComb.fixedSphereHomeomorph
/--
info: 'TopComb.fixedSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereHomeomorph

#check TopComb.coe_fixedSphereHomeomorph_symm_apply
/--
info: 'TopComb.coe_fixedSphereHomeomorph_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedSphereHomeomorph_symm_apply

#check TopComb.necessary_of_isEmbedding_orthogonal
/--
info: 'TopComb.necessary_of_isEmbedding_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.necessary_of_isEmbedding_orthogonal

#check TopComb.continuous_doldSup
/--
info: 'TopComb.continuous_doldSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_doldSup

#check TopComb.locallyFinite_support_doldAux
/--
info: 'TopComb.locallyFinite_support_doldAux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyFinite_support_doldAux

#check TopComb.doldPartition
/--
info: 'TopComb.doldPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doldPartition

#check TopComb.doldPartition_ne_zero
/--
info: 'TopComb.doldPartition_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doldPartition_ne_zero

#check TopComb.doldPartition_apply_eq
/--
info: 'TopComb.doldPartition_apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doldPartition_apply_eq

#check TopComb.doldPartition_smul
/--
info: 'TopComb.doldPartition_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doldPartition_smul

#check TopComb.IsFamilyNumerable.of_equivariant
/--
info: 'TopComb.IsFamilyNumerable.of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.of_equivariant

#check TopComb.IsEICategory.isIso_of_isIso_comp
/--
info: 'TopComb.IsEICategory.isIso_of_isIso_comp' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEICategory.isIso_of_isIso_comp

#check TopComb.singularPart_le_comap
/--
info: 'TopComb.singularPart_le_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_le_comap

#check TopComb.splitting
/--
info: 'TopComb.splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting

#check TopComb.singularPart_freeYoneda
/--
info: 'TopComb.singularPart_freeYoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_freeYoneda

#check TopComb.splitting_freeYoneda_isZero
/--
info: 'TopComb.splitting_freeYoneda_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_freeYoneda_isZero

#check TopComb.splittingFreeYonedaIso
/--
info: 'TopComb.splittingFreeYonedaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingFreeYonedaIso

#check TopComb.inductionFreeYonedaIso
/--
info: 'TopComb.inductionFreeYonedaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionFreeYonedaIso

#check TopComb.extensionGroupRingIso
/--
info: 'TopComb.extensionGroupRingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extensionGroupRingIso

#check TopComb.splitting_extension_subsingleton
/--
info: 'TopComb.splitting_extension_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_extension_subsingleton

-- O(n + 1) acts transitively on the sphere (tom Dieck I(2.13)).
#check @TopComb.orbit_single_zero_eq_sphere

/--
info: 'TopComb.orbit_single_zero_eq_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbit_single_zero_eq_sphere

-- The sphere as the homogeneous space O(n + 1)/O(n) (tom Dieck I(2.13)).
#check @TopComb.coe_sphereHomeomorphQuotient_smul

/--
info: 'TopComb.coe_sphereHomeomorphQuotient_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereHomeomorphQuotient_smul

-- The isotropy group of a unit vector is O(n) (tom Dieck I(2.13)).
#check @TopComb.stabilizerSphereMulEquiv

/--
info: 'TopComb.stabilizerSphereMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerSphereMulEquiv
