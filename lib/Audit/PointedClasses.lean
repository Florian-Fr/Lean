module

import TopComb.AdditiveInvariant.PointedClasses.AdjunctionComplex
import TopComb.AdditiveInvariant.PointedClasses.ConeComplex
import TopComb.AdditiveInvariant.PointedClasses.ConeHomology
import TopComb.AdditiveInvariant.PointedClasses.ConeInvariance
import TopComb.AdditiveInvariant.PointedClasses.DeltaComplex
import TopComb.AdditiveInvariant.PointedClasses.DeltaHomology
import TopComb.AdditiveInvariant.PointedClasses.DeltaProduct
import TopComb.AdditiveInvariant.PointedClasses.DeltaSmash
import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeClass
import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeOrbits
import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes
import TopComb.AdditiveInvariant.PointedClasses.ProductFiniteness
import TopComb.AdditiveInvariant.PointedClasses.SuspensionClass
import TopComb.AdditiveInvariant.ProjectiveClasses.ActionTriangle
import TopComb.AdditiveInvariant.ProjectiveClasses.FreeComplexes
import TopComb.AdditiveInvariant.ProjectiveClasses.FreeWedges
import TopComb.AdditiveInvariant.ProjectiveClasses.HomologyModules
import TopComb.AdditiveInvariant.ProjectiveClasses.PerfectClass
import TopComb.AdditiveInvariant.ProjectiveClasses.PerfectCriterion
import TopComb.AdditiveInvariant.ProjectiveClasses.PointedChains
import TopComb.AdditiveInvariant.ProjectiveClasses.ProjectiveInvariant
import TopComb.AdditiveInvariant.ProjectiveClasses.ProjectiveRealization
import TopComb.AdditiveInvariant.ProjectiveClasses.RelativeCoefficients
import TopComb.Mackey.OrbitExamples.ReflectedWave

/-!
# Axiom audit: the class of `G`-complexes of finite type and its universal additive invariant

Declarations of `TopComb/AdditiveInvariant/PointedClasses`,
`TopComb/AdditiveInvariant/ProjectiveClasses` and `TopComb/Mackey/OrbitExamples`.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `AdjunctionComplex` -/

/--
info: 'TopComb.AdjunctionSpace.cellAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.cellAttachment

/--
info: 'TopComb.AdjunctionSpace.relGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.relGCWComplex

/--
info: 'TopComb.AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ

/-! ### `ConeComplex` -/

/--
info: 'TopComb.PointedGSpace.exists_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_cellular

/--
info: 'TopComb.PointedGSpace.coneCylinderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneCylinderComplex

/--
info: 'TopComb.PointedGSpace.coneComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneComplex

/--
info: 'TopComb.PointedGSpace.coneComplex_skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneComplex_skeletonLT_eq_univ

/-! ### `ConeHomology` -/

/--
info: 'TopComb.GHomologyTheory.isFinitelyGenerated_of_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.isFinitelyGenerated_of_union

/--
info: 'TopComb.GHomologyTheory.isFinitelyGeneratedOn_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.isFinitelyGeneratedOn_cone

/--
info: 'TopComb.GHomologyTheory.bijective_map_conePairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_conePairMap

/-! ### `ConeInvariance` -/

/--
info: 'TopComb.PointedGSpace.IsHomotopyEquivalence.coneMap_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsHomotopyEquivalence.coneMap_left

/--
info: 'TopComb.PointedGSpace.IsHomotopyEquivalence.coneMap_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsHomotopyEquivalence.coneMap_right

/--
info: 'TopComb.PointedGSpace.HomotopyEquivalent.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HomotopyEquivalent.cone

/--
info: 'TopComb.PointedGSpace.IsCofibrationSequence.exists_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCofibrationSequence.exists_congr

/--
info: 'TopComb.ConeGroup.homotopyTypeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.homotopyTypeEquiv

/--
info: 'TopComb.ConeGroup.homotopyTypeEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.homotopyTypeEquiv_univ

/-! ### `DeltaProduct` -/

/--
info: 'TopComb.isQuotientMap_plots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_plots

/--
info: 'TopComb.continuous_prod_of_plots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_prod_of_plots

/--
info: 'TopComb.DeltaProd.homeomorphProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeltaProd.homeomorphProd

/-! ### `DeltaComplex` -/

/--
info: 'TopComb.DeltaProd.cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeltaProd.cwComplex

/--
info: 'TopComb.DeltaProd.isCellularAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeltaProd.isCellularAction

/--
info: 'TopComb.PointedGSpace.deltaProdComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.deltaProdComplex

/--
info: 'TopComb.PointedGSpace.isSubcomplex_deltaWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isSubcomplex_deltaWedge

/-! ### `DeltaSmash` -/

/--
info: 'TopComb.PointedGSpace.deltaSmashAssoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.deltaSmashAssoc

/--
info: 'TopComb.PointedGSpace.sphereZeroDeltaSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereZeroDeltaSmash

/--
info: 'TopComb.PointedGSpace.deltaSmashConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.deltaSmashConeIso

/--
info: 'TopComb.PointedGSpace.IsCofibrationSequence.deltaSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCofibrationSequence.deltaSmash

/--
info: 'TopComb.PointedGSpace.HomotopyEquivalent.deltaSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HomotopyEquivalent.deltaSmash

/--
info: 'TopComb.ConeGroup.deltaCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.deltaCommRing

/--
info: 'TopComb.ConeGroup.univ_deltaMul_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.univ_deltaMul_univ

/-! ### `ProductFiniteness` -/

/--
info: 'TopComb.finite_tor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_tor

/--
info: 'TopComb.finite_singH_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_zero_iff

/--
info: 'TopComb.finite_singH_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_prod

/-! ### `DeltaHomology` -/

/--
info: 'TopComb.finite_singH_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_of_lifts

/--
info: 'TopComb.PointedGSpace.isFinitelyGeneratedOn_deltaSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFinitelyGeneratedOn_deltaSmash

/--
info: 'TopComb.PointedGSpace.isFiniteTypeGComplex_sphereZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteTypeGComplex_sphereZero

/--
info: 'TopComb.PointedGSpace.isDeltaSmashClass_isFiniteTypeGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isDeltaSmashClass_isFiniteTypeGComplex

/-! ### `FiniteTypeClass` -/

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.cone

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.exists_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.exists_cone

/--
info: 'TopComb.PointedGSpace.isConeClass_isFiniteTypeGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isConeClass_isFiniteTypeGSpace

/--
info: 'TopComb.ConeGroup.finiteTypeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeEquiv

/--
info: 'TopComb.ConeGroup.finiteTypeEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeEquiv_univ

/-! ### `SuspensionClass` -/

/--
info: 'TopComb.MappingConeInvariant.isUniversal_extendSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.isUniversal_extendSusp

/--
info: 'TopComb.ConeGroup.simplyConnectedSuspEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.simplyConnectedSuspEquiv

/--
info: 'TopComb.PointedGSpace.isSuspensionClass_isFiniteTypeGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isSuspensionClass_isFiniteTypeGComplex

/-! ### `FiniteTypeOrbits` -/

/--
info: 'TopComb.finite_singH_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_biUnion

/--
info: 'TopComb.PointedGSpace.isOrbitTypeClass_isFiniteTypeGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isOrbitTypeClass_isFiniteTypeGComplex

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.fixed

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.induced

/--
info: 'TopComb.ConeGroup.finiteTypeFixedPointsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeFixedPointsEquiv

/--
info: 'TopComb.ConeGroup.finiteTypeFixedPointsEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeFixedPointsEquiv_univ

/-! ### `FixedInducedComplexes` -/

/--
info: 'TopComb.PointedGSpace.exists_complex_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_complex_fixed

/--
info: 'TopComb.PointedGSpace.exists_complex_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_complex_induced

/--
info: 'TopComb.PointedGSpace.isFiniteGComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteGComplex_iff

/--
info: 'TopComb.PointedGSpace.isFiniteGComplex_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteGComplex_fixed

/--
info: 'TopComb.PointedGSpace.isFiniteGComplex_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteGComplex_induced

/--
info: 'TopComb.ConeGroup.finiteFixedPointsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteFixedPointsEquiv

/--
info: 'TopComb.ConeGroup.finiteFixedPointsEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteFixedPointsEquiv_univ

/-! ### `RelativeCoefficients` -/

/--
info: 'TopPair.quasiIso_singularChainComplexMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.quasiIso_singularChainComplexMap_iff

/-! ### `PerfectCriterion` -/

/--
info: 'TopComb.exists_single_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_single_epi

/--
info: 'TopComb.projective_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_cycles

/--
info: 'TopComb.isPerfect_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPerfect_of_projective

/-! ### `PerfectClass` -/

/--
info: 'TopComb.perfectClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClass_eq

/--
info: 'TopComb.perfectClass_of_distinguished' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClass_of_distinguished

/--
info: 'TopComb.perfectClass_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClass_shift

/--
info: 'TopComb.perfectClass_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClass_middle

/-! ### `ActionTriangle` -/

/--
info: 'TopComb.PairAction.isIso_derivedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairAction.isIso_derivedMap

/--
info: 'TopComb.PairAction.exists_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairAction.exists_triangle

/-! ### `PointedChains` -/

/--
info: 'TopComb.GTopPair.exists_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.exists_triangle

/--
info: 'TopComb.PointedGSpace.nonempty_chains_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.nonempty_chains_iso

/--
info: 'TopComb.PointedGSpace.perfectClass_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.perfectClass_cone

/-! ### `FreeComplexes` -/

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.isPerfect_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.isPerfect_chains

/-! ### `HomologyModules` -/

/--
info: 'TopComb.GTopPair.homologyModuleEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.homologyModuleEquiv

/--
info: 'TopComb.GTopPair.theoryEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.theoryEquiv_map

/--
info: 'TopComb.PointedGSpace.exact_reducedHomologyMap_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exact_reducedHomologyMap_coneIncl

/--
info: 'TopComb.PointedGSpace.exists_cone_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_cone_boundary

/--
info: 'TopComb.PointedGSpace.bijective_reducedHomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.bijective_reducedHomologyMap

/-! ### `FreeWedges` -/

/--
info: 'TopComb.PointedGSpace.exists_freeWedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_freeWedgeComplex

/--
info: 'TopComb.PointedGSpace.freeWedgeBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.freeWedgeBasis

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_freeWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_freeWedge

/--
info: 'TopComb.PointedGSpace.exists_freeWedge_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_freeWedge_hom

/-! ### `ProjectiveInvariant` -/

/--
info: 'TopComb.projectiveClass_of_isCofibrationSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveClass_of_isCofibrationSequence

/--
info: 'TopComb.MappingConeInvariant.projectiveClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.projectiveClass

/--
info: 'TopComb.ConeGroup.toProjectiveClassGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.toProjectiveClassGroup

/--
info: 'TopComb.projectiveClass_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveClass_eq_eulerChar

/-! ### `ProjectiveRealization` -/

/--
info: 'TopComb.exists_injective_exact_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_exact_of_projective

/--
info: 'TopComb.perfectClass_singleFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClass_singleFunctor

/--
info: 'TopComb.projectiveClass_eq_of_concentrated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveClass_eq_of_concentrated

/--
info: 'TopComb.isFreeFiniteTypeGComplex_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeFiniteTypeGComplex_of_finite

/--
info: 'TopComb.exists_isFreeFiniteTypeGComplex_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFreeFiniteTypeGComplex_of_projective

/--
info: 'TopComb.ConeGroup.surjective_toProjectiveClassGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.surjective_toProjectiveClassGroup

/-! ### `ReflectedWave` -/

/--
info: 'TopComb.exists_addCircle_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_addCircle_lift

/--
info: 'TopComb.isCompact_reflectedWave' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompact_reflectedWave

/--
info: 'TopComb.waveDegree_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.waveDegree_smul

/--
info: 'TopComb.waveDegree_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.waveDegree_face

/--
info: 'TopComb.waveCocycle_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.waveCocycle_d

/--
info: 'TopComb.waveClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.waveClass_ne_zero

/--
info: 'TopComb.waveOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.waveOrbitHomeomorph

/--
info: 'TopComb.isEmpty_equiv_reflectedWave' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_equiv_reflectedWave
