module

import TopComb.Mackey.OrdinaryTheory.AdditiveChainMaps
import TopComb.Mackey.OrdinaryTheory.CellPairs
import TopComb.Mackey.OrdinaryTheory.ChainTheories
import TopComb.Mackey.OrdinaryTheory.CircleQuotients
import TopComb.Mackey.OrdinaryTheory.CoefficientChains
import TopComb.Mackey.OrdinaryTheory.CohomologyMaps
import TopComb.Mackey.OrdinaryTheory.CompactSupports
import TopComb.Mackey.OrdinaryTheory.ConvexCovers
import TopComb.Mackey.OrdinaryTheory.DiskFamilies
import TopComb.Mackey.OrdinaryTheory.DualCoefficients
import TopComb.Mackey.OrdinaryTheory.ExcisiveClass
import TopComb.Mackey.OrdinaryTheory.GysinSequence
import TopComb.Mackey.OrdinaryTheory.HomologyMaps
import TopComb.Mackey.OrdinaryTheory.IndiscreteExample
import TopComb.Mackey.OrdinaryTheory.InvertibleOrder
import TopComb.Mackey.OrdinaryTheory.OrbitClasses
import TopComb.Mackey.OrdinaryTheory.OrbitCohomology
import TopComb.Mackey.OrdinaryTheory.OrbitComparison
import TopComb.Mackey.OrdinaryTheory.OrbitHomology
import TopComb.Mackey.OrdinaryTheory.OrbitPairs
import TopComb.Mackey.OrdinaryTheory.OrbitThom
import TopComb.Mackey.OrdinaryTheory.OrbitTransfer
import TopComb.Mackey.OrdinaryTheory.ProductClass
import TopComb.Mackey.OrdinaryTheory.RingCoefficients
import TopComb.Mackey.OrdinaryTheory.SphereProducts
import TopComb.Mackey.OrdinaryTheory.Uniqueness

/-!
# Axiom audit for ordinary equivariant theories

`Mackey/OrdinaryTheory/`: the uniqueness of ordinary equivariant homology and cohomology theories on
relative `G`-complexes, the comparison of Bredon homology and cohomology with the homology and
cohomology of orbit spaces, the invariants of the cohomology of a `G`-complex, the Thom isomorphism
and the Gysin sequence for orbit spaces, and the rational cohomology of circle complexes
(T. tom Dieck, *Transformation Groups*, II §9). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.AdditiveChainMap.homologyHom_δ
/--
info: 'TopComb.AdditiveChainMap.homologyHom_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveChainMap.homologyHom_δ

#check @TopComb.ExcisiveClass.cellAttachment
/--
info: 'TopComb.ExcisiveClass.cellAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.cellAttachment

#check @TopComb.ExcisiveClass.skeletonLT
/--
info: 'TopComb.ExcisiveClass.skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.skeletonLT

#check @TopComb.HomologicalFunctor.quasiIsoClass
/--
info: 'TopComb.HomologicalFunctor.quasiIsoClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologicalFunctor.quasiIsoClass

#check @TopComb.quasiIso_orbitComparison_circle
/--
info: 'TopComb.quasiIso_orbitComparison_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison_circle

#check @TopComb.singularCohomologyMap_translation_circle
/--
info: 'TopComb.singularCohomologyMap_translation_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_translation_circle

#check @TopComb.bijective_toOrbitPair_circle
/--
info: 'TopComb.bijective_toOrbitPair_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toOrbitPair_circle

#check @TopComb.EquivariantCohomologyTheory.exact_triple_left
/--
info: 'TopComb.EquivariantCohomologyTheory.exact_triple_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.exact_triple_left

#check @TopComb.EquivariantCohomologyTheory.exact_triple_middle
/--
info: 'TopComb.EquivariantCohomologyTheory.exact_triple_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.exact_triple_middle

#check @TopComb.EquivariantCohomologyTheory.exact_triple_right
/--
info: 'TopComb.EquivariantCohomologyTheory.exact_triple_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.exact_triple_right

#check @TopComb.EquivariantCohomologyTheory.Transformation.excisiveClass
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.excisiveClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.excisiveClass

#check @TopComb.quasiIso_of_exhaustion
/--
info: 'TopComb.quasiIso_of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_of_exhaustion

#check @TopComb.quasiIso_orbitComparison_of_exhaustion
/--
info: 'TopComb.quasiIso_orbitComparison_of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison_of_exhaustion

#check @TopComb.quasiIso_orbitComparison
/--
info: 'TopComb.quasiIso_orbitComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison

#check @TopComb.exists_convexSlice
/--
info: 'TopComb.exists_convexSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_convexSlice

#check @TopComb.ExcisiveClass.punctured
/--
info: 'TopComb.ExcisiveClass.punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.punctured

#check @TopComb.ExcisiveClass.iff_of_deform
/--
info: 'TopComb.ExcisiveClass.iff_of_deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.iff_of_deform

#check @TopComb.ExcisiveClass.union
/--
info: 'TopComb.ExcisiveClass.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.union

#check @TopPair.exact_eulerCup_gysinRestrict
/--
info: 'TopPair.exact_eulerCup_gysinRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_eulerCup_gysinRestrict

#check @TopPair.exact_gysinRestrict_gysinMap
/--
info: 'TopPair.exact_gysinRestrict_gysinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_gysinRestrict_gysinMap

#check @TopPair.exact_gysinMap_eulerCup
/--
info: 'TopPair.exact_gysinMap_eulerCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_gysinMap_eulerCup

#check @TopComb.EquivariantHomologyTheory.exact_triple_middle
/--
info: 'TopComb.EquivariantHomologyTheory.exact_triple_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_triple_middle

#check @TopComb.EquivariantHomologyTheory.exact_triple_left
/--
info: 'TopComb.EquivariantHomologyTheory.exact_triple_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_triple_left

#check @TopComb.EquivariantHomologyTheory.exact_triple_right
/--
info: 'TopComb.EquivariantHomologyTheory.exact_triple_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_triple_right

#check @TopComb.EquivariantHomologyTheory.Transformation.excisiveClass
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.excisiveClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.excisiveClass

#check @TopComb.isEmpty_equiv_swapPair
/--
info: 'TopComb.isEmpty_equiv_swapPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_equiv_swapPair

#check @TopComb.bijective_orbitCohomologyHomWeighted
/--
info: 'TopComb.bijective_orbitCohomologyHomWeighted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitCohomologyHomWeighted

#check @TopComb.simplexTensor_eq_sum
/--
info: 'TopComb.simplexTensor_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexTensor_eq_sum

#check @TopComb.bijective_orbitCohomologyHom
/--
info: 'TopComb.bijective_orbitCohomologyHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitCohomologyHom

#check @TopComb.bijective_orbitComparisonHom
/--
info: 'TopComb.bijective_orbitComparisonHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitComparisonHom

#check @TopComb.excisiveClass_orbitComparison
/--
info: 'TopComb.excisiveClass_orbitComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excisiveClass_orbitComparison

#check @TopComb.quasiIso_orbitComparison_of_finiteDimensional
/--
info: 'TopComb.quasiIso_orbitComparison_of_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison_of_finiteDimensional

#check @TopComb.bijective_orbitHomologyHom
/--
info: 'TopComb.bijective_orbitHomologyHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitHomologyHom

#check @TopComb.homologicalFunctor_orbitSingularChains
/--
info: 'TopComb.homologicalFunctor_orbitSingularChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologicalFunctor_orbitSingularChains

#check @TopComb.isOrdinary_orbitHomologyTheory
/--
info: 'TopComb.isOrdinary_orbitHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrdinary_orbitHomologyTheory

#check @TopComb.singularCohomologyMap_smul_representation
/--
info: 'TopComb.singularCohomologyMap_smul_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_smul_representation

#check @TopComb.existsUnique_orbitThomClass
/--
info: 'TopComb.existsUnique_orbitThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_orbitThomClass

#check @TopComb.orbitThomClass_map
/--
info: 'TopComb.orbitThomClass_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitThomClass_map

#check @TopComb.bijective_orbitThomMap
/--
info: 'TopComb.bijective_orbitThomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitThomMap

#check @TopComb.injective_toOrbitPair_int
/--
info: 'TopComb.injective_toOrbitPair_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_toOrbitPair_int

#check @TopComb.mem_range_toOrbitPair_int
/--
info: 'TopComb.mem_range_toOrbitPair_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_toOrbitPair_int

#check @TopComb.ExcisiveClass.productWith
/--
info: 'TopComb.ExcisiveClass.productWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.productWith

#check @TopComb.injective_toOrbitPair
/--
info: 'TopComb.injective_toOrbitPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_toOrbitPair

#check @TopComb.mem_range_toOrbitPair_iff
/--
info: 'TopComb.mem_range_toOrbitPair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_toOrbitPair_iff

#check @TopComb.quasiIso_orbitComparison_prodSpace_punctured
/--
info: 'TopComb.quasiIso_orbitComparison_prodSpace_punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison_prodSpace_punctured

#check @TopComb.quasiIso_orbitComparison_thomPair
/--
info: 'TopComb.quasiIso_orbitComparison_thomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_orbitComparison_thomPair

#check @TopComb.ExcisiveClass.finiteDimensional
/--
info: 'TopComb.ExcisiveClass.finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.finiteDimensional

#check @TopComb.ExcisiveClass.finite
/--
info: 'TopComb.ExcisiveClass.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.finite

#check @TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite

#check @TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional

#check @TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite_ordinary
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finite_ordinary

#check @TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary

#check @TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite

#check @TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional

#check @TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite_ordinary
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finite_ordinary

#check @TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.bijective_of_finiteDimensional_ordinary
