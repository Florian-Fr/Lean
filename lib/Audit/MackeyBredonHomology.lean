module

import TopComb.Mackey.BredonHomology.FunctorTensor
import TopComb.Mackey.BredonHomology.OrbitDecomposition
import TopComb.Mackey.BredonHomology.OrbitRestriction
import TopComb.Mackey.BredonHomology.SimplexGenerators
import TopComb.Mackey.BredonHomology.Pairs
import TopComb.Mackey.BredonHomology.Chains
import TopComb.Mackey.BredonHomology.Projective
import TopComb.Mackey.BredonHomology.Invariance
import TopComb.Mackey.BredonHomology.PairSequence
import TopComb.Mackey.BredonHomology.Discrete
import TopComb.Mackey.BredonHomology.Theory
import TopComb.Mackey.BredonHomology.BredonTheory
import TopComb.Mackey.BredonHomology.ExcisionCondition
import TopComb.Mackey.BredonHomology.ProductSimplices
import TopComb.Mackey.BredonHomology.ChainTransfer
import TopComb.Mackey.BredonHomology.MackeyStructure
import TopComb.Mackey.BredonHomology.CochainTransfer
import TopComb.Mackey.BredonHomology.CohomologyMackeyStructure
import TopComb.Mackey.BredonHomology.ZeroDegree

/-!
# Axiom audit for Bredon homology with coefficients in a Mackey functor

`Mackey/BredonHomology/`: the tensor product of functors on finite `G`-sets and its reduction to
the transitive `G`-sets, the Bredon chains and cochains of pairs of `G`-spaces with coefficients in
a Mackey functor (T. tom Dieck, *Transformation Groups*, II (9.4), (9.5)), the axioms of an ordinary
equivariant homology and cohomology theory (II (9.1)), the transfers and the Mackey structures
(II (9.6)). Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.FunctorTensor.lift_mk
/--
info: 'TopComb.FunctorTensor.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorTensor.lift_mk

#check @TopComb.FunctorTensor.hom_ext
/--
info: 'TopComb.FunctorTensor.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorTensor.hom_ext

#check @TopComb.functorTensor
/--
info: 'TopComb.functorTensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.functorTensor

#check @TopComb.MackeyFunctor.eq_sum_orbits
/--
info: 'TopComb.MackeyFunctor.eq_sum_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.eq_sum_orbits

#check @TopComb.MackeyFunctor.tensorOrbitEquiv
/--
info: 'TopComb.MackeyFunctor.tensorOrbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.tensorOrbitEquiv

#check @TopComb.MackeyFunctor.homOrbitEquiv
/--
info: 'TopComb.MackeyFunctor.homOrbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.homOrbitEquiv

#check @TopComb.simplicialChainsEquiv
/--
info: 'TopComb.simplicialChainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialChainsEquiv

#check @TopPair.simplex_hom_ext
/--
info: 'TopPair.simplex_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.simplex_hom_ext

#check @TopComb.GSpacePair.setProd
/--
info: 'TopComb.GSpacePair.setProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.setProd

#check @TopComb.GSpacePair.fixedPair
/--
info: 'TopComb.GSpacePair.fixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.fixedPair

#check @TopComb.bredonSystem
/--
info: 'TopComb.bredonSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bredonSystem

#check @TopComb.MackeyFunctor.bredonChains
/--
info: 'TopComb.MackeyFunctor.bredonChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonChains

#check @TopComb.MackeyFunctor.bredonCochains
/--
info: 'TopComb.MackeyFunctor.bredonCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCochains

#check @TopComb.MackeyFunctor.bredonHomology
/--
info: 'TopComb.MackeyFunctor.bredonHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomology

#check @TopComb.MackeyFunctor.bredonCohomology
/--
info: 'TopComb.MackeyFunctor.bredonCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomology

#check @TopComb.bredonLift_gen
/--
info: 'TopComb.bredonLift_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bredonLift_gen

#check @TopComb.bredon_hom_ext
/--
info: 'TopComb.bredon_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bredon_hom_ext

#check @TopComb.bredonGen_d
/--
info: 'TopComb.bredonGen_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bredonGen_d

#check @TopComb.projective_orbitSystem
/--
info: 'TopComb.projective_orbitSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_orbitSystem

#check @TopComb.MackeyFunctor.isIso_bredonHomology_map
/--
info: 'TopComb.MackeyFunctor.isIso_bredonHomology_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isIso_bredonHomology_map

#check @TopComb.MackeyFunctor.isIso_bredonCohomology_map
/--
info: 'TopComb.MackeyFunctor.isIso_bredonCohomology_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isIso_bredonCohomology_map

#check @TopComb.MackeyFunctor.bredonHomology_map_eq
/--
info: 'TopComb.MackeyFunctor.bredonHomology_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomology_map_eq

#check @TopComb.MackeyFunctor.bredonCohomology_map_eq
/--
info: 'TopComb.MackeyFunctor.bredonCohomology_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomology_map_eq

#check @TopComb.MackeyFunctor.isIso_bredonHomology_excision
/--
info: 'TopComb.MackeyFunctor.isIso_bredonHomology_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isIso_bredonHomology_excision

#check @TopComb.MackeyFunctor.isIso_bredonCohomology_excision
/--
info: 'TopComb.MackeyFunctor.isIso_bredonCohomology_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isIso_bredonCohomology_excision

#check @TopComb.MackeyFunctor.shortExact_bredonSequence
/--
info: 'TopComb.MackeyFunctor.shortExact_bredonSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.shortExact_bredonSequence

#check @TopComb.MackeyFunctor.shortExact_bredonCosequence
/--
info: 'TopComb.MackeyFunctor.shortExact_bredonCosequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.shortExact_bredonCosequence

#check @TopComb.MackeyFunctor.bredonδ
/--
info: 'TopComb.MackeyFunctor.bredonδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonδ

#check @TopComb.MackeyFunctor.bredonCoδ
/--
info: 'TopComb.MackeyFunctor.bredonCoδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCoδ

#check @TopComb.MackeyFunctor.isZero_bredonHomology_discrete
/--
info: 'TopComb.MackeyFunctor.isZero_bredonHomology_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isZero_bredonHomology_discrete

#check @TopComb.MackeyFunctor.isZero_bredonCohomology_discrete
/--
info: 'TopComb.MackeyFunctor.isZero_bredonCohomology_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isZero_bredonCohomology_discrete

#check @TopComb.EquivariantHomologyTheory.MackeyStructure.mackeyFunctor
/--
info: 'TopComb.EquivariantHomologyTheory.MackeyStructure.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.MackeyStructure.mackeyFunctor

#check @TopComb.EquivariantCohomologyTheory.MackeyStructure.mackeyFunctor
/--
info: 'TopComb.EquivariantCohomologyTheory.MackeyStructure.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.MackeyStructure.mackeyFunctor

#check @TopComb.MackeyFunctor.bredonHomologyTheory
/--
info: 'TopComb.MackeyFunctor.bredonHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomologyTheory

#check @TopComb.MackeyFunctor.isOrdinary_bredonHomologyTheory
/--
info: 'TopComb.MackeyFunctor.isOrdinary_bredonHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isOrdinary_bredonHomologyTheory

#check @TopComb.MackeyFunctor.bredonCohomologyTheory
/--
info: 'TopComb.MackeyFunctor.bredonCohomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomologyTheory

#check @TopComb.MackeyFunctor.isOrdinary_bredonCohomologyTheory
/--
info: 'TopComb.MackeyFunctor.isOrdinary_bredonCohomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isOrdinary_bredonCohomologyTheory

#check @TopComb.EquivariantHomologyTheory.subsingleton_point_of_excision
/--
info: 'TopComb.EquivariantHomologyTheory.subsingleton_point_of_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.subsingleton_point_of_excision

#check @TopComb.MackeyFunctor.prodClassLift_class
/--
info: 'TopComb.MackeyFunctor.prodClassLift_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.prodClassLift_class

#check @TopComb.MackeyFunctor.chainTransfer_class
/--
info: 'TopComb.MackeyFunctor.chainTransfer_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.chainTransfer_class

#check @TopComb.MackeyFunctor.chainTransfer_mackey
/--
info: 'TopComb.MackeyFunctor.chainTransfer_mackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.chainTransfer_mackey

#check @TopComb.MackeyFunctor.map_chainTransfer_add
/--
info: 'TopComb.MackeyFunctor.map_chainTransfer_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.map_chainTransfer_add

#check @TopComb.MackeyFunctor.homologyTransfer_δ
/--
info: 'TopComb.MackeyFunctor.homologyTransfer_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.homologyTransfer_δ

#check @TopComb.MackeyFunctor.bredonHomologyMackeyStructure
/--
info: 'TopComb.MackeyFunctor.bredonHomologyMackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomologyMackeyStructure

#check @TopComb.MackeyFunctor.cochainTransfer_value
/--
info: 'TopComb.MackeyFunctor.cochainTransfer_value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.cochainTransfer_value

#check @TopComb.MackeyFunctor.cochainTransfer_mackey
/--
info: 'TopComb.MackeyFunctor.cochainTransfer_mackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.cochainTransfer_mackey

#check @TopComb.MackeyFunctor.cochainTransfer_map_add
/--
info: 'TopComb.MackeyFunctor.cochainTransfer_map_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.cochainTransfer_map_add

#check @TopComb.MackeyFunctor.cohomologyTransfer_δ
/--
info: 'TopComb.MackeyFunctor.cohomologyTransfer_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.cohomologyTransfer_δ

#check @TopComb.MackeyFunctor.bredonCohomologyMackeyStructure
/--
info: 'TopComb.MackeyFunctor.bredonCohomologyMackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomologyMackeyStructure

#check @TopComb.MackeyFunctor.bredonHomologyZeroNatEquiv
/--
info: 'TopComb.MackeyFunctor.bredonHomologyZeroNatEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomologyZeroNatEquiv

#check @TopComb.MackeyFunctor.bredonCohomologyZeroNatEquiv
/--
info: 'TopComb.MackeyFunctor.bredonCohomologyZeroNatEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomologyZeroNatEquiv

#check @TopComb.MackeyFunctor.bredonHomologyDiscreteEquiv_push
/--
info: 'TopComb.MackeyFunctor.bredonHomologyDiscreteEquiv_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonHomologyDiscreteEquiv_push

#check @TopComb.MackeyFunctor.bredonCohomologyDiscreteEquiv_pull
/--
info: 'TopComb.MackeyFunctor.bredonCohomologyDiscreteEquiv_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bredonCohomologyDiscreteEquiv_pull
