module

import TopComb.Morse.Algebraic
import TopComb.Morse.AlgebraicComplex
import TopComb.Morse.AlgebraicDecomposition
import TopComb.Morse.AlgebraicCochain
import TopComb.Morse.AlgebraicPoset

/-! # Axiom audit of algebraic Morse theory

Prints the main definitions and results of the modules `Morse/Algebraic*.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/AlgebraicMorse.lean`. -/

#check TopComb.AlgebraicMorse.weight
/--
info: 'TopComb.AlgebraicMorse.weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.weight

#check TopComb.AlgebraicMorse.exists_weight_ne_zero
/--
info: 'TopComb.AlgebraicMorse.exists_weight_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.exists_weight_ne_zero

#check TopComb.PosetMatching.WeightedStep
/--
info: 'TopComb.PosetMatching.WeightedStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.WeightedStep

#check TopComb.PosetMatching.IsMorse
/--
info: 'TopComb.PosetMatching.IsMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse

#check TopComb.PosetMatching.WeightedStep.step
/--
info: 'TopComb.PosetMatching.WeightedStep.step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.WeightedStep.step

#check TopComb.PosetMatching.IsMorse.of_finite
/--
info: 'TopComb.PosetMatching.IsMorse.of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.of_finite

#check TopComb.PosetMatching.IsAlternatingPath
/--
info: 'TopComb.PosetMatching.IsAlternatingPath' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAlternatingPath

#check TopComb.PosetMatching.pathWeight
/--
info: 'TopComb.PosetMatching.pathWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pathWeight

#check TauCeti.LinearSpecialContraction.copy
/--
info: 'TauCeti.LinearSpecialContraction.copy' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.LinearSpecialContraction.copy

#check TopComb.PosetMatching.down
/--
info: 'TopComb.PosetMatching.down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.down

#check TopComb.PosetMatching.matchedHomotopy
/--
info: 'TopComb.PosetMatching.matchedHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.matchedHomotopy

#check TopComb.PosetMatching.matchedPart
/--
info: 'TopComb.PosetMatching.matchedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.matchedPart

#check TopComb.PosetMatching.criticalIncl
/--
info: 'TopComb.PosetMatching.criticalIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.criticalIncl

#check TopComb.PosetMatching.criticalProj
/--
info: 'TopComb.PosetMatching.criticalProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.criticalProj

#check TopComb.PosetMatching.matchedContraction
/--
info: 'TopComb.PosetMatching.matchedContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.matchedContraction

#check TopComb.PosetMatching.morseSeries
/--
info: 'TopComb.PosetMatching.morseSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.morseSeries

#check TopComb.PosetMatching.morseDifferential
/--
info: 'TopComb.PosetMatching.morseDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.morseDifferential

#check TopComb.PosetMatching.IsMorse.exists_pow_apply_eq_zero
/--
info: 'TopComb.PosetMatching.IsMorse.exists_pow_apply_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.exists_pow_apply_eq_zero

#check TopComb.PosetMatching.IsMorse.contraction
/--
info: 'TopComb.PosetMatching.IsMorse.contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.contraction

#check TopComb.PosetMatching.IsMorse.morseSeries_apply
/--
info: 'TopComb.PosetMatching.IsMorse.morseSeries_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseSeries_apply

#check TopComb.PosetMatching.IsMorse.finite_isAlternatingPath_critical
/--
info: 'TopComb.PosetMatching.IsMorse.finite_isAlternatingPath_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.finite_isAlternatingPath_critical

#check TopComb.PosetMatching.IsMorse.finite_isAlternatingPath
/--
info: 'TopComb.PosetMatching.IsMorse.finite_isAlternatingPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.finite_isAlternatingPath

#check TopComb.PosetMatching.IsMorse.morseDifferential_apply
/--
info: 'TopComb.PosetMatching.IsMorse.morseDifferential_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseDifferential_apply

#check TopComb.PosetMatching.IsMorse.morseDifferential_single
/--
info: 'TopComb.PosetMatching.IsMorse.morseDifferential_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseDifferential_single

#check TopComb.PosetMatching.IsMorse.morseDifferential_apply_of_forall_eq_nil
/--
info: 'TopComb.PosetMatching.IsMorse.morseDifferential_apply_of_forall_eq_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseDifferential_apply_of_forall_eq_nil

#check TopComb.PosetMatching.IsMorse.homotopy_eq
/--
info: 'TopComb.PosetMatching.IsMorse.homotopy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homotopy_eq

#check TopComb.PosetMatching.comp_matchedHomotopy
/--
info: 'TopComb.PosetMatching.comp_matchedHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.comp_matchedHomotopy

#check TopComb.PosetMatching.IsMorse.eq_contraction_proj
/--
info: 'TopComb.PosetMatching.IsMorse.eq_contraction_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.eq_contraction_proj

#check TopComb.PosetMatching.IsMorse.morseDifferential_eq_proj_comp
/--
info: 'TopComb.PosetMatching.IsMorse.morseDifferential_eq_proj_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseDifferential_eq_proj_comp

#check TopComb.PosetMatching.IsMorse.morseDifferential_eq_of_proj
/--
info: 'TopComb.PosetMatching.IsMorse.morseDifferential_eq_of_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseDifferential_eq_of_proj

#check TopComb.AlgebraicMorse.component
/--
info: 'TopComb.AlgebraicMorse.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.component

#check TopComb.AlgebraicMorse.mapDomain_comapDomain_of_forall
/--
info: 'TopComb.AlgebraicMorse.mapDomain_comapDomain_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.mapDomain_comapDomain_of_forall

#check TopComb.AlgebraicMorse.IsDifferential
/--
info: 'TopComb.AlgebraicMorse.IsDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.IsDifferential

#check TopComb.AlgebraicMorse.freeComplex
/--
info: 'TopComb.AlgebraicMorse.freeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.freeComplex

#check TopComb.AlgebraicMorse.freeComplexMap
/--
info: 'TopComb.AlgebraicMorse.freeComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.freeComplexMap

#check TopComb.AlgebraicMorse.freeComplexHomotopy
/--
info: 'TopComb.AlgebraicMorse.freeComplexHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.freeComplexHomotopy

#check TopComb.AlgebraicMorse.totalDifferential
/--
info: 'TopComb.AlgebraicMorse.totalDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.totalDifferential

#check TopComb.AlgebraicMorse.weight_totalDifferential
/--
info: 'TopComb.AlgebraicMorse.weight_totalDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.weight_totalDifferential

#check TopComb.AlgebraicMorse.totalDifferential_eq
/--
info: 'TopComb.AlgebraicMorse.totalDifferential_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.totalDifferential_eq

#check TopComb.AlgebraicMorse.isoFreeComplex
/--
info: 'TopComb.AlgebraicMorse.isoFreeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.isoFreeComplex

#check TopComb.PosetMatching.IsMorse.of_isAcyclic
/--
info: 'TopComb.PosetMatching.IsMorse.of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.of_isAcyclic

#check TopComb.PosetMatching.IsMorse.isDifferential_morseDifferential
/--
info: 'TopComb.PosetMatching.IsMorse.isDifferential_morseDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.isDifferential_morseDifferential

#check TopComb.PosetMatching.IsMorse.morseComplex
/--
info: 'TopComb.PosetMatching.IsMorse.morseComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseComplex

#check TopComb.PosetMatching.IsMorse.morseComplex_d_apply
/--
info: 'TopComb.PosetMatching.IsMorse.morseComplex_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseComplex_d_apply

#check TopComb.PosetMatching.IsMorse.homotopyEquiv
/--
info: 'TopComb.PosetMatching.IsMorse.homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homotopyEquiv

#check TopComb.PosetMatching.IsMorse.homologyIso
/--
info: 'TopComb.PosetMatching.IsMorse.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homologyIso

#check TopComb.PosetMatching.IsMorse.isZero_homology
/--
info: 'TopComb.PosetMatching.IsMorse.isZero_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.isZero_homology

#check TopComb.PosetMatching.IsMorse.homologyIsoFree
/--
info: 'TopComb.PosetMatching.IsMorse.homologyIsoFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homologyIsoFree

#check TopComb.PosetMatching.IsMorse.homotopyEquivOfBasis
/--
info: 'TopComb.PosetMatching.IsMorse.homotopyEquivOfBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homotopyEquivOfBasis

#check TopComb.PosetMatching.IsMorse.homologyIsoOfBasis
/--
info: 'TopComb.PosetMatching.IsMorse.homologyIsoOfBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homologyIsoOfBasis

#check TopComb.PosetMatching.pairDeg
/--
info: 'TopComb.PosetMatching.pairDeg' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairDeg

#check TopComb.PosetMatching.pairDifferential
/--
info: 'TopComb.PosetMatching.pairDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairDifferential

#check TopComb.PosetMatching.pairComplex
/--
info: 'TopComb.PosetMatching.pairComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairComplex

#check TopComb.PosetMatching.pairIncl
/--
info: 'TopComb.PosetMatching.pairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairIncl

#check TopComb.PosetMatching.upperCoeff
/--
info: 'TopComb.PosetMatching.upperCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.upperCoeff

#check TopComb.PosetMatching.IsMorse.pairProj
/--
info: 'TopComb.PosetMatching.IsMorse.pairProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.pairProj

#check TopComb.PosetMatching.IsMorse.homotopy_up
/--
info: 'TopComb.PosetMatching.IsMorse.homotopy_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.homotopy_up

#check TopComb.PosetMatching.IsMorse.incl_proj_add_pairIncl_pairProj
/--
info: 'TopComb.PosetMatching.IsMorse.incl_proj_add_pairIncl_pairProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.incl_proj_add_pairIncl_pairProj

#check TopComb.PosetMatching.IsMorse.bicone
/--
info: 'TopComb.PosetMatching.IsMorse.bicone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.bicone

#check TopComb.PosetMatching.IsMorse.isBilimitBicone
/--
info: 'TopComb.PosetMatching.IsMorse.isBilimitBicone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.isBilimitBicone

#check TopComb.PosetMatching.IsMorse.isoBiprod
/--
info: 'TopComb.PosetMatching.IsMorse.isoBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.isoBiprod

#check TopComb.PosetMatching.pairGenerator
/--
info: 'TopComb.PosetMatching.pairGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairGenerator

#check TopComb.PosetMatching.pairAtomMap
/--
info: 'TopComb.PosetMatching.pairAtomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairAtomMap

#check TopComb.PosetMatching.pairCofan
/--
info: 'TopComb.PosetMatching.pairCofan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairCofan

#check TopComb.PosetMatching.pairDescElt
/--
info: 'TopComb.PosetMatching.pairDescElt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairDescElt

#check TopComb.PosetMatching.pairDescLin
/--
info: 'TopComb.PosetMatching.pairDescLin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairDescLin

#check TopComb.PosetMatching.pairDesc
/--
info: 'TopComb.PosetMatching.pairDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairDesc

#check TopComb.PosetMatching.pairComplex_hom_ext
/--
info: 'TopComb.PosetMatching.pairComplex_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairComplex_hom_ext

#check TopComb.PosetMatching.double_hom_ext
/--
info: 'TopComb.PosetMatching.double_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.double_hom_ext

#check TopComb.PosetMatching.isColimitPairCofan
/--
info: 'TopComb.PosetMatching.isColimitPairCofan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isColimitPairCofan

#check TopComb.AlgebraicMorse.reindex
/--
info: 'TopComb.AlgebraicMorse.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.reindex

#check TopComb.AlgebraicMorse.freeComplexIsoReindex
/--
info: 'TopComb.AlgebraicMorse.freeComplexIsoReindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.freeComplexIsoReindex

#check TopComb.PosetMatching.dual
/--
info: 'TopComb.PosetMatching.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.dual

#check TopComb.PosetMatching.dualCriticalEquiv
/--
info: 'TopComb.PosetMatching.dualCriticalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.dualCriticalEquiv

#check TopComb.PosetMatching.dual_step
/--
info: 'TopComb.PosetMatching.dual_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.dual_step

#check TopComb.PosetMatching.IsAcyclic.dual
/--
info: 'TopComb.PosetMatching.IsAcyclic.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.dual

#check TopComb.PosetMatching.IsCoMorse
/--
info: 'TopComb.PosetMatching.IsCoMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse

#check TopComb.PosetMatching.IsCoMorse.of_isAcyclic
/--
info: 'TopComb.PosetMatching.IsCoMorse.of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.of_isAcyclic

#check TopComb.PosetMatching.finsum_pathWeight_dual
/--
info: 'TopComb.PosetMatching.finsum_pathWeight_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.finsum_pathWeight_dual

#check TopComb.PosetMatching.coMorseDifferential
/--
info: 'TopComb.PosetMatching.coMorseDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.coMorseDifferential

#check TopComb.PosetMatching.IsCoMorse.morseDifferential_apply
/--
info: 'TopComb.PosetMatching.IsCoMorse.morseDifferential_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.morseDifferential_apply

#check TopComb.PosetMatching.IsCoMorse.finite_isAlternatingPath
/--
info: 'TopComb.PosetMatching.IsCoMorse.finite_isAlternatingPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.finite_isAlternatingPath

#check TopComb.PosetMatching.IsCoMorse.morseComplex
/--
info: 'TopComb.PosetMatching.IsCoMorse.morseComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.morseComplex

#check TopComb.PosetMatching.IsCoMorse.morseComplex_d_apply
/--
info: 'TopComb.PosetMatching.IsCoMorse.morseComplex_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.morseComplex_d_apply

#check TopComb.PosetMatching.IsCoMorse.morseComplexIso
/--
info: 'TopComb.PosetMatching.IsCoMorse.morseComplexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.morseComplexIso

#check TopComb.PosetMatching.IsCoMorse.homotopyEquiv
/--
info: 'TopComb.PosetMatching.IsCoMorse.homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.homotopyEquiv

#check TopComb.PosetMatching.IsCoMorse.isoBiprod
/--
info: 'TopComb.PosetMatching.IsCoMorse.isoBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.isoBiprod

#check TopComb.PosetMatching.IsCoMorse.homologyIso
/--
info: 'TopComb.PosetMatching.IsCoMorse.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.homologyIso

#check TopComb.PosetMatching.IsCoMorse.isZero_homology
/--
info: 'TopComb.PosetMatching.IsCoMorse.isZero_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.isZero_homology

#check TopComb.PosetMatching.IsCoMorse.homotopyEquivOfBasis
/--
info: 'TopComb.PosetMatching.IsCoMorse.homotopyEquivOfBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.homotopyEquivOfBasis

#check TopComb.AlgebraicMorse.WeightPoset
/--
info: 'TopComb.AlgebraicMorse.WeightPoset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.WeightPoset

#check TopComb.AlgebraicMorse.WeightPoset.rank
/--
info: 'TopComb.AlgebraicMorse.WeightPoset.rank' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.WeightPoset.rank

#check TopComb.AlgebraicMorse.WeightPoset.covBy_iff
/--
info: 'TopComb.AlgebraicMorse.WeightPoset.covBy_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.WeightPoset.covBy_iff

#check TopComb.AlgebraicMorse.WeightPoset.isAcyclic_iff
/--
info: 'TopComb.AlgebraicMorse.WeightPoset.isAcyclic_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.WeightPoset.isAcyclic_iff

#check TopComb.AlgebraicMorse.sigmaFiberEquiv
/--
info: 'TopComb.AlgebraicMorse.sigmaFiberEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.sigmaFiberEquiv

#check TopComb.AlgebraicMorse.finsum_single_apply
/--
info: 'TopComb.AlgebraicMorse.finsum_single_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicMorse.finsum_single_apply

#check TopComb.PosetMatching.isAlternatingPath_ofFn
/--
info: 'TopComb.PosetMatching.isAlternatingPath_ofFn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAlternatingPath_ofFn

#check TopComb.PosetMatching.pathWeight_mul_prod
/--
info: 'TopComb.PosetMatching.pathWeight_mul_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pathWeight_mul_prod

#check TopComb.PosetMatching.pathWeight_rescale
/--
info: 'TopComb.PosetMatching.pathWeight_rescale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pathWeight_rescale

#check TopComb.PosetMatching.IsMorse.morseComplex_d_single
/--
info: 'TopComb.PosetMatching.IsMorse.morseComplex_d_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.morseComplex_d_single

#check TopComb.PosetMatching.doubleCongr
/--
info: 'TopComb.PosetMatching.doubleCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.doubleCongr

#check TopComb.PosetMatching.IsMorse.isoBiprodSigma
/--
info: 'TopComb.PosetMatching.IsMorse.isoBiprodSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsMorse.isoBiprodSigma

#check TopComb.PosetMatching.dualLowerEquiv
/--
info: 'TopComb.PosetMatching.dualLowerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.dualLowerEquiv

#check TopComb.PosetMatching.IsCoMorse.isoBiprodSigma
/--
info: 'TopComb.PosetMatching.IsCoMorse.isoBiprodSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCoMorse.isoBiprodSigma
