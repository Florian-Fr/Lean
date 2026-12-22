module

import TopComb.Cohomology.SpherePeriod

/-! Integral periodicity and the orientation character, tom Dieck III (4.44). -/

#check @TopComb.SpherePeriod.IsPeriod
/--
info: 'TopComb.SpherePeriod.IsPeriod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod

#check @TopComb.SpherePeriod.Acyclic
/--
info: 'TopComb.SpherePeriod.Acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Acyclic

#check @TopComb.SpherePeriod.acyclic_projective
/--
info: 'TopComb.SpherePeriod.acyclic_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.acyclic_projective

#check @TopComb.SpherePeriod.Acyclic.of_iso
/--
info: 'TopComb.SpherePeriod.Acyclic.of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Acyclic.of_iso

#check @TopComb.SpherePeriod.isPeriod_unit
/--
info: 'TopComb.SpherePeriod.isPeriod_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.isPeriod_unit

#check @TopComb.SpherePeriod.IsPeriod.map
/--
info: 'TopComb.SpherePeriod.IsPeriod.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.map

#check @TopComb.SpherePeriod.IsPeriod.iso
/--
info: 'TopComb.SpherePeriod.IsPeriod.iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.iso

#check @TopComb.SpherePeriod.IsPeriod.connect
/--
info: 'TopComb.SpherePeriod.IsPeriod.connect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.connect

#check @TopComb.SpherePeriod.IsPeriod.quotient
/--
info: 'TopComb.SpherePeriod.IsPeriod.quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.quotient

#check @TopComb.SpherePeriod.acyclic_quotient
/--
info: 'TopComb.SpherePeriod.acyclic_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.acyclic_quotient

#check @TopComb.SpherePeriod.boundaries
/--
info: 'TopComb.SpherePeriod.boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.boundaries

#check @TopComb.SpherePeriod.homologySequence
/--
info: 'TopComb.SpherePeriod.homologySequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.homologySequence

#check @TopComb.SpherePeriod.homologySequence_exact
/--
info: 'TopComb.SpherePeriod.homologySequence_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.homologySequence_exact

#check @TopComb.SpherePeriod.cycleSequence
/--
info: 'TopComb.SpherePeriod.cycleSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.cycleSequence

#check @TopComb.SpherePeriod.cycleSequence_exact
/--
info: 'TopComb.SpherePeriod.cycleSequence_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.cycleSequence_exact

#check @TopComb.SpherePeriod.free_boundaries
/--
info: 'TopComb.SpherePeriod.free_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.free_boundaries

#check @TopComb.SpherePeriod.boundaryIso
/--
info: 'TopComb.SpherePeriod.boundaryIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.boundaryIso

#check @TopComb.SpherePeriod.free_oriented
/--
info: 'TopComb.SpherePeriod.free_oriented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.free_oriented

#check @TopComb.SpherePeriod.Oriented
/--
info: 'TopComb.SpherePeriod.Oriented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented

#check @TopComb.SpherePeriod.Oriented.top_acyclic
/--
info: 'TopComb.SpherePeriod.Oriented.top_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.top_acyclic

#check @TopComb.SpherePeriod.Oriented.initial
/--
info: 'TopComb.SpherePeriod.Oriented.initial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.initial

#check @TopComb.SpherePeriod.Oriented.lift
/--
info: 'TopComb.SpherePeriod.Oriented.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.lift

#check @TopComb.SpherePeriod.Oriented.lift_period
/--
info: 'TopComb.SpherePeriod.Oriented.lift_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.lift_period

#check @TopComb.SpherePeriod.Oriented.euler
/--
info: 'TopComb.SpherePeriod.Oriented.euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.euler

#check @TopComb.SpherePeriod.Oriented.euler_period
/--
info: 'TopComb.SpherePeriod.Oriented.euler_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Oriented.euler_period

#check @TopComb.SpherePeriod.IsPeriod.multiply
/--
info: 'TopComb.SpherePeriod.IsPeriod.multiply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.multiply

#check @TopComb.SpherePeriod.IsPeriod.cyclic
/--
info: 'TopComb.SpherePeriod.IsPeriod.cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.cyclic

#check @TopComb.SpherePeriod.IsPeriod.cyclic_one
/--
info: 'TopComb.SpherePeriod.IsPeriod.cyclic_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.cyclic_one

#check @TopComb.SpherePeriod.IsPeriod.order
/--
info: 'TopComb.SpherePeriod.IsPeriod.order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.order

#check @TopComb.SpherePeriod.IsPeriod.generates
/--
info: 'TopComb.SpherePeriod.IsPeriod.generates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.generates

#check @TopComb.SpherePeriod.IsPeriod.tateEquiv
/--
info: 'TopComb.SpherePeriod.IsPeriod.tateEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.tateEquiv

#check @TopComb.SpherePeriod.IsPeriod.groupEquiv
/--
info: 'TopComb.SpherePeriod.IsPeriod.groupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.groupEquiv

#check @TopComb.SpherePeriod.IsPeriod.groupCyclic
/--
info: 'TopComb.SpherePeriod.IsPeriod.groupCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.groupCyclic

#check @TopComb.SpherePeriod.IsPeriod.groupCyclic_one
/--
info: 'TopComb.SpherePeriod.IsPeriod.groupCyclic_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.groupCyclic_one

#check @TopComb.SpherePeriod.underlying
/--
info: 'TopComb.SpherePeriod.underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.underlying

#check @TopComb.SpherePeriod.act
/--
info: 'TopComb.SpherePeriod.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.act

#check @TopComb.SpherePeriod.forgetComplex
/--
info: 'TopComb.SpherePeriod.forgetComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.forgetComplex

#check @TopComb.SpherePeriod.action
/--
info: 'TopComb.SpherePeriod.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.action

#check @TopComb.SpherePeriod.forgetIso
/--
info: 'TopComb.SpherePeriod.forgetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.forgetIso

#check @TopComb.SpherePeriod.forgetIso_natural
/--
info: 'TopComb.SpherePeriod.forgetIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.forgetIso_natural

#check @TopComb.SpherePeriod.repIso
/--
info: 'TopComb.SpherePeriod.repIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.repIso

#check @TopComb.SpherePeriod.homologyIso
/--
info: 'TopComb.SpherePeriod.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.homologyIso

#check @TopComb.SpherePeriod.ordinary
/--
info: 'TopComb.SpherePeriod.ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.ordinary

#check @TopComb.SpherePeriod.ordinary_natural
/--
info: 'TopComb.SpherePeriod.ordinary_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.ordinary_natural

#check @TopComb.SpherePeriod.singular
/--
info: 'TopComb.SpherePeriod.singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.singular

#check @TopComb.SpherePeriod.singular_natural
/--
info: 'TopComb.SpherePeriod.singular_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.singular_natural

#check @TopComb.SpherePeriod.equivariantComparison
/--
info: 'TopComb.SpherePeriod.equivariantComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.equivariantComparison

#check @TopComb.SpherePeriod.augmentation
/--
info: 'TopComb.SpherePeriod.augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.augmentation

#check @TopComb.SpherePeriod.orientation
/--
info: 'TopComb.SpherePeriod.orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.orientation

#check @TopComb.SpherePeriod.Sphere
/--
info: 'TopComb.SpherePeriod.Sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Sphere

#check @TopComb.SpherePeriod.projective_chains
/--
info: 'TopComb.SpherePeriod.projective_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.projective_chains

#check @TopComb.SpherePeriod.bounded_chains
/--
info: 'TopComb.SpherePeriod.bounded_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.bounded_chains

#check @TopComb.SpherePeriod.resolution
/--
info: 'TopComb.SpherePeriod.resolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.resolution

#check @TopComb.SpherePeriod.euler
/--
info: 'TopComb.SpherePeriod.euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.euler

#check @TopComb.SpherePeriod.periodicity
/--
info: 'TopComb.SpherePeriod.periodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.periodicity

#check @TopComb.SpherePeriod.H
/--
info: 'TopComb.SpherePeriod.H' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.H

#check @TopComb.SpherePeriod.Coh
/--
info: 'TopComb.SpherePeriod.Coh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.Coh

#check @TopComb.SpherePeriod.lift_character
/--
info: 'TopComb.SpherePeriod.lift_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.lift_character

#check @TopComb.SpherePeriod.free_homology
/--
info: 'TopComb.SpherePeriod.free_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.free_homology

#check @TopComb.SpherePeriod.detect
/--
info: 'TopComb.SpherePeriod.detect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.detect

#check @TopComb.SpherePeriod.homology_rank_eq
/--
info: 'TopComb.SpherePeriod.homology_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.homology_rank_eq

#check @TopComb.SpherePeriod.PreservesOrientation
/--
info: 'TopComb.SpherePeriod.PreservesOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.PreservesOrientation

#check @TopComb.SpherePeriod.CohSphere
/--
info: 'TopComb.SpherePeriod.CohSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.CohSphere

#check @TopComb.SpherePeriod.CohSphere.free
/--
info: 'TopComb.SpherePeriod.CohSphere.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.CohSphere.free

#check @TopComb.SpherePeriod.CohSphere.fixed
/--
info: 'TopComb.SpherePeriod.CohSphere.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.CohSphere.fixed

#check @TopComb.SpherePeriod.CohSphere.zero
/--
info: 'TopComb.SpherePeriod.CohSphere.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.CohSphere.zero

#check @TopComb.SpherePeriod.CohSphere.sphere
/--
info: 'TopComb.SpherePeriod.CohSphere.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.CohSphere.sphere

#check @TopComb.SpherePeriod.finite_homology
/--
info: 'TopComb.SpherePeriod.finite_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.finite_homology

#check @TopComb.SpherePeriod.tr
/--
info: 'TopComb.SpherePeriod.tr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.tr

#check @TopComb.SpherePeriod.tr_iso
/--
info: 'TopComb.SpherePeriod.tr_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.tr_iso

#check @TopComb.SpherePeriod.tr_zero
/--
info: 'TopComb.SpherePeriod.tr_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.tr_zero

#check @TopComb.SpherePeriod.tr_unit
/--
info: 'TopComb.SpherePeriod.tr_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.tr_unit

#check @TopComb.SpherePeriod.tr_exact
/--
info: 'TopComb.SpherePeriod.tr_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.tr_exact

#check @TopComb.SpherePeriod.action_eq_trace
/--
info: 'TopComb.SpherePeriod.action_eq_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.action_eq_trace

#check @TopComb.SpherePeriod.top_trace
/--
info: 'TopComb.SpherePeriod.top_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.top_trace

#check @TopComb.SpherePeriod.cellular_trace
/--
info: 'TopComb.SpherePeriod.cellular_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.cellular_trace

#check @TopComb.SpherePeriod.translation_degree
/--
info: 'TopComb.SpherePeriod.translation_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.translation_degree

#check @TopComb.SpherePeriod.preserves_of_free
/--
info: 'TopComb.SpherePeriod.preserves_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.preserves_of_free

#check @TopComb.SpherePeriod.card_two_of_even
/--
info: 'TopComb.SpherePeriod.card_two_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.card_two_of_even

#check @TopComb.SpherePeriod.toBase
/--
info: 'TopComb.SpherePeriod.toBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.toBase

#check @TopComb.SpherePeriod.IsPeriod.baseEquiv
/--
info: 'TopComb.SpherePeriod.IsPeriod.baseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.baseEquiv

#check @TopComb.SpherePeriod.IsPeriod.baseCyclic
/--
info: 'TopComb.SpherePeriod.IsPeriod.baseCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.baseCyclic

#check @TopComb.SpherePeriod.IsPeriod.baseCyclic_one
/--
info: 'TopComb.SpherePeriod.IsPeriod.baseCyclic_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.IsPeriod.baseCyclic_one

#check @TopComb.SpherePeriod.baseEuler
/--
info: 'TopComb.SpherePeriod.baseEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.baseEuler

#check @TopComb.SpherePeriod.baseEuler_generator
/--
info: 'TopComb.SpherePeriod.baseEuler_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.baseEuler_generator

#check @TopComb.SpherePeriod.baseEuler_order
/--
info: 'TopComb.SpherePeriod.baseEuler_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.baseEuler_order

#check @TopComb.SpherePeriod.periodicity_cohomology
/--
info: 'TopComb.SpherePeriod.periodicity_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.periodicity_cohomology

#check @TopComb.SpherePeriod.sphereOfFree
/--
info: 'TopComb.SpherePeriod.sphereOfFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpherePeriod.sphereOfFree
