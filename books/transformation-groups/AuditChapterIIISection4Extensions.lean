module

import TomDieck.ChapterIII.Section4ExercisesExtensions
import TomDieck.ChapterIII.Section4PeriodicityPairs

/-! Axiom audit for the Exercises (4.45) 1 and 3 and for (4.7), (4.8), (4.9) for pairs and finite
cyclic groups in tom Dieck, *Transformation Groups*, Chapter III, Section 4. Run with
`lake env lean -DwarningAsError=true AuditChapterIIISection4Extensions.lean`. -/

#check @TomDieck.sphereChains
/--
info: 'TomDieck.sphereChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.sphereChains

#check @TomDieck.isZero_sphereChains
/--
info: 'TomDieck.isZero_sphereChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isZero_sphereChains

#check @TomDieck.sphereInclusion
/--
info: 'TomDieck.sphereInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.sphereInclusion

#check @TomDieck.sphereAugmentation
/--
info: 'TomDieck.sphereAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.sphereAugmentation

#check @TomDieck.exercise_III_4_45_1_exact
/--
info: 'TomDieck.exercise_III_4_45_1_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_1_exact

#check @TomDieck.exercise_III_4_45_1
/--
info: 'TomDieck.exercise_III_4_45_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_1

#check @TomDieck.exercise_III_4_45_1_cocycle
/--
info: 'TomDieck.exercise_III_4_45_1_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_1_cocycle

#check @TomDieck.SemidirectRing
/--
info: 'TomDieck.SemidirectRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.SemidirectRing

#check @TomDieck.semidirectRestriction
/--
info: 'TomDieck.semidirectRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.semidirectRestriction

#check @TomDieck.SemidirectGenerators
/--
info: 'TomDieck.SemidirectGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.SemidirectGenerators

#check @TomDieck.card_cyclic
/--
info: 'TomDieck.card_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.card_cyclic

#check @TomDieck.semidirectRestriction_eq
/--
info: 'TomDieck.semidirectRestriction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.semidirectRestriction_eq

#check @TomDieck.exercise_III_4_45_3_dvd
/--
info: 'TomDieck.exercise_III_4_45_3_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_dvd

#check @TomDieck.exercise_III_4_45_3_generators
/--
info: 'TomDieck.exercise_III_4_45_3_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_generators

#check @TomDieck.SemidirectGenerators.eq
/--
info: 'TomDieck.SemidirectGenerators.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.SemidirectGenerators.eq

#check @TomDieck.SemidirectGenerators.isExteriorPolynomial
/--
info: 'TomDieck.SemidirectGenerators.isExteriorPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.SemidirectGenerators.isExteriorPolynomial

#check @TomDieck.exercise_III_4_45_3_ring
/--
info: 'TomDieck.exercise_III_4_45_3_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_ring

#check @TomDieck.exercise_III_4_45_3_even
/--
info: 'TomDieck.exercise_III_4_45_3_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_even

#check @TomDieck.exercise_III_4_45_3_reduced
/--
info: 'TomDieck.exercise_III_4_45_3_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_reduced

#check @TomDieck.SemidirectGenerators.eta_eq
/--
info: 'TomDieck.SemidirectGenerators.eta_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.SemidirectGenerators.eta_eq

#check @TomDieck.exercise_III_4_45_3_eta
/--
info: 'TomDieck.exercise_III_4_45_3_eta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_eta

#check @TomDieck.exercise_III_4_45_3_base
/--
info: 'TomDieck.exercise_III_4_45_3_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_base

#check @TomDieck.exercise_III_4_45_3
/--
info: 'TomDieck.exercise_III_4_45_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3

#check @TomDieck.exercise_III_4_45_3_graded
/--
info: 'TomDieck.exercise_III_4_45_3_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_graded

#check @TomDieck.display_III_4_3_cyclic_pair
/--
info: 'TomDieck.display_III_4_3_cyclic_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_3_cyclic_pair

#check @TomDieck.lemma_III_4_7_cyclic_pair
/--
info: 'TomDieck.lemma_III_4_7_cyclic_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_III_4_7_cyclic_pair

#check @TomDieck.proposition_III_4_8_cyclic_pair
/--
info: 'TomDieck.proposition_III_4_8_cyclic_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_8_cyclic_pair

#check @TomDieck.proposition_III_4_9_cyclic_pair_prime
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_prime

#check @TomDieck.proposition_III_4_9_cyclic_pair_injective
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_injective

#check @TomDieck.proposition_III_4_9_cyclic_pair_torsionFree
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_torsionFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_torsionFree

#check @TomDieck.proposition_III_4_9_cyclic_pair_vanishing
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_vanishing

#check @TomDieck.display_III_4_9_ring
/--
info: 'TomDieck.display_III_4_9_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_9_ring
