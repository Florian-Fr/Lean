module

import TomDieck.ChapterIV.Section2RingLie
import TomDieck.ChapterIV.Section7IdempotentsLie

/-! Axiom checks for the results of tom Dieck, *Transformation Groups*, Sections IV.2 and IV.7, on
the equivariant Euler characteristic, the units and the indecomposable idempotents of the Burnside
ring of a compact Lie group. Each `#print axioms` is guarded to list at most Lean's three standard
axioms. -/

#check @TomDieck.display_IV_2_7_ring_lie
/--
info: 'TomDieck.display_IV_2_7_ring_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_7_ring_lie

#check @TomDieck.display_IV_2_7_ring_lie_ofGENR
/--
info: 'TomDieck.display_IV_2_7_ring_lie_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_7_ring_lie_ofGENR

#check @TomDieck.remark_IV_2_7_ring_lie
/--
info: 'TomDieck.remark_IV_2_7_ring_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_2_7_ring_lie

#check @TomDieck.display_IV_2_8_ring_lie
/--
info: 'TomDieck.display_IV_2_8_ring_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_8_ring_lie

#check @TomDieck.remark_IV_2_12_lie
/--
info: 'TomDieck.remark_IV_2_12_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_2_12_lie

#check @TomDieck.exercise_IV_2_22_5_ring_lie
/--
info: 'TomDieck.exercise_IV_2_22_5_ring_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_2_22_5_ring_lie

#check @TomDieck.exercise_IV_2_22_6
/--
info: 'TomDieck.exercise_IV_2_22_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_2_22_6

#check @TomDieck.exercise_IV_2_22_6_injective
/--
info: 'TomDieck.exercise_IV_2_22_6_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_2_22_6_injective

#check @TomDieck.display_IV_2_13_rep
/--
info: 'TomDieck.display_IV_2_13_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_13_rep

#check @TomDieck.remark_IV_2_13_sets
/--
info: 'TomDieck.remark_IV_2_13_sets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_2_13_sets

#check @TomDieck.remark_IV_2_13_torus
/--
info: 'TomDieck.remark_IV_2_13_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_2_13_torus

#check @TomDieck.display_IV_2_10_ring_lie_marks
/--
info: 'TomDieck.display_IV_2_10_ring_lie_marks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_10_ring_lie_marks

#check @TomDieck.display_IV_2_10_ring_lie_sum
/--
info: 'TomDieck.display_IV_2_10_ring_lie_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_10_ring_lie_sum

#check @TomDieck.display_IV_2_10_ring_lie
/--
info: 'TomDieck.display_IV_2_10_ring_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_10_ring_lie

#check @TomDieck.display_IV_2_10_ring_lie_comparison
/--
info: 'TomDieck.display_IV_2_10_ring_lie_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_10_ring_lie_comparison

#check @TomDieck.existsUnique_idempotent_IV_7
/--
info: 'TomDieck.existsUnique_idempotent_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.existsUnique_idempotent_IV_7

#check @TomDieck.mark_eq_one_iff_IV_7
/--
info: 'TomDieck.mark_eq_one_iff_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.mark_eq_one_iff_IV_7

#check @TomDieck.isIndecomposableIdempotent_iff_IV_7
/--
info: 'TomDieck.isIndecomposableIdempotent_iff_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isIndecomposableIdempotent_iff_IV_7

#check @TomDieck.idempotents_IV_7
/--
info: 'TomDieck.idempotents_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.idempotents_IV_7

#check @TomDieck.perfectIdempotent_IV_7
/--
info: 'TomDieck.perfectIdempotent_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.perfectIdempotent_IV_7

#check @TomDieck.indecomposableIdempotents_IV_7
/--
info: 'TomDieck.indecomposableIdempotents_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.indecomposableIdempotents_IV_7

#check @TomDieck.isolated_iff_IV_7
/--
info: 'TomDieck.isolated_iff_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isolated_iff_IV_7

#check @TomDieck.limit_conjugate_IV_7
/--
info: 'TomDieck.limit_conjugate_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.limit_conjugate_IV_7

#check @TomDieck.proposition_IV_7_6_lie
/--
info: 'TomDieck.proposition_IV_7_6_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_6_lie

#check @TomDieck.discreteTopology_perfectClasses_IV_7
/--
info: 'TomDieck.discreteTopology_perfectClasses_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.discreteTopology_perfectClasses_IV_7

#check @TomDieck.isIdempotentElem_of_IV_7
/--
info: 'TomDieck.isIdempotentElem_of_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isIdempotentElem_of_IV_7
