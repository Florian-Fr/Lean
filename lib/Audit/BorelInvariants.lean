module

import TopComb.Cohomology.BorelGradedLerayHirsch
import TopComb.Cohomology.BorelInvariantPageCohomology

/-! Axiom audit for the invariant dimension bound, cyclic page differentials, naturality
and graded specialization in tom Dieck, *Transformation Groups*, Chapter III, Section 4. -/

#check @TopComb.BorelCyclicDegrees.mem_invariants
/--
info: 'TopComb.BorelCyclicDegrees.mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.mem_invariants

#check @TopComb.BorelCyclicDegrees.rank_columnMap
/--
info: 'TopComb.BorelCyclicDegrees.rank_columnMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.rank_columnMap

#check @TopComb.BorelCyclicDegrees.column_correction
/--
info: 'TopComb.BorelCyclicDegrees.column_correction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.column_correction

#check @TopComb.BorelCyclicDegrees.lift_corrected_boundary
/--
info: 'TopComb.BorelCyclicDegrees.lift_corrected_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.lift_corrected_boundary

#check @TopComb.BorelCyclicDegrees.rank_invariant_kernel
/--
info: 'TopComb.BorelCyclicDegrees.rank_invariant_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.rank_invariant_kernel

#check @TopComb.BorelCyclicDegrees.rank_invariant_cover
/--
info: 'TopComb.BorelCyclicDegrees.rank_invariant_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.rank_invariant_cover

#check @TopComb.BorelCyclicDegrees.projXEquiv_shift
/--
info: 'TopComb.BorelCyclicDegrees.projXEquiv_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.projXEquiv_shift

#check @TopComb.BorelCyclicDegrees.projXInvariantEquiv
/--
info: 'TopComb.BorelCyclicDegrees.projXInvariantEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.projXInvariantEquiv

#check @TopComb.BorelCyclicDegrees.dimension_borel_invariants
/--
info: 'TopComb.BorelCyclicDegrees.dimension_borel_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_borel_invariants

#check @TopComb.BorelCyclicDegrees.invariantBettiSum_stable
/--
info: 'TopComb.BorelCyclicDegrees.invariantBettiSum_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.invariantBettiSum_stable

#check @TopComb.BorelCyclicDegrees.dimension_borel_total_invariants
/--
info: 'TopComb.BorelCyclicDegrees.dimension_borel_total_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_borel_total_invariants

#check @TopComb.BorelCyclicDegrees.dimension_fixed_invariants
/--
info: 'TopComb.BorelCyclicDegrees.dimension_fixed_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_fixed_invariants

#check @TopComb.BorelCyclicDegrees.extendsAcross_one
/--
info: 'TopComb.BorelCyclicDegrees.extendsAcross_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.extendsAcross_one

#check @TopComb.BorelCyclicDegrees.CyclicCollapse.full
/--
info: 'TopComb.BorelCyclicDegrees.CyclicCollapse.full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.CyclicCollapse.full

#check @TopComb.BorelCyclicDegrees.strict_of_extendsAcross
/--
info: 'TopComb.BorelCyclicDegrees.strict_of_extendsAcross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.strict_of_extendsAcross

#check @TopComb.BorelCyclicDegrees.cyclicOp_pullback
/--
info: 'TopComb.BorelCyclicDegrees.cyclicOp_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicOp_pullback

#check @TopComb.BorelCyclicDegrees.collapse_of_surjective_coverPull
/--
info: 'TopComb.BorelCyclicDegrees.collapse_of_surjective_coverPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.collapse_of_surjective_coverPull

#check @TopComb.BorelCyclicDegrees.surjective_coverPull_of_collapse
/--
info: 'TopComb.BorelCyclicDegrees.surjective_coverPull_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_coverPull_of_collapse

#check @TopComb.BorelCyclicDegrees.coverPull_of_surjective_fiber
/--
info: 'TopComb.BorelCyclicDegrees.coverPull_of_surjective_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.coverPull_of_surjective_fiber

#check @TopComb.BorelCyclicDegrees.surjective_iff_cyclicCollapse
/--
info: 'TopComb.BorelCyclicDegrees.surjective_iff_cyclicCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_iff_cyclicCollapse

#check @TopComb.BorelCyclicDegrees.betti_eq_iff_cyclicCollapse
/--
info: 'TopComb.BorelCyclicDegrees.betti_eq_iff_cyclicCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.betti_eq_iff_cyclicCollapse

#check @TopComb.BorelCyclicDegrees.connects.closed
/--
info: 'TopComb.BorelCyclicDegrees.connects.closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.connects.closed

#check @TopComb.BorelCyclicDegrees.extendsAcross_iff_connects
/--
info: 'TopComb.BorelCyclicDegrees.extendsAcross_iff_connects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.extendsAcross_iff_connects

#check @TopComb.BorelCyclicDegrees.extendsAcross_succ_iff_connects
/--
info: 'TopComb.BorelCyclicDegrees.extendsAcross_succ_iff_connects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.extendsAcross_succ_iff_connects

#check @TopComb.BorelCyclicDegrees.connects_from_zero
/--
info: 'TopComb.BorelCyclicDegrees.connects_from_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.connects_from_zero

#check @TopComb.BorelCyclicDegrees.connects.eq_mod_incoming
/--
info: 'TopComb.BorelCyclicDegrees.connects.eq_mod_incoming' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.connects.eq_mod_incoming

#check @TopComb.BorelCyclicDegrees.pageDifferential_apply
/--
info: 'TopComb.BorelCyclicDegrees.pageDifferential_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageDifferential_apply

#check @TopComb.BorelCyclicDegrees.pageDifferential_eq_zero_iff
/--
info: 'TopComb.BorelCyclicDegrees.pageDifferential_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageDifferential_eq_zero_iff

#check @TopComb.BorelCyclicDegrees.cyclicCollapse_iff_differentials
/--
info: 'TopComb.BorelCyclicDegrees.cyclicCollapse_iff_differentials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicCollapse_iff_differentials

#check @TopComb.BorelCyclicDegrees.betti_eq_iff_differentials
/--
info: 'TopComb.BorelCyclicDegrees.betti_eq_iff_differentials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.betti_eq_iff_differentials

#check @TopComb.BorelCyclicDegrees.connects.killed
/--
info: 'TopComb.BorelCyclicDegrees.connects.killed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.connects.killed

#check @TopComb.BorelCyclicDegrees.pageBoundaries_target
/--
info: 'TopComb.BorelCyclicDegrees.pageBoundaries_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageBoundaries_target

#check @TopComb.BorelCyclicDegrees.pageBoundaries_le_cycles
/--
info: 'TopComb.BorelCyclicDegrees.pageBoundaries_le_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageBoundaries_le_cycles

#check @TopComb.BorelCyclicDegrees.outputClass_eq
/--
info: 'TopComb.BorelCyclicDegrees.outputClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.outputClass_eq

#check @TopComb.BorelCyclicDegrees.outputMap_eq_zero_iff
/--
info: 'TopComb.BorelCyclicDegrees.outputMap_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.outputMap_eq_zero_iff

#check @TopComb.BorelCyclicDegrees.cyclicDifferential_apply
/--
info: 'TopComb.BorelCyclicDegrees.cyclicDifferential_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicDifferential_apply

#check @TopComb.BorelCyclicDegrees.cyclicDifferential_eq_zero_iff
/--
info: 'TopComb.BorelCyclicDegrees.cyclicDifferential_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicDifferential_eq_zero_iff

#check @TopComb.BorelCyclicDegrees.cyclicDifferential_comp
/--
info: 'TopComb.BorelCyclicDegrees.cyclicDifferential_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicDifferential_comp

#check @TopComb.BorelCyclicDegrees.cyclicCollapse_iff_pages
/--
info: 'TopComb.BorelCyclicDegrees.cyclicCollapse_iff_pages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.cyclicCollapse_iff_pages

#check @TopComb.BorelCyclicDegrees.betti_eq_iff_pages
/--
info: 'TopComb.BorelCyclicDegrees.betti_eq_iff_pages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.betti_eq_iff_pages

#check @TopComb.BorelCyclicDegrees.pageCycles_step
/--
info: 'TopComb.BorelCyclicDegrees.pageCycles_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageCycles_step

#check @TopComb.BorelCyclicDegrees.pageBoundaries_step
/--
info: 'TopComb.BorelCyclicDegrees.pageBoundaries_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pageBoundaries_step

#check @TopComb.BorelCyclicDegrees.outgoingKernel_eq_ker
/--
info: 'TopComb.BorelCyclicDegrees.outgoingKernel_eq_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.outgoingKernel_eq_ker

#check @TopComb.BorelCyclicDegrees.outgoingKernel_eq_top
/--
info: 'TopComb.BorelCyclicDegrees.outgoingKernel_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.outgoingKernel_eq_top

#check @TopComb.BorelCyclicDegrees.incomingImage_eq_bot
/--
info: 'TopComb.BorelCyclicDegrees.incomingImage_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.incomingImage_eq_bot

#check @TopComb.BorelCyclicDegrees.incomingImage_eq_range
/--
info: 'TopComb.BorelCyclicDegrees.incomingImage_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.incomingImage_eq_range

#check @TopComb.BorelCyclicDegrees.incomingImage_le_kernel
/--
info: 'TopComb.BorelCyclicDegrees.incomingImage_le_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.incomingImage_le_kernel

#check @TopComb.BorelCyclicDegrees.nextClass_surjective
/--
info: 'TopComb.BorelCyclicDegrees.nextClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.nextClass_surjective

#check @TopComb.BorelCyclicDegrees.ker_nextClass
/--
info: 'TopComb.BorelCyclicDegrees.ker_nextClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ker_nextClass

#check @TopComb.BorelCyclicDegrees.nextPageEquiv
/--
info: 'TopComb.BorelCyclicDegrees.nextPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.nextPageEquiv

#check @TopComb.BorelCyclicDegrees.nextPageEquiv_apply
/--
info: 'TopComb.BorelCyclicDegrees.nextPageEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.nextPageEquiv_apply

#check @TopComb.BorelCyclicDegrees.edgeMap_ker
/--
info: 'TopComb.BorelCyclicDegrees.edgeMap_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.edgeMap_ker

#check @TopComb.BorelCyclicDegrees.edgeEquiv
/--
info: 'TopComb.BorelCyclicDegrees.edgeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.edgeEquiv

#check @TopComb.BorelCyclicDegrees.edgeMap_mem_iff
/--
info: 'TopComb.BorelCyclicDegrees.edgeMap_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.edgeMap_mem_iff

#check @TopComb.BorelCyclicDegrees.secondPage_edge
/--
info: 'TopComb.BorelCyclicDegrees.secondPage_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.secondPage_edge

#check @TopComb.BorelCyclicDegrees.stablePage_edge
/--
info: 'TopComb.BorelCyclicDegrees.stablePage_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.stablePage_edge

#check @TopComb.BorelCyclicDegrees.borelPull_comp
/--
info: 'TopComb.BorelCyclicDegrees.borelPull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.borelPull_comp

#check @TopComb.BorelCyclicDegrees.borelPull_action
/--
info: 'TopComb.BorelCyclicDegrees.borelPull_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.borelPull_action

#check @TopComb.BorelCyclicDegrees.ordinaryTotalPull_apply
/--
info: 'TopComb.BorelCyclicDegrees.ordinaryTotalPull_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ordinaryTotalPull_apply

#check @TopComb.BorelCyclicDegrees.specializedPull_apply
/--
info: 'TopComb.BorelCyclicDegrees.specializedPull_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedPull_apply

#check @TopComb.BorelCyclicDegrees.specializedPull_comp
/--
info: 'TopComb.BorelCyclicDegrees.specializedPull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedPull_comp

#check @TopComb.BorelCyclicDegrees.borelPull_fromFiber
/--
info: 'TopComb.BorelCyclicDegrees.borelPull_fromFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.borelPull_fromFiber

#check @TopComb.BorelCyclicDegrees.evalTrivial_natural
/--
info: 'TopComb.BorelCyclicDegrees.evalTrivial_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.evalTrivial_natural

#check @TopComb.BorelCyclicDegrees.onFixed_square
/--
info: 'TopComb.BorelCyclicDegrees.onFixed_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.onFixed_square

#check @TopComb.BorelCyclicDegrees.restrictSpecialized_natural
/--
info: 'TopComb.BorelCyclicDegrees.restrictSpecialized_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.restrictSpecialized_natural

#check @TopComb.BorelCyclicDegrees.toFixed_natural
/--
info: 'TopComb.BorelCyclicDegrees.toFixed_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.toFixed_natural

#check @TopComb.BorelCyclicDegrees.degreeModTwo_of_eta_ne_zero
/--
info: 'TopComb.BorelCyclicDegrees.degreeModTwo_of_eta_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.degreeModTwo_of_eta_ne_zero

#check @TopComb.BorelCyclicDegrees.gradeCoeff_balance
/--
info: 'TopComb.BorelCyclicDegrees.gradeCoeff_balance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.gradeCoeff_balance

#check @TopComb.BorelCyclicDegrees.ordinaryGrade_apply
/--
info: 'TopComb.BorelCyclicDegrees.ordinaryGrade_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ordinaryGrade_apply

#check @TopComb.BorelCyclicDegrees.specializedGrade_apply
/--
info: 'TopComb.BorelCyclicDegrees.specializedGrade_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedGrade_apply

#check @TopComb.BorelCyclicDegrees.ordinaryGrade_sum
/--
info: 'TopComb.BorelCyclicDegrees.ordinaryGrade_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ordinaryGrade_sum

#check @TopComb.BorelCyclicDegrees.specializedGrade_sum
/--
info: 'TopComb.BorelCyclicDegrees.specializedGrade_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedGrade_sum

#check @TopComb.BorelCyclicDegrees.ordinaryGrade_comp
/--
info: 'TopComb.BorelCyclicDegrees.ordinaryGrade_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ordinaryGrade_comp

#check @TopComb.BorelCyclicDegrees.specializedGrade_comp
/--
info: 'TopComb.BorelCyclicDegrees.specializedGrade_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedGrade_comp

#check @TopComb.BorelCyclicDegrees.ordinaryGrade_natural
/--
info: 'TopComb.BorelCyclicDegrees.ordinaryGrade_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.ordinaryGrade_natural

#check @TopComb.BorelCyclicDegrees.specializedGrade_natural
/--
info: 'TopComb.BorelCyclicDegrees.specializedGrade_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.specializedGrade_natural

#check @TopComb.BorelCyclicDegrees.evalTrivial_graded
/--
info: 'TopComb.BorelCyclicDegrees.evalTrivial_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.evalTrivial_graded

#check @TopComb.BorelCyclicDegrees.toFixed_graded
/--
info: 'TopComb.BorelCyclicDegrees.toFixed_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.toFixed_graded

#check @TopComb.BorelCyclicDegrees.fixedGradedEquiv
/--
info: 'TopComb.BorelCyclicDegrees.fixedGradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.fixedGradedEquiv

#check @TopComb.BorelCyclicDegrees.lerayMap_pureSummand
/--
info: 'TopComb.BorelCyclicDegrees.lerayMap_pureSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.lerayMap_pureSummand

#check @TopComb.BorelCyclicDegrees.liftOrdinary_apply
/--
info: 'TopComb.BorelCyclicDegrees.liftOrdinary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.liftOrdinary_apply

#check @TopComb.BorelCyclicDegrees.liftOrdinary_graded
/--
info: 'TopComb.BorelCyclicDegrees.liftOrdinary_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.liftOrdinary_graded

#check @TopComb.BorelCyclicDegrees.evaluateLeray_apply
/--
info: 'TopComb.BorelCyclicDegrees.evaluateLeray_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.evaluateLeray_apply

#check @TopComb.BorelCyclicDegrees.evaluateLeray_balanced
/--
info: 'TopComb.BorelCyclicDegrees.evaluateLeray_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.evaluateLeray_balanced

#check @TopComb.BorelCyclicDegrees.bijective_liftOrdinary
/--
info: 'TopComb.BorelCyclicDegrees.bijective_liftOrdinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.bijective_liftOrdinary

#check @TopComb.BorelCyclicDegrees.compareFixed_graded
/--
info: 'TopComb.BorelCyclicDegrees.compareFixed_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.compareFixed_graded

#check @TopComb.BorelCyclicDegrees.liftOrdinary_natural
/--
info: 'TopComb.BorelCyclicDegrees.liftOrdinary_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.liftOrdinary_natural

#check @TopComb.BorelCyclicDegrees.compareFixed_natural
/--
info: 'TopComb.BorelCyclicDegrees.compareFixed_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.compareFixed_natural

#check @TopComb.BorelCyclicDegrees.bijective_compareFixed
/--
info: 'TopComb.BorelCyclicDegrees.bijective_compareFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.bijective_compareFixed

#check @TopComb.BorelCyclicDegrees.compareFixedEquiv
/--
info: 'TopComb.BorelCyclicDegrees.compareFixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.compareFixedEquiv

#check @TopComb.BorelCyclicDegrees.exists_graded_comparison
/--
info: 'TopComb.BorelCyclicDegrees.exists_graded_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.exists_graded_comparison
