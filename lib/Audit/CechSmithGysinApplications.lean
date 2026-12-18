module

import TopComb.Cech.GradedFinite
import TopComb.Cech.SmithGysinVanishing
import TopComb.Cech.SmithGysinGeneral

/-! # Axiom audit of the library: applications of the Smith–Gysin sequence

Prints the statements on finitely generated graded Čech cohomology (graded modules, long exact
sequences, triples) and the semifree cases of Proposition III.10.7 and Theorem III.10.13 (Bredon,
*Introduction to Compact Transformation Groups*, Section III.10): the injectivity of `μ^*` above
the top degree, the descent along powers of the Euler class, the vanishing of
`Ȟ(X*, A* ∪ X^T)` and `Ȟ(X^T, A^T)`, and finite generation of the cohomology of the fixed set and
the orbit space; Proposition III.10.7 and Theorem III.10.13 through `X/μ_N`; and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechSmithGysinApplications.lean`. -/

#check @TopComb.Cech.module_finite_of_exact

/--
info: 'TopComb.Cech.module_finite_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_of_exact

#check @TopComb.Cech.subsingleton_of_exact

/--
info: 'TopComb.Cech.subsingleton_of_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_exact

#check @TopComb.Cech.GradedFG

/--
info: 'TopComb.Cech.GradedFG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG

#check @TopComb.Cech.GradedFG.of_linearEquiv

/--
info: 'TopComb.Cech.GradedFG.of_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG.of_linearEquiv

#check @TopComb.Cech.GradedFG.mk

/--
info: 'TopComb.Cech.GradedFG.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG.mk

#check @TopComb.Cech.GradedFG.of_longExact_middle

/--
info: 'TopComb.Cech.GradedFG.of_longExact_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG.of_longExact_middle

#check @TopComb.Cech.GradedFG.of_longExact_right

/--
info: 'TopComb.Cech.GradedFG.of_longExact_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG.of_longExact_right

#check @TopComb.Cech.GradedFG.of_longExact_left

/--
info: 'TopComb.Cech.GradedFG.of_longExact_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GradedFG.of_longExact_left

#check @TopComb.Cech.CohomologyFG

/--
info: 'TopComb.Cech.CohomologyFG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyFG

#check @TopComb.Cech.CohomologyFG.of_triple_middle

/--
info: 'TopComb.Cech.CohomologyFG.of_triple_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyFG.of_triple_middle

#check @TopComb.Cech.CohomologyFG.of_triple_right

/--
info: 'TopComb.Cech.CohomologyFG.of_triple_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyFG.of_triple_right

#check @TopComb.Cech.injective_smithGysinMap₃

/--
info: 'TopComb.Cech.injective_smithGysinMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithGysinMap₃

#check @TopComb.Cech.smithGysinMap₃_inl

/--
info: 'TopComb.Cech.smithGysinMap₃_inl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinMap₃_inl

#check @TopComb.Cech.injective_smithGysinEuler

/--
info: 'TopComb.Cech.injective_smithGysinEuler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithGysinEuler

#check @TopComb.Cech.cup_cupPow_succ

/--
info: 'TopComb.Cech.cup_cupPow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_cupPow_succ

#check @TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero

/--
info: 'TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero

#check @TopComb.Cech.subsingleton_cohomology_orbit_of_injective

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbit_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbit_of_injective

#check @TopComb.Cech.subsingleton_cohomology_orbit_of_vanishing

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbit_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbit_of_vanishing

#check @TopComb.Cech.subsingleton_cohomology_fixed_of_vanishing

/--
info: 'TopComb.Cech.subsingleton_cohomology_fixed_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_fixed_of_vanishing

#check @TopComb.Cech.module_finite_smithGysin_step

/--
info: 'TopComb.Cech.module_finite_smithGysin_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_smithGysin_step

#check @TopComb.Cech.cohomologyFG_orbit_union_of_semifree

/--
info: 'TopComb.Cech.cohomologyFG_orbit_union_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_orbit_union_of_semifree

#check @TopComb.Cech.cohomologyFG_fixed_of_semifree

/--
info: 'TopComb.Cech.cohomologyFG_fixed_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_fixed_of_semifree

#check @TopComb.Cech.orbitFixedTripleEquiv

/--
info: 'TopComb.Cech.orbitFixedTripleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedTripleEquiv

#check @TopComb.Cech.cohomologyFG_orbit_of_semifree

/--
info: 'TopComb.Cech.cohomologyFG_orbit_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_orbit_of_semifree

#check @TopComb.Cech.subsingleton_of_rootsQuot

/--
info: 'TopComb.Cech.subsingleton_of_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_rootsQuot

#check @TopComb.Cech.cohomologyFG_of_rootsQuot

/--
info: 'TopComb.Cech.cohomologyFG_of_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_rootsQuot

#check @TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_rational

/--
info: 'TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_rational

#check @TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_integral

/--
info: 'TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_integral

#check @TopComb.Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG

/--
info: 'TopComb.Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG
