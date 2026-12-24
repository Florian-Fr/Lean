import TopComb.Algebra.ExtCyclic
import TopComb.Cohomology.Projective.RealPlaneIntegral

/-! Axiom audit of the integral cohomology of the real projective plane. -/

/--
info: 'TopComb.cyclicPresentation_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicPresentation_shortExact

/--
info: 'TopComb.nonempty_ext_zmod_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_ext_zmod_int

/--
info: 'TopComb.nonempty_realProjectivePlaneCohomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_realProjectivePlaneCohomology_zero

/--
info: 'TopComb.subsingleton_realProjectivePlaneCohomology_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_realProjectivePlaneCohomology_one

/--
info: 'TopComb.nonempty_realProjectivePlaneCohomology_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_realProjectivePlaneCohomology_two

/--
info: 'TopComb.subsingleton_realProjectivePlaneCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_realProjectivePlaneCohomology
