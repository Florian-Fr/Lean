module

import TopComb.Polytopes.Eulerian

/-! The face lattice of a polytope: duals, intervals, the diamond property and Euler's relation.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Polytopes.FaceLattice.instGradeOrder
/--
info: 'TopComb.Polytopes.FaceLattice.instGradeOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.FaceLattice.instGradeOrder

#check @TopComb.Polytopes.exists_dual
/--
info: 'TopComb.Polytopes.exists_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_dual

#check @TopComb.Polytopes.exists_interval
/--
info: 'TopComb.Polytopes.exists_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_interval

#check @TopComb.Polytopes.isThinPoset_faceLattice
/--
info: 'TopComb.Polytopes.isThinPoset_faceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isThinPoset_faceLattice

#check @TopComb.Polytopes.isCombinatorialSphere_properFace
/--
info: 'TopComb.Polytopes.isCombinatorialSphere_properFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isCombinatorialSphere_properFace

#check @TopComb.Polytopes.nonempty_homeomorph_sphere_Ioo
/--
info: 'TopComb.Polytopes.nonempty_homeomorph_sphere_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.nonempty_homeomorph_sphere_Ioo

#check @TopComb.Polytopes.isEulerianPoset_faceLattice
/--
info: 'TopComb.Polytopes.isEulerianPoset_faceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isEulerianPoset_faceLattice

#check @TopComb.Polytopes.sum_neg_one_pow_affineDim
/--
info: 'TopComb.Polytopes.sum_neg_one_pow_affineDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.sum_neg_one_pow_affineDim
