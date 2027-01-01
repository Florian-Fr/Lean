import TopComb.BoxCriterion.AssociatedSpaces
import TopComb.BoxCriterion.Criterion
import TopComb.BoxCriterion.EulerClasses
import TopComb.BoxCriterion.FreeJoins
import TopComb.BoxCriterion.HemisphereClasses
import TopComb.BoxCriterion.RepresentationSpheres
import TopComb.BoxCriterion.SingularClasses
import TopComb.BoxCriterion.SphereClasses
import TopComb.BoxCriterion.SphericalCones

/-! Equivariant maps to the sphere of a representation with fixed vectors, the topological part of
Theorem 3.6 of arXiv:2610.32086: public statements and their transitive axioms. -/

#check TopComb.BoxCriterion.HasClass.of_sequence
/--
info: 'TopComb.BoxCriterion.HasClass.of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.HasClass.of_sequence

#check TopComb.BoxCriterion.FreeJoin.isENR
/--
info: 'TopComb.BoxCriterion.FreeJoin.isENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.FreeJoin.isENR

#check TopComb.BoxCriterion.FreeJoin.isConnBelow
/--
info: 'TopComb.BoxCriterion.FreeJoin.isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.FreeJoin.isConnBelow

#check TopComb.BoxCriterion.bijective_baseMap_of_fibres
/--
info: 'TopComb.BoxCriterion.bijective_baseMap_of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.bijective_baseMap_of_fibres

#check TopComb.BoxCriterion.bijective_borelPullback_of_fibres
/--
info: 'TopComb.BoxCriterion.bijective_borelPullback_of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.bijective_borelPullback_of_fibres

#check TopComb.BoxCriterion.bijective_basePullback
/--
info: 'TopComb.BoxCriterion.bijective_basePullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.bijective_basePullback

#check TopComb.BoxCriterion.exists_cech_class_of_singular_class
/--
info: 'TopComb.BoxCriterion.exists_cech_class_of_singular_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.exists_cech_class_of_singular_class

#check TopComb.BoxCriterion.RepSphere.isCohomologySphere
/--
info: 'TopComb.BoxCriterion.RepSphere.isCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.RepSphere.isCohomologySphere

#check TopComb.BoxCriterion.exists_class_vanishing_on_cohomologySphere
/--
info: 'TopComb.BoxCriterion.exists_class_vanishing_on_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.exists_class_vanishing_on_cohomologySphere

#check TopComb.BoxCriterion.exists_class_vanishing_on_unitSphere
/--
info: 'TopComb.BoxCriterion.exists_class_vanishing_on_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.exists_class_vanishing_on_unitSphere

#check TopComb.BoxCriterion.contractibleSpace_unit_vectors
/--
info: 'TopComb.BoxCriterion.contractibleSpace_unit_vectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.contractibleSpace_unit_vectors

#check TopComb.BoxCriterion.exists_class_not_from_base
/--
info: 'TopComb.BoxCriterion.exists_class_not_from_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.exists_class_not_from_base

#check TopComb.BoxCriterion.false_of_acyclic_fibres
/--
info: 'TopComb.BoxCriterion.false_of_acyclic_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.false_of_acyclic_fibres
