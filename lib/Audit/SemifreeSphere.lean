module

import TopComb.TransformationGroups.SemifreeSphereCohomology

/-! Axiom audit for the semifree example in tom Dieck, *Transformation Groups*, III.(4.42). -/

#check @TopComb.SemifreeSphere.axes
/--
info: 'TopComb.SemifreeSphere.axes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.axes

#check @TopComb.SemifreeSphere.axes_closed
/--
info: 'TopComb.SemifreeSphere.axes_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.axes_closed

#check @TopComb.SemifreeSphere.Space
/--
info: 'TopComb.SemifreeSphere.Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.Space

#check @TopComb.SemifreeSphere.origin
/--
info: 'TopComb.SemifreeSphere.origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.origin

#check @TopComb.SemifreeSphere.endPoint
/--
info: 'TopComb.SemifreeSphere.endPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.endPoint

#check @TopComb.SemifreeSphere.smul_eq_iff
/--
info: 'TopComb.SemifreeSphere.smul_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.smul_eq_iff

#check @TopComb.SemifreeSphere.semifree
/--
info: 'TopComb.SemifreeSphere.semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.semifree

#check @TopComb.SemifreeSphere.free_orbit
/--
info: 'TopComb.SemifreeSphere.free_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.free_orbit

#check @TopComb.SemifreeSphere.scale
/--
info: 'TopComb.SemifreeSphere.scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.scale

#check @TopComb.SemifreeSphere.continuous_scale
/--
info: 'TopComb.SemifreeSphere.continuous_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.continuous_scale

#check @TopComb.SemifreeSphere.scale_smul
/--
info: 'TopComb.SemifreeSphere.scale_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.scale_smul

#check @TopComb.SemifreeSphere.scale_origin
/--
info: 'TopComb.SemifreeSphere.scale_origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.scale_origin

#check @TopComb.SemifreeSphere.projection
/--
info: 'TopComb.SemifreeSphere.projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.projection

#check @TopComb.SemifreeSphere.fixedHomeomorph
/--
info: 'TopComb.SemifreeSphere.fixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.fixedHomeomorph

#check @TopComb.SemifreeSphere.sphereInclusion
/--
info: 'TopComb.SemifreeSphere.sphereInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.sphereInclusion

#check @TopComb.SemifreeSphere.degree_one
/--
info: 'TopComb.SemifreeSphere.degree_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.degree_one

#check @TopComb.SemifreeSphere.degree_nonzero
/--
info: 'TopComb.SemifreeSphere.degree_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.degree_nonzero

#check @TopComb.SemifreeSphere.sphere_cech
/--
info: 'TopComb.SemifreeSphere.sphere_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.sphere_cech

#check @TopComb.SemifreeSphere.fixedEquiv
/--
info: 'TopComb.SemifreeSphere.fixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.fixedEquiv

#check @TopComb.SemifreeSphere.fixedEquiv_apply
/--
info: 'TopComb.SemifreeSphere.fixedEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.fixedEquiv_apply

#check @TopComb.SemifreeSphere.deformation
/--
info: 'TopComb.SemifreeSphere.deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.deformation

#check @TopComb.SemifreeSphere.reduced_homology
/--
info: 'TopComb.SemifreeSphere.reduced_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.reduced_homology

#check @TopComb.SemifreeSphere.space_cech
/--
info: 'TopComb.SemifreeSphere.space_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.space_cech

#check @TopComb.SemifreeSphere.fixed_cech
/--
info: 'TopComb.SemifreeSphere.fixed_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.fixed_cech

#check @TopComb.SemifreeSphere.example_semifree
/--
info: 'TopComb.SemifreeSphere.example_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.example_semifree

#check @TopComb.SemifreeSphere.arm
/--
info: 'TopComb.SemifreeSphere.arm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.arm

#check @TopComb.SemifreeSphere.arm_apply
/--
info: 'TopComb.SemifreeSphere.arm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.arm_apply

#check @TopComb.SemifreeSphere.arm_injective
/--
info: 'TopComb.SemifreeSphere.arm_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.arm_injective

#check @TopComb.SemifreeSphere.arm_cover
/--
info: 'TopComb.SemifreeSphere.arm_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.arm_cover

#check @TopComb.SemifreeSphere.dimension
/--
info: 'TopComb.SemifreeSphere.dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.dimension

#check @TopComb.SemifreeSphere.sphere_T2
/--
info: 'TopComb.SemifreeSphere.sphere_T2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.sphere_T2

#check @TopComb.SemifreeSphere.sphere_compact
/--
info: 'TopComb.SemifreeSphere.sphere_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.sphere_compact

#check @TopComb.SemifreeSphere.sphere_dimension
/--
info: 'TopComb.SemifreeSphere.sphere_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSphere.sphere_dimension
