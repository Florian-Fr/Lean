module

import TopComb.GCW.DifferenceSuspension
import TopComb.GCW.DifferencePrimary

/-! Axiom audit for equivariant homological difference cochains, transport,
suspension, the obstruction class and primary obstruction in tom Dieck II.3. -/

#check TopComb.RelGCWComplex.PairDifference.condition
/--
info: 'TopComb.RelGCWComplex.PairDifference.condition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.condition

#check TopComb.RelGCWComplex.PairDifference.chains
/--
info: 'TopComb.RelGCWComplex.PairDifference.chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.chains

#check TopComb.RelGCWComplex.PairDifference.π_chains
/--
info: 'TopComb.RelGCWComplex.PairDifference.π_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.π_chains

#check TopComb.RelGCWComplex.PairDifference.precomp
/--
info: 'TopComb.RelGCWComplex.PairDifference.precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.precomp

#check TopComb.RelGCWComplex.PairDifference.π_homology
/--
info: 'TopComb.RelGCWComplex.PairDifference.π_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.π_homology

#check TopComb.RelGCWComplex.PairDifference.precomp_homology
/--
info: 'TopComb.RelGCWComplex.PairDifference.precomp_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.PairDifference.precomp_homology

#check TopComb.RelGCWComplex.differenceCochain_add
/--
info: 'TopComb.RelGCWComplex.differenceCochain_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.differenceCochain_add

#check TopComb.RelGCWComplex.SkeletonGMap.tube
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.tube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.tube

#check TopComb.RelGCWComplex.SkeletonGMap.tubeEnd
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.tubeEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.tubeEnd

#check TopComb.RelGCWComplex.SkeletonGMap.tubeHomotopy
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.tubeHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.tubeHomotopy

#check TopComb.RelGCWComplex.differenceCochain_transport
/--
info: 'TopComb.RelGCWComplex.differenceCochain_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.differenceCochain_transport

#check TopComb.RelGCWComplex.SkeletonGMap.below
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.below

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.constant
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.constant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.constant

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.symm
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.symm

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.trans
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.trans

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.Extends
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.Extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.Extends

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_lift
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_lift

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_constant
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_constant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_constant

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_refl
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_refl

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_zero_of_extends
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_zero_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_zero_of_extends

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_symm
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_symm

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_trans
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_trans

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.coboundary_difference
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.coboundary_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.coboundary_difference

#check TopComb.RelGCWComplex.suspension_boundary_difference
/--
info: 'TopComb.RelGCWComplex.suspension_boundary_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.suspension_boundary_difference

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.IsBoundary
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.IsBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.IsBoundary

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_boundary
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_boundary

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_suspension
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_suspension

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_cylinder
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_cylinder

#check TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq_zero_iff_cylinder_extension
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq_zero_iff_cylinder_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_eq_zero_iff_cylinder_extension

#check TopComb.RelGCWComplex.obstructionClass
/--
info: 'TopComb.RelGCWComplex.obstructionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass

#check TopComb.RelGCWComplex.obstructionClass_eq_iff
/--
info: 'TopComb.RelGCWComplex.obstructionClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_eq_iff

#check TopComb.RelGCWComplex.obstructionClass_eq_zero_iff
/--
info: 'TopComb.RelGCWComplex.obstructionClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_eq_zero_iff

#check TopComb.RelGCWComplex.obstructionClass_eq_of_belowHomotopy
/--
info: 'TopComb.RelGCWComplex.obstructionClass_eq_of_belowHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_eq_of_belowHomotopy

#check TopComb.RelGCWComplex.obstructionClass_restrictSucc
/--
info: 'TopComb.RelGCWComplex.obstructionClass_restrictSucc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_restrictSucc

#check TopComb.RelGCWComplex.obstructionClass_eq_of_free
/--
info: 'TopComb.RelGCWComplex.obstructionClass_eq_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_eq_of_free

#check TopComb.RelGCWComplex.obstructionClass_precomp
/--
info: 'TopComb.RelGCWComplex.obstructionClass_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_precomp

#check TopComb.RelGCWComplex.homologyRepMap
/--
info: 'TopComb.RelGCWComplex.homologyRepMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.homologyRepMap

#check TopComb.RelGCWComplex.obstructionCoefficientMap
/--
info: 'TopComb.RelGCWComplex.obstructionCoefficientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCoefficientMap

#check TopComb.RelGCWComplex.obstructionClass_postcomp
/--
info: 'TopComb.RelGCWComplex.obstructionClass_postcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_postcomp

#check TopComb.RelGCWComplex.belowSetoid
/--
info: 'TopComb.RelGCWComplex.belowSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.belowSetoid

#check TopComb.RelGCWComplex.RestrictionImage
/--
info: 'TopComb.RelGCWComplex.RestrictionImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.RestrictionImage

#check TopComb.RelGCWComplex.restrictClass
/--
info: 'TopComb.RelGCWComplex.restrictClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.restrictClass

#check TopComb.RelGCWComplex.obstructionOnImage
/--
info: 'TopComb.RelGCWComplex.obstructionOnImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionOnImage

#check TopComb.RelGCWComplex.obstructionOnImage_restrict
/--
info: 'TopComb.RelGCWComplex.obstructionOnImage_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionOnImage_restrict

#check TopComb.RelGCWComplex.obstructionOnImage_exact_of_d_eq_zero
/--
info: 'TopComb.RelGCWComplex.obstructionOnImage_exact_of_d_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionOnImage_exact_of_d_eq_zero

#check TopComb.RelGCWComplex.SkeletonGMap.baseMap
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.baseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.baseMap

#check TopComb.RelGCWComplex.exists_skeletal_extension
/--
info: 'TopComb.RelGCWComplex.exists_skeletal_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_skeletal_extension

#check TopComb.RelGCWComplex.exists_belowHomotopy
/--
info: 'TopComb.RelGCWComplex.exists_belowHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_belowHomotopy

#check TopComb.RelGCWComplex.exists_belowHomotopy_rel
/--
info: 'TopComb.RelGCWComplex.exists_belowHomotopy_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_belowHomotopy_rel

#check TopComb.RelGCWComplex.primaryObstruction
/--
info: 'TopComb.RelGCWComplex.primaryObstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction

#check TopComb.RelGCWComplex.primaryObstruction_eq
/--
info: 'TopComb.RelGCWComplex.primaryObstruction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction_eq

#check TopComb.RelGCWComplex.primaryObstruction_eq_of_homotopy
/--
info: 'TopComb.RelGCWComplex.primaryObstruction_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction_eq_of_homotopy

#check TopComb.RelGCWComplex.primaryObstruction_zero_of_extension
/--
info: 'TopComb.RelGCWComplex.primaryObstruction_zero_of_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction_zero_of_extension
