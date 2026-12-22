module

import TopComb.Algebra.CategoryModules.EIAdmissibleOver

/-! Permutation modules, the module formulation of admissibility and its fixed-ring detection. -/

#check @TopComb.PermutationLift.Equivariant
/--
info: 'TopComb.PermutationLift.Equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.Equivariant

#check @TopComb.PermutationLift.finite_stabilizer_of_column
/--
info: 'TopComb.PermutationLift.finite_stabilizer_of_column' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.finite_stabilizer_of_column

#check @TopComb.PermutationLift.finite_stabilizer_of_inverse
/--
info: 'TopComb.PermutationLift.finite_stabilizer_of_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.finite_stabilizer_of_inverse

#check @TopComb.PermutationLift.common_weights
/--
info: 'TopComb.PermutationLift.common_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.common_weights

#check @TopComb.PermutationLift.unit_orders_of_equal_weight
/--
info: 'TopComb.PermutationLift.unit_orders_of_equal_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.unit_orders_of_equal_weight

#check @TopComb.PermutationLift.free_of_orders
/--
info: 'TopComb.PermutationLift.free_of_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.free_of_orders

#check @TopComb.IrrRank.actionArrows
/--
info: 'TopComb.IrrRank.actionArrows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.actionArrows

#check @TopComb.IrrRank.generator
/--
info: 'TopComb.IrrRank.generator' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.generator

#check @TopComb.IrrRank.smul_generator
/--
info: 'TopComb.IrrRank.smul_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.smul_generator

#check @TopComb.IrrRank.generator_bijective
/--
info: 'TopComb.IrrRank.generator_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.generator_bijective

#check @TopComb.IrrRank.actionIrr
/--
info: 'TopComb.IrrRank.actionIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.actionIrr

#check @TopComb.IrrRank.orbit_surjective
/--
info: 'TopComb.IrrRank.orbit_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.orbit_surjective

#check @TopComb.IrrRank.orbit_unique
/--
info: 'TopComb.IrrRank.orbit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.orbit_unique

#check @TopComb.IrrRank.toIrr
/--
info: 'TopComb.IrrRank.toIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.toIrr

#check @TopComb.IrrRank.fromIrr
/--
info: 'TopComb.IrrRank.fromIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.fromIrr

#check @TopComb.IrrRank.equivariant_toIrr
/--
info: 'TopComb.IrrRank.equivariant_toIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.equivariant_toIrr

#check @TopComb.IrrRank.equivariant_fromIrr
/--
info: 'TopComb.IrrRank.equivariant_fromIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.equivariant_fromIrr

#check @TopComb.IrrRank.fromIrr_toIrr
/--
info: 'TopComb.IrrRank.fromIrr_toIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.fromIrr_toIrr

#check @TopComb.IrrRank.toIrr_fromIrr
/--
info: 'TopComb.IrrRank.toIrr_fromIrr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.toIrr_fromIrr

#check @TopComb.IrrRank.family_le
/--
info: 'TopComb.IrrRank.family_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.family_le

#check @TopComb.PermutationLift.free_of_equal_rank
/--
info: 'TopComb.PermutationLift.free_of_equal_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.free_of_equal_rank

#check @TopComb.IrrRank.stabilizer_of_free
/--
info: 'TopComb.IrrRank.stabilizer_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.stabilizer_of_free

#check @TopComb.kAdmissible_iff_fixed_ring
/--
info: 'TopComb.kAdmissible_iff_fixed_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_fixed_ring

#check @TopComb.IrrRank.point_family_epi
/--
info: 'TopComb.IrrRank.point_family_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.point_family_epi

#check @TopComb.IrrRank.orbit_le_of_epi
/--
info: 'TopComb.IrrRank.orbit_le_of_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.orbit_le_of_epi

#check @TopComb.IrrRank.finite_orbits_of_fg
/--
info: 'TopComb.IrrRank.finite_orbits_of_fg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.finite_orbits_of_fg

#check @TopComb.KAdmissibleOver
/--
info: 'TopComb.KAdmissibleOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissibleOver

#check @TopComb.KAdmissible.over
/--
info: 'TopComb.KAdmissible.over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.over

#check @TopComb.KAdmissibleOver.admissible
/--
info: 'TopComb.KAdmissibleOver.admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissibleOver.admissible

#check @TopComb.kAdmissibleOver_iff
/--
info: 'TopComb.kAdmissibleOver_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissibleOver_iff

#check @TopComb.kAdmissibleOver_iff_restriction
/--
info: 'TopComb.kAdmissibleOver_iff_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissibleOver_iff_restriction
