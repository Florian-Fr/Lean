module

import TopComb.BurnsideRingLie.RotationGroup.IdempotentsSO3
import TopComb.BurnsideRingLie.RotationGroup.UnitsSO3

/-!
# Axiom audit for the closed subgroups of `SO(3)` and the Burnside ring of `SO(3)`

T. tom Dieck, *Transformation Groups*, IV (5.11), Exercises 1, 2, 4 and 5.
-/

#check @TopComb.RotationGroup.finite_cases
/--
info: 'TopComb.RotationGroup.finite_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.finite_cases

#check @TopComb.RotationGroup.exists_conj_eq_of_not_squaresCommute
/--
info: 'TopComb.RotationGroup.exists_conj_eq_of_not_squaresCommute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_conj_eq_of_not_squaresCommute

#check @TopComb.RotationGroup.nonempty_octahedral_mulEquiv
/--
info: 'TopComb.RotationGroup.nonempty_octahedral_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_octahedral_mulEquiv

#check @TopComb.RotationGroup.nonempty_tetrahedral_mulEquiv
/--
info: 'TopComb.RotationGroup.nonempty_tetrahedral_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_tetrahedral_mulEquiv

#check @TopComb.RotationGroup.nonempty_icosahedral_mulEquiv
/--
info: 'TopComb.RotationGroup.nonempty_icosahedral_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_icosahedral_mulEquiv

#check @TopComb.RotationGroup.nonempty_dihedralRotations_mulEquiv
/--
info: 'TopComb.RotationGroup.nonempty_dihedralRotations_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_dihedralRotations_mulEquiv

#check @TopComb.RotationGroup.nonempty_cyclicRotations_mulEquiv
/--
info: 'TopComb.RotationGroup.nonempty_cyclicRotations_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_cyclicRotations_mulEquiv

#check @TopComb.RotationGroup.infinite_cases
/--
info: 'TopComb.RotationGroup.infinite_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.infinite_cases

#check @TopComb.RotationGroup.existsUnique_standardSubgroup
/--
info: 'TopComb.RotationGroup.existsUnique_standardSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.existsUnique_standardSubgroup

#check @TopComb.RotationGroup.exists_conj_of_mulEquiv
/--
info: 'TopComb.RotationGroup.exists_conj_of_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_conj_of_mulEquiv

#check @TopComb.RotationGroup.normalizer_dihedralRotations_two
/--
info: 'TopComb.RotationGroup.normalizer_dihedralRotations_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_dihedralRotations_two

#check @TopComb.RotationGroup.exists_conj_normalizer_tetrahedral
/--
info: 'TopComb.RotationGroup.exists_conj_normalizer_tetrahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_conj_normalizer_tetrahedral

#check @TopComb.RotationGroup.normalizer_octahedral
/--
info: 'TopComb.RotationGroup.normalizer_octahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_octahedral

#check @TopComb.RotationGroup.normalizer_icosahedral
/--
info: 'TopComb.RotationGroup.normalizer_icosahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_icosahedral

#check @TopComb.RotationGroup.isPerfect_iff_exists_conj
/--
info: 'TopComb.RotationGroup.isPerfect_iff_exists_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.isPerfect_iff_exists_conj

#check @TopComb.RotationGroup.finrank_repFixedSpace_icosahedral_add
/--
info: 'TopComb.RotationGroup.finrank_repFixedSpace_icosahedral_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.finrank_repFixedSpace_icosahedral_add

#check @TopComb.RotationGroup.WeylSubgroup.bijective_cls
/--
info: 'TopComb.RotationGroup.WeylSubgroup.bijective_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.WeylSubgroup.bijective_cls

#check @TopComb.RotationGroup.WeylSubgroup.card_normalizerQuotient
/--
info: 'TopComb.RotationGroup.WeylSubgroup.card_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.WeylSubgroup.card_normalizerQuotient

#check @TopComb.RotationGroup.mem_range_ghost_SO3_iff
/--
info: 'TopComb.RotationGroup.mem_range_ghost_SO3_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mem_range_ghost_SO3_iff

#check @TopComb.RotationGroup.eventually_apply_dihedral_eq
/--
info: 'TopComb.RotationGroup.eventually_apply_dihedral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.eventually_apply_dihedral_eq

#check @TopComb.RotationGroup.HasPoleType.card_fixedCosets_dihedral
/--
info: 'TopComb.RotationGroup.HasPoleType.card_fixedCosets_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.HasPoleType.card_fixedCosets_dihedral

#check @TopComb.RotationGroup.card_fixedCosets_dihedral_two_mul
/--
info: 'TopComb.RotationGroup.card_fixedCosets_dihedral_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_fixedCosets_dihedral_two_mul

#check @TopComb.RotationGroup.mark_orbit_icosahedral
/--
info: 'TopComb.RotationGroup.mark_orbit_icosahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_orbit_icosahedral

#check @TopComb.RotationGroup.mark_orbit_octahedral
/--
info: 'TopComb.RotationGroup.mark_orbit_octahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_orbit_octahedral

#check @TopComb.RotationGroup.mark_orbit_tetrahedral
/--
info: 'TopComb.RotationGroup.mark_orbit_tetrahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_orbit_tetrahedral

#check @TopComb.RotationGroup.mark_orbit_circleNormalizer
/--
info: 'TopComb.RotationGroup.mark_orbit_circleNormalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_orbit_circleNormalizer

#check @TopComb.RotationGroup.mark_orbit_dihedral
/--
info: 'TopComb.RotationGroup.mark_orbit_dihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_orbit_dihedral

#check @TopComb.RotationGroup.isIdempotentElem_iff
/--
info: 'TopComb.RotationGroup.isIdempotentElem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.isIdempotentElem_iff

#check @TopComb.RotationGroup.card_isIdempotentElem
/--
info: 'TopComb.RotationGroup.card_isIdempotentElem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_isIdempotentElem

#check @TopComb.RotationGroup.mem_perfectSubgroups_SO3_iff
/--
info: 'TopComb.RotationGroup.mem_perfectSubgroups_SO3_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mem_perfectSubgroups_SO3_iff

#check @TopComb.RotationGroup.ncard_perfectClasses_SO3
/--
info: 'TopComb.RotationGroup.ncard_perfectClasses_SO3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.ncard_perfectClasses_SO3

#check @TopComb.RotationGroup.exists_unit_ghost_eq_iff
/--
info: 'TopComb.RotationGroup.exists_unit_ghost_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_unit_ghost_eq_iff

#check @TopComb.RotationGroup.mark_unitHom_mul
/--
info: 'TopComb.RotationGroup.mark_unitHom_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.mark_unitHom_mul

#check @TopComb.RotationGroup.exists_unit_notMem_range_unitHom
/--
info: 'TopComb.RotationGroup.exists_unit_notMem_range_unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_unit_notMem_range_unitHom
