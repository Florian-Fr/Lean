module

import TopComb.TransformationGroups.ToralProduct

/-!
# Axiom audit for toral actions on tori

`TransformationGroups/ToralProductLattice.lean` and `TransformationGroups/ToralProduct.lean`:
split injections of lattices, the lifted action of `ℝʳ` on `ℝᵏ`, the Smith step, Haar averaging,
and Theorem IV.9.5 of Bredon, *Introduction to Compact Transformation Groups* (p. 216). Every
guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Torus.exists_comp_eq_id_of_prime_dvd

/--
info: 'TopComb.Torus.exists_comp_eq_id_of_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_comp_eq_id_of_prime_dvd

#check @TopComb.Torus.injective_of_prime_dvd

/--
info: 'TopComb.Torus.injective_of_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.injective_of_prime_dvd

#check @TopComb.Torus.mem_range_of_smul_mem_range

/--
info: 'TopComb.Torus.mem_range_of_smul_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.mem_range_of_smul_mem_range

#check @TopComb.Torus.isModCohomologyDisk_euclideanSpace

/--
info: 'TopComb.Torus.isModCohomologyDisk_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isModCohomologyDisk_euclideanSpace

#check @TopComb.Torus.exists_apply_eq_of_pow_eq_one

/--
info: 'TopComb.Torus.exists_apply_eq_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_apply_eq_of_pow_eq_one

#check @TopComb.Torus.exists_isLiftedAction

/--
info: 'TopComb.Torus.exists_isLiftedAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_isLiftedAction

#check @TopComb.Torus.IsLiftedAction.apply_eq_add

/--
info: 'TopComb.Torus.IsLiftedAction.apply_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.IsLiftedAction.apply_eq_add

#check @TopComb.Torus.IsLiftedAction.cover_apply_zero

/--
info: 'TopComb.Torus.IsLiftedAction.cover_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.IsLiftedAction.cover_apply_zero

#check @TopComb.Torus.IsLiftedAction.eq_one_of_apply_zero_eq_smul

/--
info: 'TopComb.Torus.IsLiftedAction.eq_one_of_apply_zero_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.IsLiftedAction.eq_one_of_apply_zero_eq_smul

#check @TopComb.Torus.intVec

/--
info: 'TopComb.Torus.intVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.intVec

#check @TopComb.Torus.intVec_apply

/--
info: 'TopComb.Torus.intVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.intVec_apply

#check @TopComb.Torus.intVec_injective

/--
info: 'TopComb.Torus.intVec_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.intVec_injective

#check @TopComb.Torus.cover_eq_zero_iff_exists_intVec

/--
info: 'TopComb.Torus.cover_eq_zero_iff_exists_intVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cover_eq_zero_iff_exists_intVec

#check @TopComb.Torus.realExt

/--
info: 'TopComb.Torus.realExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.realExt

#check @TopComb.Torus.continuous_realExt

/--
info: 'TopComb.Torus.continuous_realExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.continuous_realExt

#check @TopComb.Torus.realExt_intVec

/--
info: 'TopComb.Torus.realExt_intVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.realExt_intVec

#check @TopComb.Torus.cover_realExt

/--
info: 'TopComb.Torus.cover_realExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cover_realExt

#check @TopComb.Torus.IsLiftedAction.exists_realExt

/--
info: 'TopComb.Torus.IsLiftedAction.exists_realExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.IsLiftedAction.exists_realExt

#check @TopComb.Torus.isProbabilityMeasure_volume_torus

/--
info: 'TopComb.Torus.isProbabilityMeasure_volume_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isProbabilityMeasure_volume_torus

#check @TopComb.Torus.exists_continuous_comp_cover

/--
info: 'TopComb.Torus.exists_continuous_comp_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_continuous_comp_cover

#check @TopComb.Torus.IsLiftedAction.exists_average

/--
info: 'TopComb.Torus.IsLiftedAction.exists_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.IsLiftedAction.exists_average

#check @TopComb.Torus.exists_equivariant_map

/--
info: 'TopComb.Torus.exists_equivariant_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_equivariant_map

#check @TopComb.Torus.exists_homeomorph_prod_of_equivariant

/--
info: 'TopComb.Torus.exists_homeomorph_prod_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_homeomorph_prod_of_equivariant

#check @TopComb.Torus.exists_homeomorph_prod_orbitRel_quotient

/--
info: 'TopComb.Torus.exists_homeomorph_prod_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_homeomorph_prod_orbitRel_quotient
