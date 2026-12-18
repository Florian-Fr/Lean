module

import TopComb.Cech.ToralSpheres

/-!
# Axiom audit for toral actions on Čech cohomology spheres and disks

`Cech/TorusDensity.lean`, `Cech/IntegralSpheres.lean` and `Cech/ToralSpheres.lean`: the density
of the elements of prime power order in tori, the reduction `X^G = X^g`, integral Čech
cohomology spheres and disks from their mod `p` reductions, and Theorems III.10.2 and III.10.3 of
Bredon, *Introduction to Compact Transformation Groups* (p. 159). Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.dense_int_div_pow

/--
info: 'TopComb.Cech.dense_int_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.dense_int_div_pow

#check @TopComb.Cech.dense_mul_int_div_pow

/--
info: 'TopComb.Cech.dense_mul_int_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.dense_mul_int_div_pow

#check @TopComb.Cech.dense_circle_pow_prime_pow_eq_one

/--
info: 'TopComb.Cech.dense_circle_pow_prime_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.dense_circle_pow_prime_pow_eq_one

#check @TopComb.Cech.exists_orderOf_eq_prime_pow

/--
info: 'TopComb.Cech.exists_orderOf_eq_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_orderOf_eq_prime_pow

#check @TopComb.Cech.dense_torus_orderOf_eq_prime_pow

/--
info: 'TopComb.Cech.dense_torus_orderOf_eq_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.dense_torus_orderOf_eq_prime_pow

#check @TopComb.Cech.interior_subgroup_eq_empty

/--
info: 'TopComb.Cech.interior_subgroup_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.interior_subgroup_eq_empty

#check @TopComb.Cech.exists_mem_forall_notMem_of_dense

/--
info: 'TopComb.Cech.exists_mem_forall_notMem_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_mem_forall_notMem_of_dense

#check @TopComb.Cech.isClosed_stabilizer

/--
info: 'TopComb.Cech.isClosed_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_stabilizer

#check @TopComb.Cech.mem_fixedPoints_zpowers_iff

/--
info: 'TopComb.Cech.mem_fixedPoints_zpowers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_zpowers_iff

#check @TopComb.Cech.exists_fixedPoints_eq_zpowers

/--
info: 'TopComb.Cech.exists_fixedPoints_eq_zpowers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_fixedPoints_eq_zpowers

#check @TopComb.Cech.exists_fixedPoints_eq_zpowers_torus

/--
info: 'TopComb.Cech.exists_fixedPoints_eq_zpowers_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_fixedPoints_eq_zpowers_torus

#check @TopComb.Cech.addGroupFG_of_moduleFinite

/--
info: 'TopComb.Cech.addGroupFG_of_moduleFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.addGroupFG_of_moduleFinite

#check @TopComb.Cech.exists_forall_nsmul_ne_of_torsion

/--
info: 'TopComb.Cech.exists_forall_nsmul_ne_of_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_forall_nsmul_ne_of_torsion

#check @TopComb.Cech.exists_addEquiv_fin_of_prime_torsion

/--
info: 'TopComb.Cech.exists_addEquiv_fin_of_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_addEquiv_fin_of_prime_torsion

#check @TopComb.Cech.rankENat_ne_zero_of_nontrivial

/--
info: 'TopComb.Cech.rankENat_ne_zero_of_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_ne_zero_of_nontrivial

#check @TopComb.Cech.rankENat_ne_zero_of_prime_torsion

/--
info: 'TopComb.Cech.rankENat_ne_zero_of_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_ne_zero_of_prime_torsion

#check @TopComb.Cech.rankENat_ne_zero_of_forall_nsmul_ne

/--
info: 'TopComb.Cech.rankENat_ne_zero_of_forall_nsmul_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_ne_zero_of_forall_nsmul_ne

#check @TopComb.Cech.rankENat_eq_of_addEquiv

/--
info: 'TopComb.Cech.rankENat_eq_of_addEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_eq_of_addEquiv

#check @TopComb.Cech.eq_zero_of_prime_smul_eq_zero_zero

/--
info: 'TopComb.Cech.eq_zero_of_prime_smul_eq_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_smul_eq_zero_zero

#check @TopComb.Cech.IsIntCohomologyDisk

/--
info: 'TopComb.Cech.IsIntCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyDisk

#check @TopComb.Cech.IsIntCohomologyDisk.isModCohomologyDisk

/--
info: 'TopComb.Cech.IsIntCohomologyDisk.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyDisk.isModCohomologyDisk

#check @TopComb.Cech.IsModCohomologyDisk.eq

/--
info: 'TopComb.Cech.IsModCohomologyDisk.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.eq

#check @TopComb.Cech.IsModCohomologySphere.eq

/--
info: 'TopComb.Cech.IsModCohomologySphere.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.eq

#check @TopComb.Cech.exists_reduction_ne_zero

/--
info: 'TopComb.Cech.exists_reduction_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_reduction_ne_zero

#check @TopComb.Cech.eq_zero_of_prime_smul_eq_zero_one

/--
info: 'TopComb.Cech.eq_zero_of_prime_smul_eq_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_smul_eq_zero_one

#check @TopComb.Cech.isIntCohomologyDisk_of_forall_prime

/--
info: 'TopComb.Cech.isIntCohomologyDisk_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologyDisk_of_forall_prime

#check @TopComb.Cech.isIntCohomologySphere_of_forall_prime

/--
info: 'TopComb.Cech.isIntCohomologySphere_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_of_forall_prime

#check @TopComb.Cech.torus_fixed_isModCohomologySphere

/--
info: 'TopComb.Cech.torus_fixed_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isModCohomologySphere

#check @TopComb.Cech.torus_fixed_isModCohomologyDisk

/--
info: 'TopComb.Cech.torus_fixed_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isModCohomologyDisk

#check @TopComb.Cech.torus_fixed_isIntCohomologySphere

/--
info: 'TopComb.Cech.torus_fixed_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isIntCohomologySphere

#check @TopComb.Cech.torus_fixed_isIntCohomologyDisk

/--
info: 'TopComb.Cech.torus_fixed_isIntCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isIntCohomologyDisk
