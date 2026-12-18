module

import TopComb.Cech.Spheres

/-!
# Axiom audit for Smith's theorems on spheres and disks in Čech cohomology

`Cech/Spheres.lean`: invariance of Čech cohomology under homeomorphisms, `Ȟ⁰` of nonempty and of
empty spaces, fixed point sets of normal subgroups, and Theorem III.7.11 of Bredon,
*Introduction to Compact Transformation Groups* (p. 145). Every guarded axiom list is contained
in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.cohomologyMap_eq_id

/--
info: 'TopComb.Cech.cohomologyMap_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_id

#check @TopComb.Cech.cohomologyIsoOfHomeomorph

/--
info: 'TopComb.Cech.cohomologyIsoOfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfHomeomorph

#check @TopComb.Cech.GCovering.nerveRel_empty

/--
info: 'TopComb.Cech.GCovering.nerveRel_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_empty

#check @TopComb.Cech.pointCovering

/--
info: 'TopComb.Cech.pointCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointCovering

#check @TopComb.Cech.isTerminalPointCovering

/--
info: 'TopComb.Cech.isTerminalPointCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isTerminalPointCovering

#check @TopComb.Cech.one_le_rankENat_cohomology_point

/--
info: 'TopComb.Cech.one_le_rankENat_cohomology_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_cohomology_point

#check @TopComb.Cech.one_le_rankENat_cohomology_zero

/--
info: 'TopComb.Cech.one_le_rankENat_cohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_cohomology_zero

#check @TopComb.Cech.rankENat_cohomology_of_isEmpty

/--
info: 'TopComb.Cech.rankENat_cohomology_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_of_isEmpty

#check @TopComb.Cech.paracompactSpace_fixedPoints

/--
info: 'TopComb.Cech.paracompactSpace_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_fixedPoints

#check @TopComb.Cech.Finitistic.fixedPoints

/--
info: 'TopComb.Cech.Finitistic.fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic.fixedPoints

#check @TopComb.Cech.fixedPointsHomeomorphOfSubsingleton

/--
info: 'TopComb.Cech.fixedPointsHomeomorphOfSubsingleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsHomeomorphOfSubsingleton

#check @TopComb.Cech.continuousConstSMul_quotient_fixedPoints

/--
info: 'TopComb.Cech.continuousConstSMul_quotient_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_quotient_fixedPoints

#check @TopComb.Cech.fixedPointsQuotientHomeomorph

/--
info: 'TopComb.Cech.fixedPointsQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsQuotientHomeomorph

#check @TopComb.Cech.IsModCohomologySphere

/--
info: 'TopComb.Cech.IsModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere

#check @TopComb.Cech.IsModCohomologyDisk

/--
info: 'TopComb.Cech.IsModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk

#check @TopComb.Cech.IsModCohomologySphere.of_homeomorph

/--
info: 'TopComb.Cech.IsModCohomologySphere.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.of_homeomorph

#check @TopComb.Cech.IsModCohomologyDisk.of_homeomorph

/--
info: 'TopComb.Cech.IsModCohomologyDisk.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.of_homeomorph

#check @TopComb.Cech.exists_fixed_ranks

/--
info: 'TopComb.Cech.exists_fixed_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_fixed_ranks

#check @TopComb.Cech.prime_fixed_isModCohomologySphere

/--
info: 'TopComb.Cech.prime_fixed_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prime_fixed_isModCohomologySphere

#check @TopComb.Cech.prime_fixed_isModCohomologyDisk

/--
info: 'TopComb.Cech.prime_fixed_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prime_fixed_isModCohomologyDisk

#check @TopComb.Cech.card_quotient_lt_of_card_eq_prime

/--
info: 'TopComb.Cech.card_quotient_lt_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_quotient_lt_of_card_eq_prime

#check @TopComb.Cech.fixed_isModCohomologySphere_of_card

/--
info: 'TopComb.Cech.fixed_isModCohomologySphere_of_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_isModCohomologySphere_of_card

#check @TopComb.Cech.fixed_isModCohomologyDisk_of_card

/--
info: 'TopComb.Cech.fixed_isModCohomologyDisk_of_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_isModCohomologyDisk_of_card

#check @TopComb.Cech.fixed_isModCohomologySphere

/--
info: 'TopComb.Cech.fixed_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_isModCohomologySphere

#check @TopComb.Cech.fixed_isModCohomologyDisk

/--
info: 'TopComb.Cech.fixed_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_isModCohomologyDisk
