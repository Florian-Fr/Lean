import TopComb.GroupTheory.AlternatingRelations
import TopComb.GroupTheory.BinaryAlternating
import TopComb.GroupTheory.CentralExtensionHomology
import TopComb.GroupTheory.BinaryAlternatingThree
import TopComb.GroupTheory.AlternatingTripleCover
import TopComb.GroupTheory.CentralExtensionCommutator
import TopComb.GroupTheory.CentralExtensionHomologyCard
import TopComb.MetricThickening.CriticalSphere.RotationQuotientLowHomology
import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralLowHomology
import TopComb.Rips.Plateau.LowHomology

/-! Audit: Lemma 4.2 of arXiv:2612.10355 on the homology of the space of inscribed regular simplices
in degrees one and two, and the central extensions of the binary alternating groups. -/

#check @TopComb.StarCycle.closure_cycle
#check @TopComb.StarCycle.eq_one_of_mem_closure
#check @TopComb.StarCycle.IsBinaryCover.exists_section_of_lift
#check @TopComb.StarCycle.IsBinaryCover.exists_section
#check @TopComb.isZero_groupHomologyTwo_zmod_of_split_central_extensions
#check @TopComb.exists_nsmul_eq_of_isZero_zmod
#check @TopComb.eq_zero_of_nsmul_of_divisible
#check @TopComb.isZero_homology_zmod_of_coprime_torsion
#check @TopComb.CriticalSphere.isBinaryCover_spinSimplex
#check @TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_zmod
#check @TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology_zmod
#check @TopComb.CriticalSphere.isZero_rotationQuotientFirstHomology_modTwo
#check @TopComb.StarCycle.IsBinaryCover.exists_section_three
#check @TopComb.StarCycle.IsBinaryCover.exists_section_of_commute
#check @TopComb.StarCycle.IsBinaryCover.exists_extension_of_relations
#check @TopComb.StarCycle.TripleCover.exists_extension
#check @TopComb.card_groupCohomologyTwo_of_commutator
#check @TopComb.card_groupHomology_zmod
#check @TopComb.nonempty_homology_addEquiv_zmod
#check @TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_modThree
#check @TopComb.CriticalSphere.card_groupHomologyTwo_spinSimplex_modThree
#check @TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology
#check @TopComb.CriticalSphere.nonempty_rotationQuotientSecondHomology_addEquiv
#check @TopComb.Rips.Plateau.homology_simplexSpace
#check @TopComb.Rips.Plateau.isZero_homology_simplexSpace_modTwo

/--
info: 'TopComb.StarCycle.closure_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.closure_cycle

/--
info: 'TopComb.StarCycle.eq_one_of_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.eq_one_of_mem_closure

/--
info: 'TopComb.StarCycle.IsBinaryCover.exists_section_of_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.IsBinaryCover.exists_section_of_lift

/--
info: 'TopComb.StarCycle.IsBinaryCover.exists_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.IsBinaryCover.exists_section

/--
info: 'TopComb.isZero_groupHomologyTwo_zmod_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_groupHomologyTwo_zmod_of_split_central_extensions

/--
info: 'TopComb.exists_nsmul_eq_of_isZero_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nsmul_eq_of_isZero_zmod

/--
info: 'TopComb.eq_zero_of_nsmul_of_divisible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_nsmul_of_divisible

/--
info: 'TopComb.isZero_homology_zmod_of_coprime_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_homology_zmod_of_coprime_torsion

/--
info: 'TopComb.CriticalSphere.isBinaryCover_spinSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isBinaryCover_spinSimplex

/--
info: 'TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_zmod

/--
info: 'TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology_zmod

/--
info: 'TopComb.CriticalSphere.isZero_rotationQuotientFirstHomology_modTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isZero_rotationQuotientFirstHomology_modTwo

/--
info: 'TopComb.StarCycle.IsBinaryCover.exists_section_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.IsBinaryCover.exists_section_three

/--
info: 'TopComb.StarCycle.IsBinaryCover.exists_section_of_commute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.IsBinaryCover.exists_section_of_commute

/--
info: 'TopComb.StarCycle.IsBinaryCover.exists_extension_of_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.IsBinaryCover.exists_extension_of_relations

/--
info: 'TopComb.StarCycle.TripleCover.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCycle.TripleCover.exists_extension

/--
info: 'TopComb.card_groupCohomologyTwo_of_commutator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_groupCohomologyTwo_of_commutator

/--
info: 'TopComb.card_groupHomology_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_groupHomology_zmod

/--
info: 'TopComb.nonempty_homology_addEquiv_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_addEquiv_zmod

/--
info: 'TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_modThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isZero_groupHomologyTwo_spinSimplex_modThree

/--
info: 'TopComb.CriticalSphere.card_groupHomologyTwo_spinSimplex_modThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.card_groupHomologyTwo_spinSimplex_modThree

/--
info: 'TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.isZero_rotationQuotientSecondHomology

/--
info: 'TopComb.CriticalSphere.nonempty_rotationQuotientSecondHomology_addEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CriticalSphere.nonempty_rotationQuotientSecondHomology_addEquiv

/--
info: 'TopComb.Rips.Plateau.homology_simplexSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.homology_simplexSpace

/--
info: 'TopComb.Rips.Plateau.isZero_homology_simplexSpace_modTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.isZero_homology_simplexSpace_modTwo
