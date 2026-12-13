import ErdosKneser

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms: the
results of arXiv:1712.03456 in `ErdosKneser`, and the library theorems they restate. -/

#check ErdosKneser.MultiColoringOn
#check ErdosKneser.MultiColoring
#check ErdosKneser.blockCol
#check ErdosKneser.b
#check ErdosKneser.PartBound
#check ErdosKneser.IsWide
#check ErdosKneser.blowup
#check ErdosKneser.Conjecture_3_3
#check ErdosKneser.Conjecture_3_5
#check ErdosKneser.Conjecture_4_1
#check ErdosKneser.theorem_1_1
#check ErdosKneser.lemma_2_1
#check ErdosKneser.lemma_2_2
#check ErdosKneser.lemma_3_1
#check ErdosKneser.multiColoringOn_blockCol
#check ErdosKneser.lemma_3_2
#check ErdosKneser.lemma_3_4
#check ErdosKneser.theorem_3_6
#check ErdosKneser.theorem_3_7
#check ErdosKneser.theorem_3_7_uniform
#check ErdosKneser.theorem_4_2
#check ErdosKneser.theorem_5_1_of_dvd
#check ErdosKneser.tcdWitness_wide
#check ErdosKneser.corollary_5_2_of_dvd
#check ErdosKneser.corollary_5_2_uniform_of_dvd
#check ErdosKneser.theorem_5_1_weak
#check ErdosKneser.tcdWitness_wide_weak
#check ErdosKneser.corollary_5_2_weak
#check ErdosKneser.corollary_5_2_uniform_weak
#check ErdosKneser.liftWide
#check ErdosKneser.isWide_of_image_eq
#check ErdosKneser.remark_6_1_of_dvd
#check ErdosKneser.remark_6_1_weak
#check ErdosKneser.remark_6_1_unit
#check ErdosKneser.remark_6_2
#check ErdosKneser.familyColorable_blowup
#check ErdosKneser.remark_6_2_of_image_mem
#check ErdosKneser.partBound_b
#check ErdosKneser.partBound_two_two
#check ErdosKneser.partBound_prime
#check TopComb.not_familyColorable_transversal_of_tcdWitness
#check TopComb.tcdWitness_kSets
#check TopComb.familyColorable_kSets
#check TopComb.not_familyColorable_two_stable

/--
info: 'ErdosKneser.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_1_1

/--
info: 'ErdosKneser.lemma_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.lemma_2_1

/--
info: 'ErdosKneser.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.lemma_2_2

/--
info: 'ErdosKneser.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.lemma_3_1

/--
info: 'ErdosKneser.multiColoringOn_blockCol' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.multiColoringOn_blockCol

/--
info: 'ErdosKneser.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.lemma_3_2

/--
info: 'ErdosKneser.lemma_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.lemma_3_4

/--
info: 'ErdosKneser.theorem_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_3_6

/--
info: 'ErdosKneser.theorem_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_3_7

/--
info: 'ErdosKneser.theorem_3_7_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_3_7_uniform

/--
info: 'ErdosKneser.theorem_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_4_2

/--
info: 'ErdosKneser.theorem_5_1_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_5_1_of_dvd

/--
info: 'ErdosKneser.tcdWitness_wide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.tcdWitness_wide

/--
info: 'ErdosKneser.corollary_5_2_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.corollary_5_2_of_dvd

/--
info: 'ErdosKneser.corollary_5_2_uniform_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.corollary_5_2_uniform_of_dvd

/--
info: 'ErdosKneser.theorem_5_1_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.theorem_5_1_weak

/--
info: 'ErdosKneser.tcdWitness_wide_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.tcdWitness_wide_weak

/--
info: 'ErdosKneser.corollary_5_2_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.corollary_5_2_weak

/--
info: 'ErdosKneser.corollary_5_2_uniform_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.corollary_5_2_uniform_weak

/--
info: 'ErdosKneser.isWide_of_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.isWide_of_image_eq

/--
info: 'ErdosKneser.remark_6_1_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.remark_6_1_of_dvd

/--
info: 'ErdosKneser.remark_6_1_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.remark_6_1_weak

/--
info: 'ErdosKneser.remark_6_1_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.remark_6_1_unit

/--
info: 'ErdosKneser.remark_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.remark_6_2

/--
info: 'ErdosKneser.familyColorable_blowup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.familyColorable_blowup

/--
info: 'ErdosKneser.remark_6_2_of_image_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.remark_6_2_of_image_mem

/--
info: 'ErdosKneser.partBound_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.partBound_b

/--
info: 'ErdosKneser.partBound_two_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.partBound_two_two

/--
info: 'ErdosKneser.partBound_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosKneser.partBound_prime

/--
info: 'TopComb.not_familyColorable_transversal_of_tcdWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_transversal_of_tcdWitness

/--
info: 'TopComb.tcdWitness_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tcdWitness_kSets

/--
info: 'TopComb.familyColorable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_kSets

/--
info: 'TopComb.not_familyColorable_two_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_two_stable
