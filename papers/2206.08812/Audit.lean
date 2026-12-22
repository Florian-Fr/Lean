module

import VietorisThickening

/-! Statements of the formalized results of arXiv:2206.08812 and a `#print axioms` guard for
each. -/

#check VietorisThickening.vietorisComplex

#check VietorisThickening.Thickening

#check VietorisThickening.UniformlyBounded

#check VietorisThickening.M

#check VietorisThickening.FiniteProbability.mass

#check VietorisThickening.ripsCover

#check VietorisThickening.ballCover

#check VietorisThickening.FiniteProbability.PartialCoupling

#check VietorisThickening.FiniteProbability.PartialCoupling.completion

#check VietorisThickening.mCover

#check VietorisThickening.MCP

#check VietorisThickening.PumpingConvex

#check VietorisThickening.FiniteProbability.pump

#check VietorisThickening.IsPumpingFamily

#check VietorisThickening.massGt

#check VietorisThickening.IsAdmissibleRadius

#check VietorisThickening.tildeRadius

#check VietorisThickening.mTildeStage

#check VietorisThickening.mTilde

#check VietorisThickening.mTildeCover

#check VietorisThickening.mTildeOpen

#check VietorisThickening.vietorisComplex_ripsCover

#check VietorisThickening.uniformlyBounded_ripsCover

#check VietorisThickening.vietorisComplex_ballCover

#check VietorisThickening.nerve_ballCover

#check VietorisThickening.uniformlyBounded_ballCover

#check VietorisThickening.lemma_2_1

#check VietorisThickening.lemma_2_2

#check VietorisThickening.contractibleSpace_M

#check VietorisThickening.iUnion_mCover

#check VietorisThickening.iInter_mCover

#check VietorisThickening.contractibleSpace_iInter_mCover

#check VietorisThickening.nerve_mCover

#check VietorisThickening.not_isOpen_mCover

#check VietorisThickening.lemma_4_3

#check VietorisThickening.IsPumpingFamily.mem_nerve_iff

#check VietorisThickening.IsPumpingFamily.contractibleSpace

#check VietorisThickening.isPumpingFamily_massGt

#check VietorisThickening.isPumpingFamily_mTilde

#check VietorisThickening.nonempty_mTildeOpen

#check VietorisThickening.proposition_4_4

#check VietorisThickening.proposition_4_4_nerve

#check VietorisThickening.isAdmissibleRadius_tildeRadius

#check VietorisThickening.proposition_4_4_exists

#check VietorisThickening.separableSpace_finiteProbability

#check VietorisThickening.lemma_5_2

#check VietorisThickening.theorem_2

#check VietorisThickening.HomotopyGroupsIso

#check VietorisThickening.lemma_5_1

#check VietorisThickening.lemma_5_1_mulEquiv

#check VietorisThickening.isWeakHomotopyEquivalence_toThickening

#check VietorisThickening.homotopyGroupsIso_of_eq_vietorisComplex

#check VietorisThickening.theorem_1

#check VietorisThickening.theorem_1_vietorisRips

#check VietorisThickening.theorem_1_cech

/--
info: 'VietorisThickening.vietorisComplex_ripsCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.vietorisComplex_ripsCover

/--
info: 'VietorisThickening.uniformlyBounded_ripsCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.uniformlyBounded_ripsCover

/--
info: 'VietorisThickening.vietorisComplex_ballCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.vietorisComplex_ballCover

/--
info: 'VietorisThickening.nerve_ballCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.nerve_ballCover

/--
info: 'VietorisThickening.uniformlyBounded_ballCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.uniformlyBounded_ballCover

/--
info: 'VietorisThickening.lemma_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_2_1

/--
info: 'VietorisThickening.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_2_2

/--
info: 'VietorisThickening.contractibleSpace_M' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.contractibleSpace_M

/--
info: 'VietorisThickening.iUnion_mCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.iUnion_mCover

/--
info: 'VietorisThickening.iInter_mCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.iInter_mCover

/--
info: 'VietorisThickening.contractibleSpace_iInter_mCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.contractibleSpace_iInter_mCover

/--
info: 'VietorisThickening.nerve_mCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.nerve_mCover

/--
info: 'VietorisThickening.not_isOpen_mCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.not_isOpen_mCover

/--
info: 'VietorisThickening.lemma_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_4_3

/--
info: 'VietorisThickening.IsPumpingFamily.mem_nerve_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.IsPumpingFamily.mem_nerve_iff

/--
info: 'VietorisThickening.IsPumpingFamily.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.IsPumpingFamily.contractibleSpace

/--
info: 'VietorisThickening.isPumpingFamily_massGt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.isPumpingFamily_massGt

/--
info: 'VietorisThickening.isPumpingFamily_mTilde' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.isPumpingFamily_mTilde

/--
info: 'VietorisThickening.nonempty_mTildeOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.nonempty_mTildeOpen

/--
info: 'VietorisThickening.proposition_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.proposition_4_4

/--
info: 'VietorisThickening.proposition_4_4_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.proposition_4_4_nerve

/--
info: 'VietorisThickening.isAdmissibleRadius_tildeRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.isAdmissibleRadius_tildeRadius

/--
info: 'VietorisThickening.proposition_4_4_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.proposition_4_4_exists

/--
info: 'VietorisThickening.separableSpace_finiteProbability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.separableSpace_finiteProbability

/--
info: 'VietorisThickening.lemma_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_5_2

/--
info: 'VietorisThickening.theorem_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.theorem_2

/--
info: 'VietorisThickening.lemma_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_5_1

/--
info: 'VietorisThickening.lemma_5_1_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.lemma_5_1_mulEquiv

/--
info: 'VietorisThickening.isWeakHomotopyEquivalence_toThickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.isWeakHomotopyEquivalence_toThickening

/--
info: 'VietorisThickening.homotopyGroupsIso_of_eq_vietorisComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.homotopyGroupsIso_of_eq_vietorisComplex

/--
info: 'VietorisThickening.theorem_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.theorem_1

/--
info: 'VietorisThickening.theorem_1_vietorisRips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.theorem_1_vietorisRips

/--
info: 'VietorisThickening.theorem_1_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.theorem_1_cech

#check VietorisThickening.vietoris_nerve
/--
info: 'VietorisThickening.vietoris_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.vietoris_nerve

#check VietorisThickening.virk_theorem_3_9_lt
/--
info: 'VietorisThickening.virk_theorem_3_9_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.virk_theorem_3_9_lt

#check VietorisThickening.virk_theorem_3_9_le
/--
info: 'VietorisThickening.virk_theorem_3_9_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.virk_theorem_3_9_le

#check VietorisThickening.virk_theorem_3_9_lt_support
/--
info: 'VietorisThickening.virk_theorem_3_9_lt_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.virk_theorem_3_9_lt_support

#check VietorisThickening.virk_theorem_3_9_le_support
/--
info: 'VietorisThickening.virk_theorem_3_9_le_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VietorisThickening.virk_theorem_3_9_le_support
