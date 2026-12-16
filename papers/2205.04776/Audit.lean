import ColorfulWords

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms: the
results of arXiv:2205.04776 in `ColorfulWords`, and the library theorems they rely on. -/

#check ColorfulWords.proposition_9
#check ColorfulWords.lemma_13
#check ColorfulWords.minimalColorful_stretchedPts
#check ColorfulWords.theorem_4_forward
#check ColorfulWords.example_5
#check ColorfulWords.isColorfulWord_pair_iff
#check ColorfulWords.hasColorful_pair_iff_alt
#check ColorfulWords.WordRepresents
#check ColorfulWords.IsWordRepresentable
#check ColorfulWords.hasColorful_singleton_iff
#check ColorfulWords.wordRepresents_iff_of_represents
#check ColorfulWords.remark_6
#check ColorfulWords.remark_6_cliqueFree
#check ColorfulWords.theorem_14
#check ColorfulWords.exists_two_le_choose_lt
#check ColorfulWords.theorem_1
#check ColorfulWords.lemma_15
#check ColorfulWords.proposition_16
#check ColorfulWords.colorfullyRepresentable_of_facets
#check ColorfulWords.proposition_18
#check ColorfulWords.proposition_20
#check ColorfulWords.ColorfullyRepresentable.mono
#check ColorfulWords.hasColorful_iff_iInter_nonempty
#check ColorfulWords.theorem_12
#check ColorfulWords.theorem_4_backward
#check ColorfulWords.theorem_4
#check ColorfulWords.corollary_17
#check ColorfulWords.corollary_19
#check ColorfulWords.proposition_20_tverberg
#check TopComb.StrongGeneralPosition
#check TopComb.FullyIndependent
#check ColorfulWords.theorem_11
#check TopComb.exists_isTverbergTuple_card_le
#check TopComb.isColorfulTuple_iff_minimal
#check TopComb.exists_subseq_isColorfulTuple_iff
#check TopComb.exists_subset_strongGeneralPosition_fullyIndependent
#check TopComb.LinearFullyIndependent.insert

/-- info: 'ColorfulWords.proposition_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.proposition_9

/-- info: 'ColorfulWords.lemma_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.lemma_13

/-- info: 'ColorfulWords.minimalColorful_stretchedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.minimalColorful_stretchedPts

/-- info: 'ColorfulWords.theorem_4_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_4_forward

/-- info: 'ColorfulWords.example_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.example_5

/-- info: 'ColorfulWords.isColorfulWord_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.isColorfulWord_pair_iff

/-- info: 'ColorfulWords.hasColorful_pair_iff_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.hasColorful_pair_iff_alt

/-- info: 'ColorfulWords.hasColorful_singleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.hasColorful_singleton_iff

/-- info: 'ColorfulWords.wordRepresents_iff_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.wordRepresents_iff_of_represents

/-- info: 'ColorfulWords.remark_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.remark_6

/-- info: 'ColorfulWords.remark_6_cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.remark_6_cliqueFree

/-- info: 'ColorfulWords.theorem_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_14

/-- info: 'ColorfulWords.exists_two_le_choose_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.exists_two_le_choose_lt

/-- info: 'ColorfulWords.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_1

/-- info: 'ColorfulWords.lemma_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.lemma_15

/-- info: 'ColorfulWords.proposition_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.proposition_16

/-- info: 'ColorfulWords.colorfullyRepresentable_of_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.colorfullyRepresentable_of_facets

/-- info: 'ColorfulWords.proposition_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.proposition_18

/-- info: 'ColorfulWords.proposition_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.proposition_20

/-- info: 'ColorfulWords.ColorfullyRepresentable.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.ColorfullyRepresentable.mono

/-- info: 'ColorfulWords.hasColorful_iff_iInter_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.hasColorful_iff_iInter_nonempty

/-- info: 'ColorfulWords.theorem_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_12

/-- info: 'ColorfulWords.theorem_4_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_4_backward

/-- info: 'ColorfulWords.theorem_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_4

/-- info: 'ColorfulWords.corollary_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.corollary_17

/-- info: 'ColorfulWords.corollary_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.corollary_19

/-- info: 'ColorfulWords.proposition_20_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.proposition_20_tverberg

/-- info: 'ColorfulWords.theorem_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ColorfulWords.theorem_11

/-- info: 'TopComb.exists_isTverbergTuple_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isTverbergTuple_card_le

/-- info: 'TopComb.isColorfulTuple_iff_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isColorfulTuple_iff_minimal

/-- info: 'TopComb.exists_subseq_isColorfulTuple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_subseq_isColorfulTuple_iff

/--
info: 'TopComb.exists_subset_strongGeneralPosition_fullyIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_subset_strongGeneralPosition_fullyIndependent

/-- info: 'TopComb.LinearFullyIndependent.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.LinearFullyIndependent.insert
