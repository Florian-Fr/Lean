import RandomThresholds.IncidenceEntropy

/-! Axiom-regression guards for the sparse incidence-tree entropy. -/

/-- info: 'RandomThresholds.IncidenceWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncidenceWord

/-- info: 'RandomThresholds.incidenceBlockData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceBlockData

/-- info: 'RandomThresholds.incidenceBlockData_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceBlockData_card

/-- info: 'RandomThresholds.incidenceOriginalSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceOriginalSlots

/-- info: 'RandomThresholds.incidenceOriginalSlots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceOriginalSlots_card

/-- info: 'RandomThresholds.incidenceOriginalSlots_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceOriginalSlots_count

/-- info: 'RandomThresholds.incidenceBlockData_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceBlockData_mem

/-- info: 'RandomThresholds.incidenceWordCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceWordCode

/-- info: 'RandomThresholds.incidenceWordCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceWordCode_injective

/-- info: 'RandomThresholds.incidenceWord_card_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceWord_card_bound

/-- info: 'RandomThresholds.incidenceWord_card_bound_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceWord_card_bound_labels

/-- info: 'RandomThresholds.IncTree' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncTree

/-- info: 'RandomThresholds.IncForest' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncForest

/-- info: 'RandomThresholds.IncTree.color' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.color

/-- info: 'RandomThresholds.IncForest.childCount' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.childCount

/-- info: 'RandomThresholds.IncTree.alternating' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.alternating

/-- info: 'RandomThresholds.IncForest.alternatingFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.alternatingFrom

/-- info: 'RandomThresholds.IncTree.preorder' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.preorder

/-- info: 'RandomThresholds.IncForest.preorder' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.preorder

/-- info: 'RandomThresholds.IncTree.preorder_length_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.preorder_length_pos

/-- info: 'RandomThresholds.wordBlocks' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.wordBlocks

/-- info: 'RandomThresholds.wordOriginalDegree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.wordOriginalDegree

/-- info: 'RandomThresholds.wordBlocks_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.wordBlocks_append

/-- info: 'RandomThresholds.wordOriginalDegree_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.wordOriginalDegree_append

/-- info: 'RandomThresholds.IncTree.degree_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.degree_balance

/-- info: 'RandomThresholds.IncForest.degree_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.degree_balance

/-- info: 'RandomThresholds.IncForest.childCount_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.childCount_le_length

/-- info: 'RandomThresholds.IncTree.degree_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.degree_le_length

/-- info: 'RandomThresholds.IncForest.degree_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.degree_le_length

/-- info: 'RandomThresholds.decodeIncTree' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.decodeIncTree

/-- info: 'RandomThresholds.decodeIncForest' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.decodeIncForest

/-- info: 'RandomThresholds.IncTree.decode_preorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.decode_preorder

/-- info: 'RandomThresholds.IncForest.decode_preorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncForest.decode_preorder

/-- info: 'RandomThresholds.IncTree.preorder_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.IncTree.preorder_injective

/-- info: 'RandomThresholds.ExactIncTree' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.ExactIncTree

/-- info: 'RandomThresholds.incidenceWordList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceWordList

/-- info: 'RandomThresholds.incidenceTreeWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceTreeWord

/-- info: 'RandomThresholds.incidenceTreeWord_preorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceTreeWord_preorder

/-- info: 'RandomThresholds.incidenceTreeWord_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.incidenceTreeWord_injective

/-- info: 'RandomThresholds.exactIncTree_card_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.exactIncTree_card_bound

/-- info: 'RandomThresholds.BoundedRecord' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.BoundedRecord

/-- info: 'RandomThresholds.boundedRecordCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.boundedRecordCode

/-- info: 'RandomThresholds.boundedRecordCode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.boundedRecordCode_injective

/-- info: 'RandomThresholds.boundedRecord_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.boundedRecord_card_le

/-- info: 'RandomThresholds.ExtraIncidence' does not depend on any axioms -/
#guard_msgs in
#print axioms RandomThresholds.ExtraIncidence

/-- info: 'RandomThresholds.BlockAux' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.BlockAux

/-- info: 'RandomThresholds.extraIncidence_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.extraIncidence_card_le

/-- info: 'RandomThresholds.blockAux_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.blockAux_card_le

/-- info: 'RandomThresholds.HierarchyAuxCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RandomThresholds.HierarchyAuxCode

/-- info: 'RandomThresholds.hierarchyAuxCode_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.hierarchyAuxCode_card_le

/-- info: 'RandomThresholds.sqrt_planarization_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.sqrt_planarization_absorption
