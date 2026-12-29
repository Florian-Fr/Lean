import TopComb.VCDimension.PackingLemma

/-! # Axiom audit of the library: the packing lemma for set systems of bounded VC dimension

Source: N. H. Mustafa, *A Note on the Size-Sensitive Packing Lemma*, arXiv:1509.04020. Each result
is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/PackingLemma.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

-- The number of edges of the unit distance graph.
#check TopComb.VCDimension.sum_card_erase_mem_le

/-- info: 'TopComb.VCDimension.sum_card_erase_mem_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.sum_card_erase_mem_le

-- Lemma 1: the lemma of Haussler and Chazelle.
#check TopComb.VCDimension.card_le_two_mul_expect_card_trace

/-- info: 'TopComb.VCDimension.card_le_two_mul_expect_card_trace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_two_mul_expect_card_trace

-- Theorem 1: the packing lemma of Haussler.
#check TopComb.VCDimension.card_le_mul_div_pow

/-- info: 'TopComb.VCDimension.card_le_mul_div_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_mul_div_pow

-- Theorem 2: the size-sensitive packing lemma.
#check TopComb.VCDimension.card_le_of_card_small_traces_le

/-- info: 'TopComb.VCDimension.card_le_of_card_small_traces_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_of_card_small_traces_le
