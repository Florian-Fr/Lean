import TopComb.Piercing.RectangleTheorems

/-! # Axiom audit of the library: A linear bound for piercing axis-parallel rectangles

Source: S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/RectanglePiercing.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Theorem 1.
#check TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber

/-- info: 'TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber

-- Theorem 1 for indexed families.
#check TopComb.Piercing.Rectangles.exists_finset_card_le_mul

/-- info: 'TopComb.Piercing.Rectangles.exists_finset_card_le_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.exists_finset_card_le_mul

-- The proposition on depth.
#check TopComb.Piercing.Rectangles.BoxFamily.exists_matching

/-- info: 'TopComb.Piercing.Rectangles.BoxFamily.exists_matching' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.BoxFamily.exists_matching

-- Theorem 2.
#check TopComb.Piercing.Rectangles.depthBound

/-- info: 'TopComb.Piercing.Rectangles.depthBound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.depthBound

-- Theorem 2 with the depth and the matching number.
#check TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber

/-- info: 'TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber

-- The lemma on duality.
#check TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le

/-- info: 'TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le

-- The lemma on samples.
#check TopComb.Piercing.Rectangles.sum_productWeight_missed_le

/-- info: 'TopComb.Piercing.Rectangles.sum_productWeight_missed_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.sum_productWeight_missed_le

-- Corollary 3.
#check TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem

/-- info: 'TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem
