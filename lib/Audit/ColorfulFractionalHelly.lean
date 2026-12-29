import TopComb.Leray.ColorfulFractionalHellySharp

/-! # Axiom audit of the library: the optimal colorful fractional Helly theorem

Source: D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly
theorem*, arXiv:2010.15765. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ColorfulFractionalHelly.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 5, the optimal colorful fractional Helly theorem for convex sets.
#check TopComb.Leray.colorful_fractional_helly_of_convex

/-- info: 'TopComb.Leray.colorful_fractional_helly_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.colorful_fractional_helly_of_convex

-- Theorem 7, the version for collapsible complexes.
#check TopComb.Leray.IsCollapsible.exists_colorful_card_ge

/-- info: 'TopComb.Leray.IsCollapsible.exists_colorful_card_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_colorful_card_ge

-- Conjecture 8, the refined conjecture of Kim.
#check TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex

/-- info: 'TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex

-- Proposition 9, the version for collapsible complexes.
#check TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le

/-- info: 'TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le

-- Theorem 10, the number of the colorful faces.
#check TopComb.Leray.IsCollapsible.ncard_colorful_faces_le

/-- info: 'TopComb.Leray.IsCollapsible.ncard_colorful_faces_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_colorful_faces_le

-- Theorem 12, the version for several vertices of every color.
#check TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le

/-- info: 'TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le

-- Remark 13, the probabilistic interpretation of the threshold.
#check TopComb.Leray.colorfulThreshold_eq_sum

/-- info: 'TopComb.Leray.colorfulThreshold_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.colorfulThreshold_eq_sum

-- Proposition 14, the version with strict inequalities.
#check TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt

/-- info: 'TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt

-- Lemma 15 (i), samples with and without repetition.
#check TopComb.sum_setsOfType_mul_le

/-- info: 'TopComb.sum_setsOfType_mul_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_setsOfType_mul_le

-- The number of the tuples whose entries form a face.
#check TopComb.Leray.IsCollapsible.card_tuples_le

/-- info: 'TopComb.Leray.IsCollapsible.card_tuples_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.card_tuples_le

-- The share of the colorful faces.
#check TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold

/-- info: 'TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold

-- The number of the sets with at most `d` elements outside `R`.
#check TopComb.Leray.card_colorful_sets_eq_sum

/-- info: 'TopComb.Leray.card_colorful_sets_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.card_colorful_sets_eq_sum

-- The threshold in Theorem 12 is optimal.
#check TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold

/-- info: 'TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold

-- The bound in Theorem 5 is optimal.
#check TopComb.Leray.exists_convex_family_of_lt

/-- info: 'TopComb.Leray.exists_convex_family_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_convex_family_of_lt
