import TopComb.Leray.CollapseSaturation
import TopComb.Leray.FractionalHelly
import TopComb.Leray.TopologicalHelly

/-! # Axiom audit of the library: collapses and weak saturation

Source: D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak
saturation*, arXiv:2408.15093. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/CollapseSaturation.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.1, the fractional Helly theorem.
#check TopComb.Leray.ncard_nonempty_iInter_add_choose_le_of_convex

/-- info: 'TopComb.Leray.ncard_nonempty_iInter_add_choose_le_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ncard_nonempty_iInter_add_choose_le_of_convex

-- Theorem 1.2, the colorful Helly theorem.
#check TopComb.Leray.colorful_helly_of_convex

/-- info: 'TopComb.Leray.colorful_helly_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.colorful_helly_of_convex

-- Theorem 1.3 (1).
#check TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le

/-- info: 'TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le

#check TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le

/-- info: 'TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le

-- Theorem 1.3 (2).
#check TopComb.Leray.IsCollapsible.exists_colorClass_mem

/-- info: 'TopComb.Leray.IsCollapsible.exists_colorClass_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_colorClass_mem

-- Theorem 1.4, the colorful fractional Helly theorem.
#check TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le

/-- info: 'TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le

-- Theorem 1.5 (1), the reduction to weak saturation.
#check TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces

/-- info: 'TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces

-- Theorem 1.5 (2), the reduction for the colorful theorem.
#check TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces

/-- info: 'TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces

-- Proposition 1.6 (1).
#check TopComb.WeakSaturation.weakSaturationNumber_complete

/-- info: 'TopComb.WeakSaturation.weakSaturationNumber_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSaturation.weakSaturationNumber_complete

-- Proposition 1.6 (2).
#check TopComb.WeakSaturation.weakSaturationNumber_multipartite

/-- info: 'TopComb.WeakSaturation.weakSaturationNumber_multipartite' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSaturation.weakSaturationNumber_multipartite

-- Lemma 3.1, the lower bound of linear algebra.
#check TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card

/-- info: 'TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card

-- A criterion for weak saturation without an order of the edges.
#check TopComb.WeakSaturation.isWeaklySaturated_iff

/-- info: 'TopComb.WeakSaturation.isWeaklySaturated_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSaturation.isWeaklySaturated_iff

-- The complete multipartite hypergraph as the hypergraph of the rainbow sets.
#check TopComb.WeakSaturation.rainbowSets_sigma_fst

/-- info: 'TopComb.WeakSaturation.rainbowSets_sigma_fst' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSaturation.rainbowSets_sigma_fst
