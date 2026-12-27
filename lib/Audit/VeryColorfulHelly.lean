import TopComb.Leray.VeryColorfulHelly
import TopComb.Leray.ToleranceLeray
import TopComb.Convex.TverbergCenterSharp

/-! # Axiom audit of the library: Extensions of the colorful Helly theorem

Source: M. Kim, A. Lew, *Extensions of the Colorful Helly Theorem for $d$-collapsible and
$d$-Leray complexes*, arXiv:2305.12360. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/VeryColorfulHelly.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.6.
#check TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le

/-- info: 'TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le

-- Theorem 1.2.
#check TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le

/-- info: 'TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le

-- Theorem 1.8.
#check TopComb.Leray.exists_colorClasses_nonempty_iInter

/-- info: 'TopComb.Leray.exists_colorClasses_nonempty_iInter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_colorClasses_nonempty_iInter

-- Theorem 1.4.
#check TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card

/-- info: 'TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card

-- Theorem 1.1.
#check TopComb.Leray.exists_colorClass_nonempty_iInter

/-- info: 'TopComb.Leray.exists_colorClass_nonempty_iInter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_colorClass_nonempty_iInter

-- Theorem 1.5.
#check TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one

/-- info: 'TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one

-- Theorem 6.1.
#check TopComb.Leray.exists_zero_mem_convexHull_insert

/-- info: 'TopComb.Leray.exists_zero_mem_convexHull_insert' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_zero_mem_convexHull_insert

-- Lemma 3.2: the rank function of the matroid `M^t`.
#check TopComb.Leray.toleranceMatroid_eRk

/-- info: 'TopComb.Leray.toleranceMatroid_eRk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.toleranceMatroid_eRk

-- Theorem 5.1.
#check TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq

/-- info: 'TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq

-- Theorem 1.7.
#check TopComb.Leray.IsLeray.exists_eRk_compl_lt

/-- info: 'TopComb.Leray.IsLeray.exists_eRk_compl_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_eRk_compl_lt

-- Theorem 1.9 for indexed points.
#check TopComb.exists_isTverbergCenter

/-- info: 'TopComb.exists_isTverbergCenter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTverbergCenter

-- Theorem 1.9 for finite sets.
#check TopComb.exists_partition_tverbergCenter

/-- info: 'TopComb.exists_partition_tverbergCenter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partition_tverbergCenter

-- The number of points in Theorem 1.9 is optimal.
#check TopComb.exists_finset_forall_tverbergCenter

/-- info: 'TopComb.exists_finset_forall_tverbergCenter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finset_forall_tverbergCenter

-- Theorem 1.10 for indexed points.
#check TopComb.exists_tolerant_tverberg

/-- info: 'TopComb.exists_tolerant_tverberg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tolerant_tverberg

-- Theorem 1.10 for finite sets.
#check TopComb.exists_partition_tolerant_tverberg

/-- info: 'TopComb.exists_partition_tolerant_tverberg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partition_tolerant_tverberg

-- Theorem 6.2.
#check TopComb.Leray.exists_zero_mem_convexHull_insert_of_forall_color

/-- info: 'TopComb.Leray.exists_zero_mem_convexHull_insert_of_forall_color'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_zero_mem_convexHull_insert_of_forall_color
