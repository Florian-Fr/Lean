import TopComb.Convex.SteinitzConfinement
import TopComb.Convex.LevySteinitz
import TopComb.Convex.SteinitzInterior

/-! # Axiom audit: theorems of Steinitz on series and convex hulls

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SteinitzTheorems.lean`.

Source: E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143
(1913), 128–175, and, for the last theorem, on points in the interior of a convex hull, the
continuation in vol. 144 (1914). -/

#check TopComb.exists_few_fractional
#check TopComb.exists_subset_norm_sum_sub_le
#check TopComb.exists_list_norm_sum_take_le
#check TopComb.exists_list_norm_sum_take_le_add
#check TopComb.exists_perm_tendsto_iff
#check TopComb.exists_perm_tendsto_iff_forall_dual
#check TopComb.levy_steinitz
#check TopComb.exists_affineSubspace_rearrangement
#check TopComb.exists_perm_tendsto_of_forall_not_summable
#check TopComb.exists_perm_tendsto_real
#check TopComb.exists_linearIndepOn_conic_combination
#check TopComb.exists_card_le_mem_interior_convexHull

/-- info: 'TopComb.exists_few_fractional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_few_fractional

/-- info: 'TopComb.exists_subset_norm_sum_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_subset_norm_sum_sub_le

/-- info: 'TopComb.exists_list_norm_sum_take_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_list_norm_sum_take_le

/-- info: 'TopComb.exists_list_norm_sum_take_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_list_norm_sum_take_le_add

/-- info: 'TopComb.exists_perm_tendsto_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_perm_tendsto_iff

/-- info: 'TopComb.exists_perm_tendsto_iff_forall_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_perm_tendsto_iff_forall_dual

/-- info: 'TopComb.levy_steinitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.levy_steinitz

/-- info: 'TopComb.exists_affineSubspace_rearrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_affineSubspace_rearrangement

/-- info: 'TopComb.exists_perm_tendsto_of_forall_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_perm_tendsto_of_forall_not_summable

/-- info: 'TopComb.exists_perm_tendsto_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_perm_tendsto_real

/-- info: 'TopComb.exists_linearIndepOn_conic_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_linearIndepOn_conic_combination

/-- info: 'TopComb.exists_card_le_mem_interior_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_card_le_mem_interior_convexHull
