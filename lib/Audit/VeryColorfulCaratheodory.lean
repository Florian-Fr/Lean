import TopComb.Convex.VeryColorfulCaratheodory
import TopComb.Convex.ColorfulKirchberger
import TopComb.Convex.FirstSelection

/-! # Axiom audit of the library: Colorful Carathéodory theorems

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/VeryColorfulCaratheodory.lean`.

Sources: I. Bárány, *A generalization of Carathéodory's theorem* (1982); J. L. Arocha, I. Bárány,
J. Bracho, R. Fabila and L. Montejano, *Very colorful theorems* (2009). -/

#check TopComb.exists_mem_convexHull_range_of_pairwise
#check TopComb.exists_mem_convexHull_insert_range
#check TopComb.card_le_card_filter_mem_convexHull_range
#check TopComb.exists_mem_span_nnreal_range
#check TopComb.exists_transversal_iInter_convexHull_of_pairwise
#check TopComb.exists_transversal_iInter_convexHull
#check TopComb.exists_mul_choose_le_card_filter_mem_convexHull
#check TopComb.exists_choose_sub_le_card_filter_mem_convexHull

/-- info: 'TopComb.exists_mem_convexHull_range_of_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_convexHull_range_of_pairwise

/-- info: 'TopComb.exists_mem_convexHull_insert_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_convexHull_insert_range

/-- info: 'TopComb.card_le_card_filter_mem_convexHull_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_le_card_filter_mem_convexHull_range

/-- info: 'TopComb.exists_mem_span_nnreal_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_span_nnreal_range

/-- info: 'TopComb.exists_transversal_iInter_convexHull_of_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_transversal_iInter_convexHull_of_pairwise

/-- info: 'TopComb.exists_transversal_iInter_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_transversal_iInter_convexHull

/-- info: 'TopComb.exists_mul_choose_le_card_filter_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mul_choose_le_card_filter_mem_convexHull

/-- info: 'TopComb.exists_choose_sub_le_card_filter_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_choose_sub_le_card_filter_mem_convexHull
