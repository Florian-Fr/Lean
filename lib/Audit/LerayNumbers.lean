import TopComb.Leray.Main
import TopComb.Examples.LerayNumbers
/-! # Axiom audit of the library: Leray numbers and Helly theorems

Prints the main results of the modules `TopComb/Leray/*.lean` (Leray numbers of induced
subcomplexes, links, joins, intersections and unions, combinatorial Alexander duality, the matroid
version of the topological Hall theorem, the Kalai–Meshulam theorem, nerves of open and of convex
sets, topological, colorful and fractional Helly theorems, face numbers of `d`-collapsible
complexes, the skew version of Bollobás's theorem) and of `TopComb/Examples/LerayNumbers.lean`, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/LerayNumbers.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`.
-/

#check @TopComb.Leray.isLeray_iff_link
/-- info: 'TopComb.Leray.isLeray_iff_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_iff_link

#check @TopComb.Leray.lerayNumber_induced_le
/-- info: 'TopComb.Leray.lerayNumber_induced_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_induced_le

#check @TopComb.Leray.lerayNumber_link_le
/-- info: 'TopComb.Leray.lerayNumber_link_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_link_le

#check @TopComb.Leray.exists_lerayNumber_eq
/-- info: 'TopComb.Leray.exists_lerayNumber_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_lerayNumber_eq

#check @TopComb.Leray.IsLeray.mem_of_forall_card_le
/-- info: 'TopComb.Leray.IsLeray.mem_of_forall_card_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.mem_of_forall_card_le

#check @TopComb.Leray.IsCollapsible.isLeray
/-- info: 'TopComb.Leray.IsCollapsible.isLeray' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.isLeray

#check @TopComb.Leray.isLeray_congr_order
/-- info: 'TopComb.Leray.isLeray_congr_order' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_congr_order

#check @TopComb.Leray.isLeray_image_iff
/-- info: 'TopComb.Leray.isLeray_image_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_image_iff

#check @TopComb.Leray.lerayNumber_join_le
/-- info: 'TopComb.Leray.lerayNumber_join_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_join_le

#check @TopComb.Leray.lerayNumber_join
/-- info: 'TopComb.Leray.lerayNumber_join' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_join

#check @TopComb.Leray.IsLeray.identify
/-- info: 'TopComb.Leray.IsLeray.identify' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.identify

#check @TopComb.Leray.lerayNumber_inter_le
/-- info: 'TopComb.Leray.lerayNumber_inter_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_inter_le

#check @TopComb.Leray.lerayNumber_union_le
/-- info: 'TopComb.Leray.lerayNumber_union_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_union_le

#check @TopComb.Leray.lerayNumber_biInter_le
/-- info: 'TopComb.Leray.lerayNumber_biInter_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_biInter_le

#check @TopComb.Leray.lerayNumber_biUnion_le
/-- info: 'TopComb.Leray.lerayNumber_biUnion_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_biUnion_le

#check @TopComb.Leray.exists_chainMap_of_carrier
/-- info: 'TopComb.Leray.exists_chainMap_of_carrier' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_chainMap_of_carrier

#check @TopComb.Leray.exists_apply_ne_zero_of_cone
/-- info: 'TopComb.Leray.exists_apply_ne_zero_of_cone' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_apply_ne_zero_of_cone

#check @TopComb.Leray.exists_isBase_mem
/-- info: 'TopComb.Leray.exists_isBase_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isBase_mem

#check @TopComb.Leray.acyc_dualOn_iff
/-- info: 'TopComb.Leray.acyc_dualOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.acyc_dualOn_iff

#check @TopComb.Leray.IsLeray.exists_eRk_compl_le
/-- info: 'TopComb.Leray.IsLeray.exists_eRk_compl_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_eRk_compl_le

#check @TopComb.Leray.IsLeray.exists_colorClass_mem
/-- info: 'TopComb.Leray.IsLeray.exists_colorClass_mem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_colorClass_mem

#check @TopComb.Leray.isLeray_nerveFaces
/-- info: 'TopComb.Leray.isLeray_nerveFaces' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_nerveFaces

#check @TopComb.Leray.isLeray_nerveFaces_of_finrank_eq
/-- info: 'TopComb.Leray.isLeray_nerveFaces_of_finrank_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_nerveFaces_of_finrank_eq

#check @TopComb.Leray.isLeray_nerveFaces_of_contractibleSpace
/-- info: 'TopComb.Leray.isLeray_nerveFaces_of_contractibleSpace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_nerveFaces_of_contractibleSpace

#check @TopComb.Leray.topological_helly_of_isZero
/-- info: 'TopComb.Leray.topological_helly_of_isZero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_helly_of_isZero

#check @TopComb.Leray.topological_helly_of_iUnion_ne_univ
/-- info: 'TopComb.Leray.topological_helly_of_iUnion_ne_univ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_helly_of_iUnion_ne_univ

#check @TopComb.Leray.topological_helly_of_isAcyclicFamily
/-- info: 'TopComb.Leray.topological_helly_of_isAcyclicFamily' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_helly_of_isAcyclicFamily

#check @TopComb.Leray.topological_helly
/-- info: 'TopComb.Leray.topological_helly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_helly

#check @TopComb.Leray.exists_eRk_compl_le_of_contractibleSpace
/-- info: 'TopComb.Leray.exists_eRk_compl_le_of_contractibleSpace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_eRk_compl_le_of_contractibleSpace

#check @TopComb.Leray.topological_colorful_helly
/-- info: 'TopComb.Leray.topological_colorful_helly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_colorful_helly

#check @TopComb.Leray.isCollapsible_nerveFaces_of_convex
/-- info: 'TopComb.Leray.isCollapsible_nerveFaces_of_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_nerveFaces_of_convex

#check @TopComb.Leray.isLeray_nerveFaces_of_convex
/-- info: 'TopComb.Leray.isLeray_nerveFaces_of_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_nerveFaces_of_convex

#check @TopComb.Leray.exists_eRk_compl_le_of_convex
/-- info: 'TopComb.Leray.exists_eRk_compl_le_of_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_eRk_compl_le_of_convex

#check @TopComb.Leray.colorful_helly_of_convex
/-- info: 'TopComb.Leray.colorful_helly_of_convex' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.colorful_helly_of_convex

#check @TopComb.Leray.card_le_choose_of_skew
/-- info: 'TopComb.Leray.card_le_choose_of_skew' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.card_le_choose_of_skew

#check @TopComb.Leray.IsCollapsible.ncard_faces_le
/-- info: 'TopComb.Leray.IsCollapsible.ncard_faces_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_faces_le

#check @TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le
/-- info: 'TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le

#check @TopComb.Leray.ncard_faces_nerveFaces_le_of_convex
/-- info: 'TopComb.Leray.ncard_faces_nerveFaces_le_of_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ncard_faces_nerveFaces_le_of_convex

#check @TopComb.Leray.IsCollapsible.exists_card_ge
/-- info: 'TopComb.Leray.IsCollapsible.exists_card_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_card_ge

#check @TopComb.Leray.fractional_helly_of_convex
/-- info: 'TopComb.Leray.fractional_helly_of_convex' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.fractional_helly_of_convex

#check @TopComb.Leray.exists_div_mul_le_ncard_of_convex
/-- info: 'TopComb.Leray.exists_div_mul_le_ncard_of_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_div_mul_le_ncard_of_convex

#check @TopComb.Examples.lerayNumber_simplex
/-- info: 'TopComb.Examples.lerayNumber_simplex' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Examples.lerayNumber_simplex

#check @TopComb.Examples.lerayNumber_boundary_simplex
/-- info: 'TopComb.Examples.lerayNumber_boundary_simplex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Examples.lerayNumber_boundary_simplex

#check @TopComb.Examples.lerayNumber_join_boundary_simplex
/-- info: 'TopComb.Examples.lerayNumber_join_boundary_simplex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Examples.lerayNumber_join_boundary_simplex

#check @TopComb.Examples.iInter_Ioo_nonempty
/-- info: 'TopComb.Examples.iInter_Ioo_nonempty' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Examples.iInter_Ioo_nonempty

#check @TopComb.Leray.pow_card_le_mul_card_nonfaces
/-- info: 'TopComb.Leray.pow_card_le_mul_card_nonfaces' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.pow_card_le_mul_card_nonfaces

#check @TopComb.Leray.exists_nonfaces_of_dense
/-- info: 'TopComb.Leray.exists_nonfaces_of_dense' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_nonfaces_of_dense

#check @TopComb.Leray.exists_large_face_of_colorful
/-- info: 'TopComb.Leray.exists_large_face_of_colorful' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_large_face_of_colorful

#check @TopComb.Leray.exists_large_face_of_isLeray
/-- info: 'TopComb.Leray.exists_large_face_of_isLeray' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_large_face_of_isLeray

#check @TopComb.Leray.topological_fractional_helly
/-- info: 'TopComb.Leray.topological_fractional_helly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.topological_fractional_helly
