module

import TopComb.AntipodalCoincidence.OddDegree
import TopComb.AntipodalCoincidence.SupportSubcomplex
import TopComb.AntipodalCoincidence.Staircase
import TopComb.AntipodalCoincidence.Homotopies
import TopComb.AntipodalCoincidence.Core
import TopComb.AntipodalCoincidence.Theorem
import TopComb.AntipodalCoincidence.Labeling
import TopComb.AntipodalCoincidence.Reduction
import TopComb.AntipodalCoincidence.FineMap
import TopComb.AntipodalCoincidence.Rainbow

/-! # Axiom audit of the library: antipodal coincidence and rainbow points

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/AntipodalCoincidence.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

The antipodal coincidence theorem for maps of spheres into complexes (Shchepin 1974, Jaworowski
2000; see also Hopf 1937; sharp by Izydorek–Jaworowski 1995; `exists_antipodal_coincidence`) and
the rainbow theorem for cross-disjoint coverings of spheres (`exists_rainbow`, Corollary 3.3 of
arXiv:2509.07247 as printed, for `d ≥ 1`) with its uncolored case
(`exists_common_point_of_antipodeFree_cover`). -/

#check TopComb.AntipodalCoincidence.singularHomologyMap_ne_zero_of_odd
/-- info: 'TopComb.AntipodalCoincidence.singularHomologyMap_ne_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.singularHomologyMap_ne_zero_of_odd

#check TopComb.AntipodalCoincidence.not_nullhomotopic_of_odd
/-- info: 'TopComb.AntipodalCoincidence.not_nullhomotopic_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.not_nullhomotopic_of_odd

#check TopComb.AntipodalCoincidence.injective_singularHomologyMap_supportSet
/-- info: 'TopComb.AntipodalCoincidence.injective_singularHomologyMap_supportSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.injective_singularHomologyMap_supportSet

#check TopComb.AntipodalCoincidence.singularHomologyMap_supportSet_eq_zero
/-- info: 'TopComb.AntipodalCoincidence.singularHomologyMap_supportSet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.singularHomologyMap_supportSet_eq_zero

#check TopComb.AntipodalCoincidence.card_add_one_le_of_mem_orderedProd
/-- info: 'TopComb.AntipodalCoincidence.card_add_one_le_of_mem_orderedProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.card_add_one_le_of_mem_orderedProd

#check TopComb.AntipodalCoincidence.prodHomeo_symm_swap
/-- info: 'TopComb.AntipodalCoincidence.prodHomeo_symm_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.prodHomeo_symm_swap

#check TopComb.AntipodalCoincidence.hemiCollapse_homotopic_id
/-- info: 'TopComb.AntipodalCoincidence.hemiCollapse_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.hemiCollapse_homotopic_id

#check TopComb.AntipodalCoincidence.vertexPush_homotopic_id
/-- info: 'TopComb.AntipodalCoincidence.vertexPush_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.vertexPush_homotopic_id

#check TopComb.AntipodalCoincidence.vertexPush_self
/-- info: 'TopComb.AntipodalCoincidence.vertexPush_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.vertexPush_self

#check TopComb.AntipodalCoincidence.exists_odd_map_deleted
/-- info: 'TopComb.AntipodalCoincidence.exists_odd_map_deleted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_odd_map_deleted

#check TopComb.AntipodalCoincidence.exists_not_disjoint_support
/-- info: 'TopComb.AntipodalCoincidence.exists_not_disjoint_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_not_disjoint_support

#check TopComb.AntipodalCoincidence.exists_not_disjoint_support_of_finite
/-- info: 'TopComb.AntipodalCoincidence.exists_not_disjoint_support_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_not_disjoint_support_of_finite

#check TopComb.AntipodalCoincidence.card_le_of_mem_edgewiseSubdivision
/-- info: 'TopComb.AntipodalCoincidence.card_le_of_mem_edgewiseSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.card_le_of_mem_edgewiseSubdivision

#check TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le
/-- info: 'TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le

#check TopComb.AntipodalCoincidence.exists_antipodal_coincidence_of_dim_zero
/-- info: 'TopComb.AntipodalCoincidence.exists_antipodal_coincidence_of_dim_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_antipodal_coincidence_of_dim_zero

#check TopComb.AntipodalCoincidence.exists_antipodal_coincidence_two_mul
/-- info: 'TopComb.AntipodalCoincidence.exists_antipodal_coincidence_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_antipodal_coincidence_two_mul

#check TopComb.AntipodalCoincidence.exists_antipodal_coincidence
/-- info: 'TopComb.AntipodalCoincidence.exists_antipodal_coincidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_antipodal_coincidence

#check TopComb.AntipodalCoincidence.exists_card_image_label_ge_of_disjoint
/-- info: 'TopComb.AntipodalCoincidence.exists_card_image_label_ge_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_card_image_label_ge_of_disjoint

#check TopComb.AntipodalCoincidence.exists_card_image_label_ge
/-- info: 'TopComb.AntipodalCoincidence.exists_card_image_label_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_card_image_label_ge

#check TopComb.AntipodalCoincidence.disjoint_image_label_of_dist
/-- info: 'TopComb.AntipodalCoincidence.disjoint_image_label_of_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.disjoint_image_label_of_dist

#check TopComb.AntipodalCoincidence.exists_antipodal_sep
/-- info: 'TopComb.AntipodalCoincidence.exists_antipodal_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_antipodal_sep

#check TopComb.AntipodalCoincidence.exists_antipodeFree_refinement
/-- info: 'TopComb.AntipodalCoincidence.exists_antipodeFree_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_antipodeFree_refinement

#check TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le_of_subset
/-- info: 'TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.abs_sub_edgewisePoint_le_of_subset

#check TopComb.AntipodalCoincidence.nonempty_fineColoredMap_of_chart
/-- info: 'TopComb.AntipodalCoincidence.nonempty_fineColoredMap_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.nonempty_fineColoredMap_of_chart

#check TopComb.AntipodalCoincidence.crossRetract_crossPoint
/-- info: 'TopComb.AntipodalCoincidence.crossRetract_crossPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.crossRetract_crossPoint

#check TopComb.AntipodalCoincidence.nonempty_fineColoredMap_cross
/-- info: 'TopComb.AntipodalCoincidence.nonempty_fineColoredMap_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.nonempty_fineColoredMap_cross

#check TopComb.AntipodalCoincidence.exists_sep_of_iInter_eq_empty
/-- info: 'TopComb.AntipodalCoincidence.exists_sep_of_iInter_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_sep_of_iInter_eq_empty

#check TopComb.AntipodalCoincidence.exists_rainbow
/-- info: 'TopComb.AntipodalCoincidence.exists_rainbow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_rainbow

#check TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover
/-- info: 'TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover
