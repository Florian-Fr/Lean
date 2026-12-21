module

import TopComb.Cech.ClcInfinity

/-! # Axiom audit of the library: clc at infinity

Prints the results on Čech cohomology behind Lemma IV.10.1 and Corollary IV.10.2 of Bredon's
*Introduction to Compact Transformation Groups* and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechClc.lean`.

The results are the Mayer–Vietoris sequence of a union of two closed sets, the finite generation
of the cohomology of finite unions of compact convex sets, the finitely generated images
`Ȟⁱ(L) → Ȟⁱ(K)` for compact `K ⊆ int L` in a locally Euclidean space, the finite generation and
vanishing above the dimension of the Čech cohomology of compact locally Euclidean spaces, and
the one-point compactification of a locally Euclidean space of finite type being clc at `∞`. -/

#check TopComb.Cech.cohomologyMap_apply_comp
/-- info: 'TopComb.Cech.cohomologyMap_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_apply_comp

#check TopComb.Cech.cohomologyMap_apply_eq_apply
/-- info: 'TopComb.Cech.cohomologyMap_apply_eq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_apply_eq_apply

#check TopComb.Cech.subsetRestrict_apply_apply
/-- info: 'TopComb.Cech.subsetRestrict_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetRestrict_apply_apply

#check TopComb.Cech.subsetRestrict_self_apply
/-- info: 'TopComb.Cech.subsetRestrict_self_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetRestrict_self_apply

#check TopComb.Cech.subsetRestrict_eq_zero_of_subset
/-- info: 'TopComb.Cech.subsetRestrict_eq_zero_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetRestrict_eq_zero_of_subset

#check TopComb.Cech.unionToProd_eq
/-- info: 'TopComb.Cech.unionToProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionToProd_eq

#check TopComb.Cech.prodToInter_eq
/-- info: 'TopComb.Cech.prodToInter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodToInter_eq

#check TopComb.Cech.exact_unionToProd_prodToInter
/-- info: 'TopComb.Cech.exact_unionToProd_prodToInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_unionToProd_prodToInter

#check TopComb.Cech.injective_unionToProd_zero
/-- info: 'TopComb.Cech.injective_unionToProd_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_unionToProd_zero

#check TopComb.Cech.exact_prodToInter_unionConnecting
/-- info: 'TopComb.Cech.exact_prodToInter_unionConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_prodToInter_unionConnecting

#check TopComb.Cech.exact_unionConnecting_unionToProd
/-- info: 'TopComb.Cech.exact_unionConnecting_unionToProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_unionConnecting_unionToProd

#check TopComb.Cech.unionConnecting_naturality
/-- info: 'TopComb.Cech.unionConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionConnecting_naturality

#check TopComb.Cech.module_finite_cohomology_point
/-- info: 'TopComb.Cech.module_finite_cohomology_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_point

#check TopComb.Cech.module_finite_cohomology_of_contractibleSpace
/-- info: 'TopComb.Cech.module_finite_cohomology_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_of_contractibleSpace

#check TopComb.Cech.bijective_restrictMap_of_eq
/-- info: 'TopComb.Cech.bijective_restrictMap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_of_eq

#check TopComb.Cech.module_finite_cohomology_of_eq
/-- info: 'TopComb.Cech.module_finite_cohomology_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_of_eq

#check TopComb.Cech.module_finite_cohomology_biUnion
/-- info: 'TopComb.Cech.module_finite_cohomology_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_biUnion

#check TopComb.Cech.module_finite_cohomology_image_convex
/-- info: 'TopComb.Cech.module_finite_cohomology_image_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_image_convex

#check TopComb.Cech.module_finite_cohomology_biUnion_image_convex
/-- info: 'TopComb.Cech.module_finite_cohomology_biUnion_image_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_biUnion_image_convex

#check TopComb.Cech.fg_of_le_fg
/-- info: 'TopComb.Cech.fg_of_le_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_of_le_fg

#check TopComb.Cech.fg_map_of_exact
/-- info: 'TopComb.Cech.fg_map_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_map_of_exact

#check TopComb.Cech.HasFiniteImages.congr
/-- info: 'TopComb.Cech.HasFiniteImages.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasFiniteImages.congr

#check TopComb.Cech.range_subsetRestrict_le
/-- info: 'TopComb.Cech.range_subsetRestrict_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_subsetRestrict_le

#check TopComb.Cech.range_subsetRestrict_eq_map
/-- info: 'TopComb.Cech.range_subsetRestrict_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_subsetRestrict_eq_map

#check TopComb.Cech.fg_range_subsetRestrict_of_le
/-- info: 'TopComb.Cech.fg_range_subsetRestrict_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_range_subsetRestrict_of_le

#check TopComb.Cech.hasFiniteImages_of_subset_cell
/-- info: 'TopComb.Cech.hasFiniteImages_of_subset_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasFiniteImages_of_subset_cell

#check TopComb.Cech.hasFiniteImages_biUnion
/-- info: 'TopComb.Cech.hasFiniteImages_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasFiniteImages_biUnion

#check TopComb.Cech.hasFiniteImages_of_isCompact
/-- info: 'TopComb.Cech.hasFiniteImages_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasFiniteImages_of_isCompact

#check TopComb.Cech.IsLocallyEuclidean.secondCountableTopology_of_compactSpace
/-- info: 'TopComb.Cech.IsLocallyEuclidean.secondCountableTopology_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.secondCountableTopology_of_compactSpace

#check TopComb.Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace

#check TopComb.Cech.module_finite_cohomology_of_isLocallyEuclidean
/-- info: 'TopComb.Cech.module_finite_cohomology_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_of_isLocallyEuclidean

#check TopComb.Cech.cohomologyFG_of_isLocallyEuclidean
/-- info: 'TopComb.Cech.cohomologyFG_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_isLocallyEuclidean

#check TopComb.Cech.module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean
/-- info: 'TopComb.Cech.module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean

#check TopComb.Cech.rankENat_cohomology_fieldCoeff_lt_top
/-- info: 'TopComb.Cech.rankENat_cohomology_fieldCoeff_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_fieldCoeff_lt_top

#check TopComb.Cech.toCohomology_bockstein
/-- info: 'TopComb.Cech.toCohomology_bockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_bockstein

#check TopComb.Cech.cohomologyMap_comp_bockstein
/-- info: 'TopComb.Cech.cohomologyMap_comp_bockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_bockstein

#check TopComb.Cech.restrictMap_eq_cohomologyMap_id
/-- info: 'TopComb.Cech.restrictMap_eq_cohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_eq_cohomologyMap_id

#check TopComb.Cech.exists_subsetRestrict_apply_eq_zero
/-- info: 'TopComb.Cech.exists_subsetRestrict_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_apply_eq_zero

#check TopComb.Cech.exists_isOpenCell_onePoint
/-- info: 'TopComb.Cech.exists_isOpenCell_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOpenCell_onePoint

#check TopComb.Cech.fg_range_subsetRestrict_onePoint
/-- info: 'TopComb.Cech.fg_range_subsetRestrict_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_range_subsetRestrict_onePoint

#check TopComb.Cech.exists_subsetRestrict_eq_zero_of_module_finite
/-- info: 'TopComb.Cech.exists_subsetRestrict_eq_zero_of_module_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_eq_zero_of_module_finite

#check TopComb.Cech.exists_subsetRestrict_eq_zero_of_forall_module_finite
/-- info: 'TopComb.Cech.exists_subsetRestrict_eq_zero_of_forall_module_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_eq_zero_of_forall_module_finite

#check TopComb.Cech.exists_subsetRestrict_eq_zero
/-- info: 'TopComb.Cech.exists_subsetRestrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_eq_zero

#check TopComb.Cech.exists_subsetRestrict_mod_eq_zero
/-- info: 'TopComb.Cech.exists_subsetRestrict_mod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_mod_eq_zero

#check TopComb.Cech.exists_isCompact_smul_subset_nhds_infty
/-- info: 'TopComb.Cech.exists_isCompact_smul_subset_nhds_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isCompact_smul_subset_nhds_infty

#check TopComb.Cech.exists_smul_subset_subsetRestrict_eq_zero
/-- info: 'TopComb.Cech.exists_smul_subset_subsetRestrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_smul_subset_subsetRestrict_eq_zero
