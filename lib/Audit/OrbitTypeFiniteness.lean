module

import TopComb.TransformationGroups.OrbitTypeFiniteness

/-! # Axiom audit of the library: finiteness of orbit types

Prints the results behind Lemma IV.10.3 and Theorems IV.10.4 and IV.10.5 of Bredon's
*Introduction to Compact Transformation Groups* and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrbitTypeFiniteness.lean`.

The results are the naturality of the fixed-set terms of the Smith sequence, Lemma IV.10.3 on
the restrictions to fixed sets of a group of prime order, the compact set of Theorem IV.10.4
meeting every component of the fixed set of every finite `p`-group, and the finiteness of the
number of orbit types of Theorem IV.10.5. -/

#check TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints_of_mapsTo
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints_of_mapsTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints_of_mapsTo

#check TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf

#check TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_fixedMapOf
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_fixedMapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_fixedMapOf

#check TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf_mapsTo
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedMapOf_mapsTo

#check TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf

#check TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf_eq
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedCohomologyMapOf_eq

#check TopComb.Cech.fixedPointsRestrict
/-- info: 'TopComb.Cech.fixedPointsRestrict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsRestrict

#check TopComb.Cech.coe_fixedPointsRestrict
/-- info: 'TopComb.Cech.coe_fixedPointsRestrict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_fixedPointsRestrict

#check TopComb.Cech.continuous_fixedPointsRestrict
/-- info: 'TopComb.Cech.continuous_fixedPointsRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_fixedPointsRestrict

#check TopComb.Cech.preimage_subset_fixedPointsRestrict
/-- info: 'TopComb.Cech.preimage_subset_fixedPointsRestrict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_subset_fixedPointsRestrict

#check TopComb.Cech.fixedPointsCohomologyIso_naturality
/-- info: 'TopComb.Cech.fixedPointsCohomologyIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsCohomologyIso_naturality

#check TopComb.Cech.smithCohomologyFixedInclusion_snd_naturality_map
/-- info: 'TopComb.Cech.smithCohomologyFixedInclusion_snd_naturality_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedInclusion_snd_naturality_map

#check TopComb.Cech.smithConnectingInr_naturality_map
/-- info: 'TopComb.Cech.smithConnectingInr_naturality_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithConnectingInr_naturality_map

#check TopComb.Cech.smithConnectingInl_naturality_map
/-- info: 'TopComb.Cech.smithConnectingInl_naturality_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithConnectingInl_naturality_map

#check TopComb.Cech.smithInclusionFst_naturality_map
/-- info: 'TopComb.Cech.smithInclusionFst_naturality_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithInclusionFst_naturality_map

#check TopComb.Cech.subInclusion
/-- info: 'TopComb.Cech.subInclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subInclusion

#check TopComb.Cech.continuous_subInclusion
/-- info: 'TopComb.Cech.continuous_subInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_subInclusion

#check TopComb.Cech.subInclusion_smul
/-- info: 'TopComb.Cech.subInclusion_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subInclusion_smul

#check TopComb.Cech.subInclusion_comp
/-- info: 'TopComb.Cech.subInclusion_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subInclusion_comp

#check TopComb.Cech.preimage_subInclusion
/-- info: 'TopComb.Cech.preimage_subInclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_subInclusion

#check TopComb.Cech.smul_preimage_val_subset
/-- info: 'TopComb.Cech.smul_preimage_val_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_preimage_val_subset

#check TopComb.Cech.fixedPointsRestrict_subInclusion_eq_zero
/-- info: 'TopComb.Cech.fixedPointsRestrict_subInclusion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsRestrict_subInclusion_eq_zero

#check TopComb.Cech.restrict_inter_fixedPoints_eq_zero
/-- info: 'TopComb.Cech.restrict_inter_fixedPoints_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrict_inter_fixedPoints_eq_zero

#check TopComb.Cech.cohomologyMap_eq_zero_of_eq_comp
/-- info: 'TopComb.Cech.cohomologyMap_eq_zero_of_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_zero_of_eq_comp

#check TopComb.onePointInsert
/-- info: 'TopComb.onePointInsert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsert

#check TopComb.infty_mem_onePointInsert
/-- info: 'TopComb.infty_mem_onePointInsert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infty_mem_onePointInsert

#check TopComb.coe_mem_onePointInsert
/-- info: 'TopComb.coe_mem_onePointInsert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mem_onePointInsert

#check TopComb.onePointInsert_mono
/-- info: 'TopComb.onePointInsert_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsert_mono

#check TopComb.onePointInsert_univ
/-- info: 'TopComb.onePointInsert_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsert_univ

#check TopComb.compl_onePointInsert
/-- info: 'TopComb.compl_onePointInsert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compl_onePointInsert

#check TopComb.isClosed_onePointInsert
/-- info: 'TopComb.isClosed_onePointInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_onePointInsert

#check TopComb.onePointInsert_inter
/-- info: 'TopComb.onePointInsert_inter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsert_inter

#check TopComb.onePointRetract
/-- info: 'TopComb.onePointRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointRetract

#check TopComb.onePointRetract_of_mem
/-- info: 'TopComb.onePointRetract_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointRetract_of_mem

#check TopComb.onePointRetract_mem
/-- info: 'TopComb.onePointRetract_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointRetract_mem

#check TopComb.onePointRetract_infty
/-- info: 'TopComb.onePointRetract_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointRetract_infty

#check TopComb.onePointRetract_mem_of_mem
/-- info: 'TopComb.onePointRetract_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointRetract_mem_of_mem

#check TopComb.continuousOn_onePointRetract
/-- info: 'TopComb.continuousOn_onePointRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_onePointRetract

#check TopComb.subsetRestrict_inter_fixedPoints_onePoint_eq_zero
/-- info: 'TopComb.subsetRestrict_inter_fixedPoints_onePoint_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetRestrict_inter_fixedPoints_onePoint_eq_zero

#check TopComb.subsetRestrict_onePointInsert_fixedPoints_eq_zero
/-- info: 'TopComb.subsetRestrict_onePointInsert_fixedPoints_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetRestrict_onePointInsert_fixedPoints_eq_zero

#check TopComb.isClosed_connectedComponentIn_fixedPoints
/-- info: 'TopComb.isClosed_connectedComponentIn_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_connectedComponentIn_fixedPoints

#check TopComb.IsLocallySmooth.exists_nhds_inter_fixedPoints_subset
/-- info: 'TopComb.IsLocallySmooth.exists_nhds_inter_fixedPoints_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_nhds_inter_fixedPoints_subset

#check TopComb.HasLinearFixedCells.exists_isLocallyEuclidean_connectedComponent
/-- info: 'TopComb.HasLinearFixedCells.exists_isLocallyEuclidean_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearFixedCells.exists_isLocallyEuclidean_connectedComponent

#check TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero_aux
/-- info: 'TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero_aux

#check TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero
/-- info: 'TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero

#check TopComb.onePointInsertHomeomorph
/-- info: 'TopComb.onePointInsertHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsertHomeomorph

#check TopComb.onePointInsertHomeomorph_infty
/-- info: 'TopComb.onePointInsertHomeomorph_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInsertHomeomorph_infty

#check TopComb.subsetRestrict_onePointInsert_ne_zero
/-- info: 'TopComb.subsetRestrict_onePointInsert_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetRestrict_onePointInsert_ne_zero

#check TopComb.exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty
/-- info: 'TopComb.exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty

#check TopComb.connectedComponentIn_fixedPoints_subset_of_eventually
/-- info: 'TopComb.connectedComponentIn_fixedPoints_subset_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponentIn_fixedPoints_subset_of_eventually

#check TopComb.fixedPoints_eq_of_inter_subset
/-- info: 'TopComb.fixedPoints_eq_of_inter_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_of_inter_subset

#check TopComb.exists_isOpen_superset_finite_stabilizer
/-- info: 'TopComb.exists_isOpen_superset_finite_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_superset_finite_stabilizer

#check TopComb.finite_image_fixedPoints_of_inter_connectedComponentIn_nonempty
/-- info: 'TopComb.finite_image_fixedPoints_of_inter_connectedComponentIn_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_fixedPoints_of_inter_connectedComponentIn_nonempty

#check TopComb.finite_torsionByIn_of_isConnected
/-- info: 'TopComb.finite_torsionByIn_of_isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torsionByIn_of_isConnected

#check TopComb.le_of_forall_torsionByIn_le
/-- info: 'TopComb.le_of_forall_torsionByIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_forall_torsionByIn_le

#check TopComb.inter_connectedComponentIn_fixedPoints_sup_nonempty
/-- info: 'TopComb.inter_connectedComponentIn_fixedPoints_sup_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inter_connectedComponentIn_fixedPoints_sup_nonempty

#check TopComb.exists_eq_sup_closure_primePow
/-- info: 'TopComb.exists_eq_sup_closure_primePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_sup_closure_primePow

#check TopComb.finite_range_stabilizer_of_inter_connectedComponentIn_nonempty
/-- info: 'TopComb.finite_range_stabilizer_of_inter_connectedComponentIn_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_of_inter_connectedComponentIn_nonempty

#check TopComb.finite_image_orbitTypeOf_of_isFiniteType
/-- info: 'TopComb.finite_image_orbitTypeOf_of_isFiniteType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_orbitTypeOf_of_isFiniteType
