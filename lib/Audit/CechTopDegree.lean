module

import TopComb.Cech.TopDegreeCollapse

/-! # Axiom audit of the library: top-degree Čech cohomology of open sets in `ℝⁿ`

Prints the statements of `Cech/TopDegreeBasic.lean`, `Cech/TopDegreeBalls.lean`,
`Cech/TopDegree.lean` and `Cech/TopDegreeCollapse.lean` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechTopDegree.lean`.

The statements: vanishing of `Ȟⁱ` above the covering dimension, the relative Mayer–Vietoris
surjection in the top degree, the restrictions `Ȟⁿ(W⁺, W⁺ − B; M) → Ȟⁿ(W⁺, ∞; M)` for balls `B`
in a connected open set `W ⊆ ℝⁿ`, the isomorphism `Ȟⁿ(W⁺, ∞; M) ≅ M`, the vanishing of the
restriction to a proper closed subset, the collapse `W⁺ → (ℝⁿ)⁺` and finite coverings of `W⁺`
carrying `Ȟⁿ(W⁺, ∞; M)`. -/

#check TopComb.Cech.singleton_infty_subset_compl_onePointTrace
/-- info: 'TopComb.Cech.singleton_infty_subset_compl_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_compl_onePointTrace

#check TopComb.Cech.ballImage
/-- info: 'TopComb.Cech.ballImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage

#check TopComb.Cech.range_restrictMap_biUnion_le
/-- info: 'TopComb.Cech.range_restrictMap_biUnion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_restrictMap_biUnion_le

#check TopComb.Cech.iSup_ballImage_eq_top
/-- info: 'TopComb.Cech.iSup_ballImage_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iSup_ballImage_eq_top

#check TopComb.Cech.onePointBallCompl_subset_preimage_onePointRestrict
/-- info: 'TopComb.Cech.onePointBallCompl_subset_preimage_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallCompl_subset_preimage_onePointRestrict

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_ballCompl
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_ballCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_ballCompl

#check TopComb.Cech.cohomologyMap_onePointRestrict_restrictMap
/-- info: 'TopComb.Cech.cohomologyMap_onePointRestrict_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointRestrict_restrictMap

#check TopComb.Cech.injective_restrictMap_onePointTrace
/-- info: 'TopComb.Cech.injective_restrictMap_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restrictMap_onePointTrace

#check TopComb.Cech.bijective_restrictMap_onePointTrace_of_subset
/-- info: 'TopComb.Cech.bijective_restrictMap_onePointTrace_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_onePointTrace_of_subset

#check TopComb.Cech.ballImage_eq_of_subset
/-- info: 'TopComb.Cech.ballImage_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage_eq_of_subset

#check TopComb.Cech.ballImage_eq_of_mem
/-- info: 'TopComb.Cech.ballImage_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage_eq_of_mem

#check TopComb.Cech.ballImage_eq
/-- info: 'TopComb.Cech.ballImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage_eq

#check TopComb.Cech.coveringDimLE_onePoint_euclidean
/-- info: 'TopComb.Cech.coveringDimLE_onePoint_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringDimLE_onePoint_euclidean

#check TopComb.Cech.subsingleton_cohomology_onePoint_euclidean
/-- info: 'TopComb.Cech.subsingleton_cohomology_onePoint_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_onePoint_euclidean

#check TopComb.Cech.ballImage_eq_top
/-- info: 'TopComb.Cech.ballImage_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage_eq_top

#check TopComb.Cech.bijective_restrictMap_onePointTrace
/-- info: 'TopComb.Cech.bijective_restrictMap_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_onePointTrace

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty

#check TopComb.Cech.exists_ball_subset_compl
/-- info: 'TopComb.Cech.exists_ball_subset_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ball_subset_compl

#check TopComb.Cech.cohomologyMap_subtype_eq_zero
/-- info: 'TopComb.Cech.cohomologyMap_subtype_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_subtype_eq_zero

#check TopComb.Cech.onePointTopEquiv
/-- info: 'TopComb.Cech.onePointTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointTopEquiv

#check TopComb.Cech.exists_coe_notMem_of_ne_univ
/-- info: 'TopComb.Cech.exists_coe_notMem_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_coe_notMem_of_ne_univ

#check TopComb.Cech.cohomologyMap_subtype_eq_zero_of_ne_univ
/-- info: 'TopComb.Cech.cohomologyMap_subtype_eq_zero_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_subtype_eq_zero_of_ne_univ

#check TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding

#check TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding_comp
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_isClosedEmbedding_comp

#check TopComb.Cech.onePointTrace
/-- info: 'TopComb.Cech.onePointTrace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointTrace

#check TopComb.Cech.mem_onePointTrace
/-- info: 'TopComb.Cech.mem_onePointTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_onePointTrace

#check TopComb.Cech.infty_notMem_onePointTrace
/-- info: 'TopComb.Cech.infty_notMem_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infty_notMem_onePointTrace

#check TopComb.Cech.isOpen_onePointTrace
/-- info: 'TopComb.Cech.isOpen_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_onePointTrace

#check TopComb.Cech.onePointRestrict
/-- info: 'TopComb.Cech.onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointRestrict

#check TopComb.Cech.onePointRestrict_infty
/-- info: 'TopComb.Cech.onePointRestrict_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointRestrict_infty

#check TopComb.Cech.onePointRestrict_coe_of_mem
/-- info: 'TopComb.Cech.onePointRestrict_coe_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointRestrict_coe_of_mem

#check TopComb.Cech.onePointRestrict_coe_of_notMem
/-- info: 'TopComb.Cech.onePointRestrict_coe_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointRestrict_coe_of_notMem

#check TopComb.Cech.singleton_infty_subset_preimage_onePointRestrict
/-- info: 'TopComb.Cech.singleton_infty_subset_preimage_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_preimage_onePointRestrict

#check TopComb.Cech.compl_image_subset_preimage_onePointRestrict
/-- info: 'TopComb.Cech.compl_image_subset_preimage_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compl_image_subset_preimage_onePointRestrict

#check TopComb.Cech.continuous_onePointRestrict
/-- info: 'TopComb.Cech.continuous_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_onePointRestrict

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict

#check TopComb.Cech.subsingleton_relCohomology_of_dimLE
/-- info: 'TopComb.Cech.subsingleton_relCohomology_of_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_relCohomology_of_dimLE

#check TopComb.Cech.subsingleton_cohomology_of_coveringDimLE
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_coveringDimLE

#check TopComb.Cech.surjective_restrictMap_inter_add
/-- info: 'TopComb.Cech.surjective_restrictMap_inter_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_restrictMap_inter_add

#check TopComb.Cech.range_restrictMap_inter_le
/-- info: 'TopComb.Cech.range_restrictMap_inter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_restrictMap_inter_le

#check TopComb.Cech.surjective_toCohomology_of_refines
/-- info: 'TopComb.Cech.surjective_toCohomology_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toCohomology_of_refines

#check TopComb.Cech.onePointCollapse
/-- info: 'TopComb.Cech.onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCollapse

#check TopComb.Cech.onePointCollapse_infty
/-- info: 'TopComb.Cech.onePointCollapse_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCollapse_infty

#check TopComb.Cech.onePointCollapse_onePointRestrict
/-- info: 'TopComb.Cech.onePointCollapse_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCollapse_onePointRestrict

#check TopComb.Cech.compl_onePointTrace_subset_preimage_onePointCollapse
/-- info: 'TopComb.Cech.compl_onePointTrace_subset_preimage_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compl_onePointTrace_subset_preimage_onePointCollapse

#check TopComb.Cech.singleton_infty_subset_preimage_onePointCollapse
/-- info: 'TopComb.Cech.singleton_infty_subset_preimage_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_preimage_onePointCollapse

#check TopComb.Cech.surjective_onePointRestrict
/-- info: 'TopComb.Cech.surjective_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_onePointRestrict

#check TopComb.Cech.continuous_onePointCollapse
/-- info: 'TopComb.Cech.continuous_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_onePointCollapse

#check TopComb.Cech.cohomologyMap_onePointBlowUpMap
/-- info: 'TopComb.Cech.cohomologyMap_onePointBlowUpMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointBlowUpMap

#check TopComb.Cech.bijective_cohomologyMap_onePointCollapse
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointCollapse

#check TopComb.Cech.exists_finite_covering_onePoint
/-- info: 'TopComb.Cech.exists_finite_covering_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_covering_onePoint
