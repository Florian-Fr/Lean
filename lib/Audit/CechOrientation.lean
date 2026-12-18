module

import TopComb.Cech.OrientationCoeff
import TopComb.Cech.OrientationSubspace
import TopComb.Cech.OrientationReflection
import TopComb.Cech.OrientationProper

/-! # Axiom audit of the library: Čech orientations of locally Euclidean spaces

Prints the statements of `Cech/ManifoldCells.lean`, `Cech/ManifoldTopDegree.lean`,
`Cech/Orientation.lean`, `Cech/OrientationCoeff.lean`, `Cech/OrientationSubspace.lean`,
`Cech/OrientationReflection.lean`, `Cech/StrongExcision.lean`, `Cech/OrientationProduct.lean`,
`Cech/OrientationCovering.lean` and `Cech/OrientationProper.lean` and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/CechOrientation.lean`.

The statements: open cells and locally Euclidean spaces, the groups `Ȟⁱ(X⁺, X⁺ − U; M)` and
their extensions, the collapse `X⁺ → W⁺`, the top group `Ȟⁿ(X⁺, X⁺ − U; M) ≅ M` of a cell, the
vanishing above the dimension, the generation of `Ȟⁿ(X⁺, ∞; M)` by cells, orientations and the
bijectivity of the extensions `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)`, coefficients `𝔽₂`, `𝔽_p` and
`ℤ`, open subspaces, homeomorphisms, disjoint unions, components and compact spaces,
reflections acting by `−1`, relative homeomorphisms of compact pairs, products with `ℝᵐ`, and
deck transformations of local homeomorphisms into orientable spaces, and top classes detected
through proper maps. -/





#check TopComb.Cech.IsOpenCell
/-- info: 'TopComb.Cech.IsOpenCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell

#check TopComb.Cech.IsLocallyEuclidean
/-- info: 'TopComb.Cech.IsLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean

#check TopComb.Cech.IsOpenCell.isOpen
/-- info: 'TopComb.Cech.IsOpenCell.isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.isOpen

#check TopComb.Cech.IsOpenCell.nonempty
/-- info: 'TopComb.Cech.IsOpenCell.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.nonempty

#check TopComb.Cech.IsOpenCell.isConnected
/-- info: 'TopComb.Cech.IsOpenCell.isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.isConnected

#check TopComb.Cech.IsOpenCell.isPreconnected
/-- info: 'TopComb.Cech.IsOpenCell.isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.isPreconnected

#check TopComb.Cech.isOpenCell_range
/-- info: 'TopComb.Cech.isOpenCell_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpenCell_range

#check TopComb.Cech.IsOpenCell.exists_isOpenEmbedding
/-- info: 'TopComb.Cech.IsOpenCell.exists_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.exists_isOpenEmbedding

#check TopComb.Cech.IsOpenCell.image_homeomorph
/-- info: 'TopComb.Cech.IsOpenCell.image_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.image_homeomorph

#check TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding
/-- info: 'TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding

#check TopComb.Cech.IsOpenCell.image_val
/-- info: 'TopComb.Cech.IsOpenCell.image_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.image_val

#check TopComb.Cech.IsOpenCell.preimage_val
/-- info: 'TopComb.Cech.IsOpenCell.preimage_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.preimage_val

#check TopComb.Cech.preimage_val_image_val
/-- info: 'TopComb.Cech.preimage_val_image_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_val_image_val

#check TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset
/-- info: 'TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset

#check TopComb.Cech.isLocallyEuclidean_iff
/-- info: 'TopComb.Cech.isLocallyEuclidean_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_iff

#check TopComb.Cech.isLocallyEuclidean_of_chartedSpace
/-- info: 'TopComb.Cech.isLocallyEuclidean_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_of_chartedSpace

#check TopComb.Cech.isLocallyEuclidean_euclideanSpace
/-- info: 'TopComb.Cech.isLocallyEuclidean_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_euclideanSpace

#check TopComb.Cech.IsLocallyEuclidean.subtype
/-- info: 'TopComb.Cech.IsLocallyEuclidean.subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.subtype

#check TopComb.Cech.IsLocallyEuclidean.homeomorph
/-- info: 'TopComb.Cech.IsLocallyEuclidean.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.homeomorph

#check TopComb.Cech.IsLocallyEuclidean.eq
/-- info: 'TopComb.Cech.IsLocallyEuclidean.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.eq

#check TopComb.Cech.IsLocallyEuclidean.locallyCompactSpace
/-- info: 'TopComb.Cech.IsLocallyEuclidean.locallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.locallyCompactSpace

#check TopComb.Cech.IsLocallyEuclidean.coveringDim_le
/-- info: 'TopComb.Cech.IsLocallyEuclidean.coveringDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.coveringDim_le

#check TopComb.Cech.onePointCompl
/-- info: 'TopComb.Cech.onePointCompl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl

#check TopComb.Cech.infty_mem_onePointCompl
/-- info: 'TopComb.Cech.infty_mem_onePointCompl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infty_mem_onePointCompl

#check TopComb.Cech.singleton_infty_subset_onePointCompl
/-- info: 'TopComb.Cech.singleton_infty_subset_onePointCompl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_onePointCompl

#check TopComb.Cech.coe_mem_onePointCompl
/-- info: 'TopComb.Cech.coe_mem_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_mem_onePointCompl

#check TopComb.Cech.isClosed_onePointCompl
/-- info: 'TopComb.Cech.isClosed_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_onePointCompl

#check TopComb.Cech.onePointCompl_mono
/-- info: 'TopComb.Cech.onePointCompl_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_mono

#check TopComb.Cech.onePointCompl_union
/-- info: 'TopComb.Cech.onePointCompl_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_union

#check TopComb.Cech.onePointCompl_empty
/-- info: 'TopComb.Cech.onePointCompl_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_empty

#check TopComb.Cech.onePointCompl_univ
/-- info: 'TopComb.Cech.onePointCompl_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_univ

#check TopComb.Cech.compactCohomology
/-- info: 'TopComb.Cech.compactCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compactCohomology

#check TopComb.Cech.extendMap
/-- info: 'TopComb.Cech.extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendMap

#check TopComb.Cech.toInftyMap
/-- info: 'TopComb.Cech.toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toInftyMap

#check TopComb.Cech.restrictMap_restrictMap_apply
/-- info: 'TopComb.Cech.restrictMap_restrictMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_restrictMap_apply

#check TopComb.Cech.extendMap_extendMap_apply
/-- info: 'TopComb.Cech.extendMap_extendMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendMap_extendMap_apply

#check TopComb.Cech.toInftyMap_extendMap_apply
/-- info: 'TopComb.Cech.toInftyMap_extendMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toInftyMap_extendMap_apply

#check TopComb.Cech.extendMap_self_apply
/-- info: 'TopComb.Cech.extendMap_self_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendMap_self_apply

#check TopComb.Cech.compl_onePointTrace_self
/-- info: 'TopComb.Cech.compl_onePointTrace_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compl_onePointTrace_self

#check TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict
/-- info: 'TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict

#check TopComb.Cech.onePointCompl_subset_preimage_compl_onePointTrace
/-- info: 'TopComb.Cech.onePointCompl_subset_preimage_compl_onePointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_subset_preimage_compl_onePointTrace

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_of_isCompact
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_of_isCompact

#check TopComb.Cech.exists_onePointCompl_subset
/-- info: 'TopComb.Cech.exists_onePointCompl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_onePointCompl_subset

#check TopComb.Cech.exists_compl_onePointTrace_subset
/-- info: 'TopComb.Cech.exists_compl_onePointTrace_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_compl_onePointTrace_subset

#check TopComb.Cech.onePointCompl_mem_nhdsSet
/-- info: 'TopComb.Cech.onePointCompl_mem_nhdsSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_mem_nhdsSet

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_onePointCompl
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_onePointCompl

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_compl
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_compl

#check TopComb.Cech.collapseEquiv
/-- info: 'TopComb.Cech.collapseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.collapseEquiv

#check TopComb.Cech.collapseEquiv_apply
/-- info: 'TopComb.Cech.collapseEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.collapseEquiv_apply

#check TopComb.Cech.EuclideanLift
/-- info: 'TopComb.Cech.EuclideanLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EuclideanLift

#check TopComb.Cech.euclideanLiftHomeomorph
/-- info: 'TopComb.Cech.euclideanLiftHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanLiftHomeomorph

#check TopComb.Cech.finrank_euclideanLift
/-- info: 'TopComb.Cech.finrank_euclideanLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_euclideanLift

#check TopComb.Cech.coveringDim_euclideanLift_subtype_le
/-- info: 'TopComb.Cech.coveringDim_euclideanLift_subtype_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringDim_euclideanLift_subtype_le

#check TopComb.Cech.subsingleton_cohomology_onePoint_euclideanLift
/-- info: 'TopComb.Cech.subsingleton_cohomology_onePoint_euclideanLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_onePoint_euclideanLift

#check TopComb.Cech.ballImage_eq_top_euclideanLift
/-- info: 'TopComb.Cech.ballImage_eq_top_euclideanLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ballImage_eq_top_euclideanLift

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_euclideanLift
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_euclideanLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_infty_euclideanLift

#check TopComb.Cech.IsOpenCell.nonempty_homeomorph
/-- info: 'TopComb.Cech.IsOpenCell.nonempty_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.nonempty_homeomorph

#check TopComb.Cech.preimage_onePointCongr_singleton_infty
/-- info: 'TopComb.Cech.preimage_onePointCongr_singleton_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_onePointCongr_singleton_infty

#check TopComb.Cech.cellEquiv
/-- info: 'TopComb.Cech.cellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellEquiv

#check TopComb.Cech.subsingleton_compactCohomology
/-- info: 'TopComb.Cech.subsingleton_compactCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_compactCohomology

#check TopComb.Cech.preimage_onePointCongr_onePointCompl
/-- info: 'TopComb.Cech.preimage_onePointCongr_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_onePointCongr_onePointCompl

#check TopComb.Cech.bijective_of_comp_eq
/-- info: 'TopComb.Cech.bijective_of_comp_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_of_comp_eq

#check TopComb.Cech.bijective_extendMap_of_isOpenCell
/-- info: 'TopComb.Cech.bijective_extendMap_of_isOpenCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_extendMap_of_isOpenCell

#check TopComb.Cech.IsLocallyEuclidean.coveringDimLE_onePoint
/-- info: 'TopComb.Cech.IsLocallyEuclidean.coveringDimLE_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.coveringDimLE_onePoint

#check TopComb.Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean
/-- info: 'TopComb.Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean

#check TopComb.Cech.range_restrictMap_biInter_le
/-- info: 'TopComb.Cech.range_restrictMap_biInter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_restrictMap_biInter_le

#check TopComb.Cech.iSup_range_restrictMap_eq_top
/-- info: 'TopComb.Cech.iSup_range_restrictMap_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iSup_range_restrictMap_eq_top

#check TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset_inter
/-- info: 'TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.exists_isOpenCell_subset_inter

#check TopComb.Cech.IsLocallyEuclidean.eq_of_isPreconnected
/-- info: 'TopComb.Cech.IsLocallyEuclidean.eq_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.eq_of_isPreconnected

#check TopComb.Cech.iSup_range_extendMap_eq_top
/-- info: 'TopComb.Cech.iSup_range_extendMap_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iSup_range_extendMap_eq_top

#check TopComb.Cech.iSup_range_toInftyMap_eq_top
/-- info: 'TopComb.Cech.iSup_range_toInftyMap_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iSup_range_toInftyMap_eq_top

#check TopComb.Cech.range_toInftyMap_eq_of_subset
/-- info: 'TopComb.Cech.range_toInftyMap_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_toInftyMap_eq_of_subset

#check TopComb.Cech.range_toInftyMap_eq
/-- info: 'TopComb.Cech.range_toInftyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_toInftyMap_eq

#check TopComb.Cech.surjective_toInftyMap
/-- info: 'TopComb.Cech.surjective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toInftyMap

#check TopComb.Cech.injective_toInftyMap_iff
/-- info: 'TopComb.Cech.injective_toInftyMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_toInftyMap_iff

#check TopComb.Cech.injective_restrictMap_zero
/-- info: 'TopComb.Cech.injective_restrictMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restrictMap_zero

#check TopComb.Cech.exists_restrictMap_eq_of_add_eq_zero
/-- info: 'TopComb.Cech.exists_restrictMap_eq_of_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_restrictMap_eq_of_add_eq_zero

#check TopComb.Cech.onePointCompl_inter
/-- info: 'TopComb.Cech.onePointCompl_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_inter

#check TopComb.Cech.linearMap_ext_of_isOpenCell
/-- info: 'TopComb.Cech.linearMap_ext_of_isOpenCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.linearMap_ext_of_isOpenCell

#check TopComb.Cech.exists_linearMap_union
/-- info: 'TopComb.Cech.exists_linearMap_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_linearMap_union

#check TopComb.Cech.IsOrientation
/-- info: 'TopComb.Cech.IsOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation

#check TopComb.Cech.IsOrientation.bijective
/-- info: 'TopComb.Cech.IsOrientation.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.bijective

#check TopComb.Cech.IsOrientation.extendMap_eq
/-- info: 'TopComb.Cech.IsOrientation.extendMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.extendMap_eq

#check TopComb.Cech.IsOrientable
/-- info: 'TopComb.Cech.IsOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable

#check TopComb.Cech.IsOrientation.coord
/-- info: 'TopComb.Cech.IsOrientation.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.coord

#check TopComb.Cech.IsOrientation.coord_smul
/-- info: 'TopComb.Cech.IsOrientation.coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.coord_smul

#check TopComb.Cech.IsOrientation.coord_self
/-- info: 'TopComb.Cech.IsOrientation.coord_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.coord_self

#check TopComb.Cech.IsOrientation.coord_symm_apply
/-- info: 'TopComb.Cech.IsOrientation.coord_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.coord_symm_apply

#check TopComb.Cech.IsOrientation.coord_extendMap
/-- info: 'TopComb.Cech.IsOrientation.coord_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.coord_extendMap

#check TopComb.Cech.IsOrientation.exists_linearMap_biUnion
/-- info: 'TopComb.Cech.IsOrientation.exists_linearMap_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.exists_linearMap_biUnion

#check TopComb.Cech.IsOrientation.injective_toInftyMap
/-- info: 'TopComb.Cech.IsOrientation.injective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.injective_toInftyMap

#check TopComb.Cech.IsOrientation.bijective_toInftyMap
/-- info: 'TopComb.Cech.IsOrientation.bijective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.bijective_toInftyMap

#check TopComb.Cech.IsOrientation.topEquiv
/-- info: 'TopComb.Cech.IsOrientation.topEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.topEquiv

#check TopComb.Cech.IsOrientation.topEquiv_toInftyMap
/-- info: 'TopComb.Cech.IsOrientation.topEquiv_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.topEquiv_toInftyMap

#check TopComb.Cech.IsOrientable.nonempty_linearEquiv
/-- info: 'TopComb.Cech.IsOrientable.nonempty_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.nonempty_linearEquiv

#check TopComb.Cech.IsOrientable.injective_toInftyMap
/-- info: 'TopComb.Cech.IsOrientable.injective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.injective_toInftyMap

#check TopComb.Cech.IsOrientable.bijective_toInftyMap
/-- info: 'TopComb.Cech.IsOrientable.bijective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.bijective_toInftyMap

#check TopComb.Cech.bijective_smul_linearEquiv_one
/-- info: 'TopComb.Cech.bijective_smul_linearEquiv_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smul_linearEquiv_one

#check TopComb.Cech.isOrientable_of_injective_toInftyMap
/-- info: 'TopComb.Cech.isOrientable_of_injective_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_injective_toInftyMap

#check TopComb.Cech.isOrientable_of_nontrivial
/-- info: 'TopComb.Cech.isOrientable_of_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_nontrivial

#check TopComb.Cech.IsOrientation.exists_unit_smul
/-- info: 'TopComb.Cech.IsOrientation.exists_unit_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientation.exists_unit_smul

#check TopComb.Cech.bijective_toSpanSingleton_map
/-- info: 'TopComb.Cech.bijective_toSpanSingleton_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_toSpanSingleton_map

#check TopComb.Cech.bijective_toSpanSingleton_neg
/-- info: 'TopComb.Cech.bijective_toSpanSingleton_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_toSpanSingleton_neg

#check TopComb.Cech.linearEquiv_int_eq_one_or
/-- info: 'TopComb.Cech.linearEquiv_int_eq_one_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.linearEquiv_int_eq_one_or

#check TopComb.Cech.eq_or_eq_neg_of_bijective_toSpanSingleton
/-- info: 'TopComb.Cech.eq_or_eq_neg_of_bijective_toSpanSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_or_eq_neg_of_bijective_toSpanSingleton

#check TopComb.Cech.isOrientable_zmod_two
/-- info: 'TopComb.Cech.isOrientable_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_zmod_two

#check TopComb.Cech.reductionLinearMap
/-- info: 'TopComb.Cech.reductionLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionLinearMap

#check TopComb.Cech.reductionMap
/-- info: 'TopComb.Cech.reductionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionMap

#check TopComb.Cech.reductionMap_toSpanSingleton
/-- info: 'TopComb.Cech.reductionMap_toSpanSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionMap_toSpanSingleton

#check TopComb.Cech.reductionMap_restrictMap
/-- info: 'TopComb.Cech.reductionMap_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionMap_restrictMap

#check TopComb.Cech.surjective_reductionMap_compactCohomology
/-- info: 'TopComb.Cech.surjective_reductionMap_compactCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_reductionMap_compactCohomology

#check TopComb.Cech.bijective_smul_reductionMap
/-- info: 'TopComb.Cech.bijective_smul_reductionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smul_reductionMap

#check TopComb.Cech.IsOrientable.zmod
/-- info: 'TopComb.Cech.IsOrientable.zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.zmod

#check TopComb.Cech.IsOrientable.nonempty_linearEquiv_zmod
/-- info: 'TopComb.Cech.IsOrientable.nonempty_linearEquiv_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.nonempty_linearEquiv_zmod

#check TopComb.Cech.zmod_val_le_half_or_neg
/-- info: 'TopComb.Cech.zmod_val_le_half_or_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.zmod_val_le_half_or_neg

#check TopComb.Cech.not_zmod_val_le_half_and_neg
/-- info: 'TopComb.Cech.not_zmod_val_le_half_and_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_zmod_val_le_half_and_neg

#check TopComb.Cech.IsOrientable.of_zmod
/-- info: 'TopComb.Cech.IsOrientable.of_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.of_zmod

#check TopComb.Cech.isOrientable_int_of_nontrivial
/-- info: 'TopComb.Cech.isOrientable_int_of_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_int_of_nontrivial

#check TopComb.Cech.isOrientable_int_iff_nontrivial
/-- info: 'TopComb.Cech.isOrientable_int_iff_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_int_iff_nontrivial

#check TopComb.Cech.nonempty_linearEquiv_zmod_two
/-- info: 'TopComb.Cech.nonempty_linearEquiv_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_linearEquiv_zmod_two

#check TopComb.Cech.bijective_smul_map
/-- info: 'TopComb.Cech.bijective_smul_map' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smul_map

#check TopComb.Cech.compl_onePointTrace_image_val
/-- info: 'TopComb.Cech.compl_onePointTrace_image_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compl_onePointTrace_image_val

#check TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict_of_image_eq
/-- info: 'TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict_of_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_subset_preimage_onePointRestrict_of_image_eq

#check TopComb.Cech.bijective_cohomologyMap_onePointRestrict_image
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointRestrict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointRestrict_image

#check TopComb.Cech.cohomologyMap_onePointRestrict_extendMap_apply
/-- info: 'TopComb.Cech.cohomologyMap_onePointRestrict_extendMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointRestrict_extendMap_apply

#check TopComb.Cech.IsOrientable.subtype
/-- info: 'TopComb.Cech.IsOrientable.subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.subtype

#check TopComb.Cech.preimage_onePointCongr_onePointCompl_image
/-- info: 'TopComb.Cech.preimage_onePointCongr_onePointCompl_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_onePointCongr_onePointCompl_image

#check TopComb.Cech.IsOrientable.of_homeomorph
/-- info: 'TopComb.Cech.IsOrientable.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.of_homeomorph

#check TopComb.Cech.isOrientable_of_iUnion
/-- info: 'TopComb.Cech.isOrientable_of_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_iUnion

#check TopComb.Cech.isOrientable_iff_connectedComponent
/-- info: 'TopComb.Cech.isOrientable_iff_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_iff_connectedComponent

#check TopComb.Cech.bijective_cohomologyMap_coe_onePoint
/-- info: 'TopComb.Cech.bijective_cohomologyMap_coe_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_coe_onePoint

#check TopComb.Cech.compactSpaceEquiv
/-- info: 'TopComb.Cech.compactSpaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compactSpaceEquiv

#check TopComb.Cech.IsOrientable.nonempty_linearEquiv_of_compactSpace
/-- info: 'TopComb.Cech.IsOrientable.nonempty_linearEquiv_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOrientable.nonempty_linearEquiv_of_compactSpace

#check TopComb.Cech.cohomologyMap_eq_self_of_restrictMap_eq_zero
/-- info: 'TopComb.Cech.cohomologyMap_eq_self_of_restrictMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_self_of_restrictMap_eq_zero

#check TopComb.Cech.onePointCompl_subset_preimage_onePointCongr
/-- info: 'TopComb.Cech.onePointCompl_subset_preimage_onePointCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointCompl_subset_preimage_onePointCongr

#check TopComb.Cech.singleton_infty_subset_preimage_onePointCongr
/-- info: 'TopComb.Cech.singleton_infty_subset_preimage_onePointCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_preimage_onePointCongr

#check TopComb.Cech.eq_zero_of_extendMap_add_extendMap_eq_zero
/-- info: 'TopComb.Cech.eq_zero_of_extendMap_add_extendMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_extendMap_add_extendMap_eq_zero

#check TopComb.Cech.surjective_toInftyMap_of_isOpen
/-- info: 'TopComb.Cech.surjective_toInftyMap_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toInftyMap_of_isOpen

#check TopComb.Cech.cohomologyMap_onePointCongr_eq_neg
/-- info: 'TopComb.Cech.cohomologyMap_onePointCongr_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointCongr_eq_neg

#check TopComb.Cech.coordReflection
/-- info: 'TopComb.Cech.coordReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coordReflection

#check TopComb.Cech.coordReflection_apply_zero
/-- info: 'TopComb.Cech.coordReflection_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coordReflection_apply_zero

#check TopComb.Cech.coordReflection_apply_of_ne
/-- info: 'TopComb.Cech.coordReflection_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coordReflection_apply_of_ne

#check TopComb.Cech.cohomologyMap_coordReflection_eq_neg
/-- info: 'TopComb.Cech.cohomologyMap_coordReflection_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_coordReflection_eq_neg

#check TopComb.Cech.preimage_image_eq_of_relHomeomorph
/-- info: 'TopComb.Cech.preimage_image_eq_of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_image_eq_of_relHomeomorph

#check TopComb.Cech.image_mem_nhdsSet_of_relHomeomorph
/-- info: 'TopComb.Cech.image_mem_nhdsSet_of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_mem_nhdsSet_of_relHomeomorph

#check TopComb.Cech.bijective_cohomologyMap_image_of_relHomeomorph
/-- info: 'TopComb.Cech.bijective_cohomologyMap_image_of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_image_of_relHomeomorph

#check TopComb.Cech.bijective_cohomologyMap_of_relHomeomorph
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_relHomeomorph

#check TopComb.Cech.segEmbed
/-- info: 'TopComb.Cech.segEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segEmbed

#check TopComb.Cech.abs_segEmbed_lt
/-- info: 'TopComb.Cech.abs_segEmbed_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.abs_segEmbed_lt

#check TopComb.Cech.abs_le_one_of_seg
/-- info: 'TopComb.Cech.abs_le_one_of_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.abs_le_one_of_seg

#check TopComb.Cech.mem_range_segEmbed
/-- info: 'TopComb.Cech.mem_range_segEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_range_segEmbed

#check TopComb.Cech.isOpenEmbedding_segEmbed
/-- info: 'TopComb.Cech.isOpenEmbedding_segEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpenEmbedding_segEmbed

#check TopComb.Cech.suspEmbed
/-- info: 'TopComb.Cech.suspEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspEmbed

#check TopComb.Cech.isOpenEmbedding_suspEmbed
/-- info: 'TopComb.Cech.isOpenEmbedding_suspEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpenEmbedding_suspEmbed

#check TopComb.Cech.mem_range_suspEmbed
/-- info: 'TopComb.Cech.mem_range_suspEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_range_suspEmbed

#check TopComb.Cech.suspCollapse
/-- info: 'TopComb.Cech.suspCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspCollapse

#check TopComb.Cech.suspCollapse_suspEmbed
/-- info: 'TopComb.Cech.suspCollapse_suspEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspCollapse_suspEmbed

#check TopComb.Cech.suspCollapse_of_notMem
/-- info: 'TopComb.Cech.suspCollapse_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspCollapse_of_notMem

#check TopComb.Cech.preimage_suspCollapse_image_coe
/-- info: 'TopComb.Cech.preimage_suspCollapse_image_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_suspCollapse_image_coe

#check TopComb.Cech.continuous_suspCollapse
/-- info: 'TopComb.Cech.continuous_suspCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_suspCollapse

#check TopComb.Cech.surjective_suspCollapse
/-- info: 'TopComb.Cech.surjective_suspCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_suspCollapse

#check TopComb.Cech.preimage_suspCollapse_eq_segRel
/-- info: 'TopComb.Cech.preimage_suspCollapse_eq_segRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_suspCollapse_eq_segRel

#check TopComb.Cech.injOn_suspCollapse
/-- info: 'TopComb.Cech.injOn_suspCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injOn_suspCollapse

#check TopComb.Cech.bijective_cohomologyMap_suspCollapse
/-- info: 'TopComb.Cech.bijective_cohomologyMap_suspCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_suspCollapse

#check TopComb.Cech.suspMap
/-- info: 'TopComb.Cech.suspMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspMap

#check TopComb.Cech.suspMap_restrictMap
/-- info: 'TopComb.Cech.suspMap_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspMap_restrictMap

#check TopComb.Cech.euclideanProdHomeomorph
/-- info: 'TopComb.Cech.euclideanProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanProdHomeomorph

#check TopComb.Cech.realHomeomorphEuclidean
/-- info: 'TopComb.Cech.realHomeomorphEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.realHomeomorphEuclidean

#check TopComb.Cech.IsOpenCell.prod
/-- info: 'TopComb.Cech.IsOpenCell.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.prod

#check TopComb.Cech.IsOpenCell.prod_real
/-- info: 'TopComb.Cech.IsOpenCell.prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.prod_real

#check TopComb.Cech.IsLocallyEuclidean.prod
/-- info: 'TopComb.Cech.IsLocallyEuclidean.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.prod

#check TopComb.Cech.IsLocallyEuclidean.prod_real
/-- info: 'TopComb.Cech.IsLocallyEuclidean.prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.prod_real

#check TopComb.Cech.IsLocallyEuclidean.locallyConnectedSpace
/-- info: 'TopComb.Cech.IsLocallyEuclidean.locallyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.locallyConnectedSpace

#check TopComb.Cech.preimage_suspCollapse_onePointCompl
/-- info: 'TopComb.Cech.preimage_suspCollapse_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_suspCollapse_onePointCompl

#check TopComb.Cech.preimage_suspCollapse_infty
/-- info: 'TopComb.Cech.preimage_suspCollapse_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_suspCollapse_infty

#check TopComb.Cech.suspCompactMap
/-- info: 'TopComb.Cech.suspCompactMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspCompactMap

#check TopComb.Cech.suspInftyMap
/-- info: 'TopComb.Cech.suspInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspInftyMap

#check TopComb.Cech.suspInftyMap_toInftyMap
/-- info: 'TopComb.Cech.suspInftyMap_toInftyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspInftyMap_toInftyMap

#check TopComb.Cech.injective_toInftyMap_prod_iff
/-- info: 'TopComb.Cech.injective_toInftyMap_prod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_toInftyMap_prod_iff

#check TopComb.Cech.isOrientable_prod_real_iff_of_preconnected
/-- info: 'TopComb.Cech.isOrientable_prod_real_iff_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_prod_real_iff_of_preconnected

#check TopComb.Cech.connectedComponentProdRealHomeomorph
/-- info: 'TopComb.Cech.connectedComponentProdRealHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.connectedComponentProdRealHomeomorph

#check TopComb.Cech.isOrientable_prod_real_iff
/-- info: 'TopComb.Cech.isOrientable_prod_real_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_prod_real_iff

#check TopComb.Cech.prodEuclideanSuccHomeomorph
/-- info: 'TopComb.Cech.prodEuclideanSuccHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodEuclideanSuccHomeomorph

#check TopComb.Cech.isOrientable_prod_iff
/-- info: 'TopComb.Cech.isOrientable_prod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_prod_iff

#check TopComb.Cech.openCollapse
/-- info: 'TopComb.Cech.openCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse

#check TopComb.Cech.openCollapse_apply
/-- info: 'TopComb.Cech.openCollapse_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse_apply

#check TopComb.Cech.openCollapse_of_notMem
/-- info: 'TopComb.Cech.openCollapse_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse_of_notMem

#check TopComb.Cech.preimage_openCollapse_image_coe
/-- info: 'TopComb.Cech.preimage_openCollapse_image_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_openCollapse_image_coe

#check TopComb.Cech.preimage_openCollapse_onePointCompl
/-- info: 'TopComb.Cech.preimage_openCollapse_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_openCollapse_onePointCompl

#check TopComb.Cech.openCollapse_comp
/-- info: 'TopComb.Cech.openCollapse_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse_comp

#check TopComb.Cech.openCollapse_comp_eq
/-- info: 'TopComb.Cech.openCollapse_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse_comp_eq

#check TopComb.Cech.continuous_openCollapse
/-- info: 'TopComb.Cech.continuous_openCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_openCollapse

#check TopComb.Cech.bijective_cohomologyMap_openCollapse
/-- info: 'TopComb.Cech.bijective_cohomologyMap_openCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_openCollapse

#check TopComb.Cech.eq_of_isPreconnected_of_forall_exists
/-- info: 'TopComb.Cech.eq_of_isPreconnected_of_forall_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_isPreconnected_of_forall_exists

#check TopComb.Cech.isOpenEmbedding_restrict_of_subset
/-- info: 'TopComb.Cech.isOpenEmbedding_restrict_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpenEmbedding_restrict_of_subset

#check TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding_restrict
/-- info: 'TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.image_of_isOpenEmbedding_restrict

#check TopComb.Cech.preimage_openCollapse_val
/-- info: 'TopComb.Cech.preimage_openCollapse_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_openCollapse_val

#check TopComb.Cech.preimage_openCollapse_restrict
/-- info: 'TopComb.Cech.preimage_openCollapse_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_openCollapse_restrict

#check TopComb.Cech.pullbackEquiv
/-- info: 'TopComb.Cech.pullbackEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pullbackEquiv

#check TopComb.Cech.pullbackEquiv_cohomologyMap
/-- info: 'TopComb.Cech.pullbackEquiv_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pullbackEquiv_cohomologyMap

#check TopComb.Cech.extendMap_pullbackEquiv
/-- info: 'TopComb.Cech.extendMap_pullbackEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendMap_pullbackEquiv

#check TopComb.Cech.cohomologyMap_pullbackEquiv_image
/-- info: 'TopComb.Cech.cohomologyMap_pullbackEquiv_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_pullbackEquiv_image

#check TopComb.Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable
/-- info: 'TopComb.Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable

#check TopComb.Cech.continuous_onePointMap_of_isProperMap
/-- info: 'TopComb.Cech.continuous_onePointMap_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_onePointMap_of_isProperMap

#check TopComb.Cech.preimage_onePointMap_onePointCompl
/-- info: 'TopComb.Cech.preimage_onePointMap_onePointCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_onePointMap_onePointCompl

#check TopComb.Cech.openCollapse_onePointMap
/-- info: 'TopComb.Cech.openCollapse_onePointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.openCollapse_onePointMap

#check TopComb.Cech.bijective_cohomologyMap_onePointMap
/-- info: 'TopComb.Cech.bijective_cohomologyMap_onePointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_onePointMap

#check TopComb.Cech.nontrivial_cohomology_of_isProperMap
/-- info: 'TopComb.Cech.nontrivial_cohomology_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nontrivial_cohomology_of_isProperMap

#check TopComb.Cech.nontrivial_cohomology_zmod_two_of_isProperMap
/-- info: 'TopComb.Cech.nontrivial_cohomology_zmod_two_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nontrivial_cohomology_zmod_two_of_isProperMap
