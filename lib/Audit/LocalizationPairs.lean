module

import TopComb.KunnethProducts.ClassifyingProducts
import TopComb.KunnethProducts.Kunneth
import TopComb.SerreCollapse.Differentials
import TopComb.SerreCollapse.RestrictionTower
import TopComb.SerreCollapse.PairTower
import TopComb.SerreCollapse.LocalProductTower
import TopComb.SerreCollapse.OneSkeleton
import TopComb.SerreCollapse.BorelPairs
import TopComb.InvolutionPairs.TrivialPairs
import TopComb.InvolutionPairs.FixedPairs
import TopComb.InvolutionPairs.Subcomplexes
import TopComb.FixedPointSpheres.FixedSpheres
import TopComb.FixedPointSpheres.Complexes
import TopComb.FixedPointSpheres.FreeParity
import TopComb.BorelPairDimensions.RetractCovers
import TopComb.BorelPairDimensions.PairBetti
import TopComb.BorelPairDimensions.GradedDimensions
import TopComb.BorelPairDimensions.FixedPairs

/-!
# Axiom audit: localization and spectral sequences for pairs of spaces with group actions

The Künneth maps of classifying spaces, the Serre spectral sequence of the Borel construction of a
pair, the localization of pairs with an involution, the fixed points of cohomology spheres, and the
Betti numbers of the fixed points of a pair.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `ClassifyingProducts` -/

/--
info: 'TopComb.finsum_prod_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_prod_partitions

/--
info: 'TopComb.piPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piPartition

/--
info: 'TopComb.piPartition_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piPartition_apply

/--
info: 'TopComb.isNumerablePrincipal_piGroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_piGroups

/--
info: 'TopComb.piProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piProj

/--
info: 'TopComb.piForward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piForward

/--
info: 'TopComb.piForward_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piForward_smul

/--
info: 'TopComb.exists_piBackward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_piBackward

/--
info: 'TopComb.piBackward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piBackward

/--
info: 'TopComb.piBackward_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piBackward_smul

/--
info: 'TopComb.piTotal_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piTotal_homotopic_id

/--
info: 'TopComb.piOrbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piOrbitEquiv

/--
info: 'TopComb.piOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piOrbitHomeomorph

/--
info: 'TopComb.piClassifyingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piClassifyingEquiv

/--
info: 'TopComb.piClassifyingEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piClassifyingEquiv_apply

/-! ### `Kunneth` -/

/--
info: 'TopComb.kunnethMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kunnethMap

/--
info: 'TopComb.kunnethMap_tprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kunnethMap_tprod

/--
info: 'TopComb.cohomologyRingMap_kunnethMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyRingMap_kunnethMap

/--
info: 'TopComb.bijective_kunnethMap_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_kunnethMap_of_basis

/--
info: 'TopComb.exists_basis_cohomologyRing_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_cohomologyRing_prod

/--
info: 'TopComb.piSnocHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piSnocHomeomorph

/--
info: 'TopComb.exists_basis_cohomologyRing_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_cohomologyRing_pi

/--
info: 'TopComb.bijective_kunnethMap_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_kunnethMap_pi

/--
info: 'TopComb.bijective_kunnethMap_classifying_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_kunnethMap_classifying_iff

/--
info: 'TopComb.bijective_kunnethMap_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_kunnethMap_classifying

/--
info: 'TopComb.bijective_kunnethMap_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_kunnethMap_torus

/-! ### `Differentials` -/

/--
info: 'TopComb.spectralObject_d_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spectralObject_d_eq_zero_iff

/--
info: 'TopComb.RepresentsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass

/--
info: 'TopComb.surjective_cokernel_π_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cokernel_π_f

/--
info: 'TopComb.cokernel_π_f_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cokernel_π_f_eq_zero_iff

/--
info: 'TopComb.cokernel_d_π' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cokernel_d_π

/--
info: 'TopComb.RepresentsClass.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.exists_class

/--
info: 'TopComb.RepresentsClass.exists_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.exists_rep

/--
info: 'TopComb.RepresentsClass.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.add

/--
info: 'TopComb.RepresentsClass.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.sub

/--
info: 'TopComb.RepresentsClass.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.unique

/--
info: 'TopComb.RepresentsClass.exists_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.exists_of_zero

/--
info: 'TopComb.RepresentsClass.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsClass.map

/--
info: 'TopComb.subobjectSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subobjectSubmodule

/--
info: 'TopComb.subobjectSubmodule_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subobjectSubmodule_mono

/--
info: 'TopComb.d_mem_subobjectSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_mem_subobjectSubmodule

/--
info: 'TopComb.injective_subobject_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_subobject_arrow

/--
info: 'TopComb.filtrationRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationRange

/--
info: 'TopComb.filtrationRange_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationRange_coe

/--
info: 'TopComb.injective_filtrationFunctorArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_filtrationFunctorArrow

/--
info: 'TopComb.filtrationFunctorArrow_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationFunctorArrow_map

/--
info: 'TopComb.filtrationFunctorArrow_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationFunctorArrow_d

/--
info: 'TopComb.filtrationRange_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationRange_mono

/--
info: 'TopComb.Represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents

/--
info: 'TopComb.Represents.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.exists_class

/--
info: 'TopComb.Represents.exists_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.exists_rep

/--
info: 'TopComb.Represents.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.add

/--
info: 'TopComb.Represents.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.sub

/--
info: 'TopComb.Represents.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.unique

/--
info: 'TopComb.Represents.exists_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.exists_of_zero

/--
info: 'TopComb.Represents.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Represents.map

/--
info: 'TopComb.filtration_sum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtration_sum_iff

/--
info: 'TopComb.iso_comp_comp_iso_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iso_comp_comp_iso_eq_zero_iff

/--
info: 'TopComb.decreasingFiltration_page_d_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decreasingFiltration_page_d_eq_zero_iff

/-! ### `RestrictionTower` -/

/--
info: 'TopComb.mem_subobjectSubmodule_kernelSubobject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subobjectSubmodule_kernelSubobject

/--
info: 'TopComb.RestrictionTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower

/--
info: 'TopComb.RestrictionTower.trans_res_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.trans_res_apply

/--
info: 'TopComb.RestrictionTower.res_eq_zero_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.res_eq_zero_of_le

/--
info: 'TopComb.RestrictionTower.res_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.res_d

/--
info: 'TopComb.RestrictionTower.filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.filtration

/--
info: 'TopComb.RestrictionTower.toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.toExtend

/--
info: 'TopComb.RestrictionTower.extendMap_toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.extendMap_toExtend

/--
info: 'TopComb.RestrictionTower.d_toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.d_toExtend

/--
info: 'TopComb.RestrictionTower.toExtend_mem_filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.toExtend_mem_filtration

/--
info: 'TopComb.RestrictionTower.antitone_filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.antitone_filtration

/--
info: 'TopComb.RestrictionTower.spectralSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.spectralSequence

/--
info: 'TopComb.RestrictionTower.ColumnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.ColumnDegenerates

/--
info: 'TopComb.RestrictionTower.Degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Degenerates

/--
info: 'TopComb.RestrictionTower.Degenerates.column' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Degenerates.column

/--
info: 'TopComb.RestrictionTower.page_d_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.page_d_eq_zero_iff

/--
info: 'TopComb.RestrictionTower.columnDegenerates_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.columnDegenerates_iff

/--
info: 'TopComb.RestrictionTower.exists_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_cocycle

/--
info: 'TopComb.RestrictionTower.exists_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_cycles

/--
info: 'TopComb.RestrictionTower.d_iCycles_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.d_iCycles_apply

/--
info: 'TopComb.RestrictionTower.exists_d_of_homologyπ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_d_of_homologyπ_eq

/--
info: 'TopComb.RestrictionTower.homologyMap_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.homologyMap_homologyπ

/--
info: 'TopComb.RestrictionTower.iCycles_cyclesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.iCycles_cyclesMap

/--
info: 'TopComb.RestrictionTower.homologyMap_res_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.homologyMap_res_trans

/--
info: 'TopComb.RestrictionTower.degenerates_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.degenerates_of_lifts

/--
info: 'TopComb.RestrictionTower.exists_lift_of_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_lift_of_degenerates

/-! ### `PairTower` -/

/--
info: 'TopComb.chainRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainRetraction

/--
info: 'TopComb.ι_chainRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ι_chainRetraction

/--
info: 'TopComb.surjective_singularCochainComplexMap_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_singularCochainComplexMap_f

/--
info: 'TopComb.overPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.overPair

/--
info: 'TopComb.overPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.overPairMap

/--
info: 'TopComb.overPairMap_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.overPairMap_fst_apply

/--
info: 'TopComb.overPairMap_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.overPairMap_refl

/--
info: 'TopComb.overPairMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.overPairMap_comp

/--
info: 'TopComb.isEmbedding_fst_restrictPreimagePairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_fst_restrictPreimagePairMap

/--
info: 'TopComb.isZero_singularCochainComplex_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularCochainComplex_of_isEmpty

/--
info: 'TopComb.preimageTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimageTower

/--
info: 'TopComb.isZero_preimageTower_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_preimageTower_obj

/--
info: 'TopComb.exists_singularCohomology_of_forall_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomology_of_forall_stage

/-! ### `LocalProductTower` -/

/--
info: 'TopComb.PairChart.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.restrict

/--
info: 'TopComb.PairChart.restrict_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.restrict_fiber

/--
info: 'TopComb.bijective_lerayHirschRestrict_of_localProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_lerayHirschRestrict_of_localProduct

/--
info: 'TopComb.degenerates_preimageTower_of_localProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degenerates_preimageTower_of_localProduct

/--
info: 'TopComb.skeletonStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletonStage

/--
info: 'TopComb.monotone_skeletonStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotone_skeletonStage

/--
info: 'TopComb.skeletonStage_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletonStage_eq_empty

/--
info: 'TopComb.isZero_singularCohomology_skeletonStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularCohomology_skeletonStage

/--
info: 'TopComb.exists_extension_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_skeleton

/-! ### `OneSkeleton` -/

/--
info: 'TopComb.smulPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPairMap

/--
info: 'TopComb.smulPairMap_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPairMap_fst_apply

/--
info: 'TopComb.IsInvariantClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantClass

/--
info: 'TopComb.singularCohomologyMap_eq_of_isInvariantClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_eq_of_isInvariantClass

/--
info: 'TopComb.exists_glue_overPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_overPair

/--
info: 'TopComb.Label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label

/--
info: 'TopComb.quotientOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientOver

/--
info: 'TopComb.isQuotientMap_quotientOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_quotientOver

/--
info: 'TopComb.exists_smul_of_quotientOver_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_of_quotientOver_eq

/--
info: 'TopComb.Label.coverMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.coverMap

/--
info: 'TopComb.Label.coverMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.coverMap_eq

/--
info: 'TopComb.Label.fiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.fiberMap

/--
info: 'TopComb.Label.fiberMap_quotientOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.fiberMap_quotientOver

/--
info: 'TopComb.borelProjHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelProjHom

/--
info: 'TopComb.borelRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelRange

/--
info: 'TopComb.quotientOver_mem_borelRange_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientOver_mem_borelRange_iff

/--
info: 'TopComb.Label.pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.pairMap

/--
info: 'TopComb.Label.singularCohomologyMap_pairMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Label.singularCohomologyMap_pairMap_eq

/--
info: 'TopComb.coord_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coord_nonneg

/--
info: 'TopComb.sum_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_coord

/--
info: 'TopComb.coord_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coord_pos_iff

/--
info: 'TopComb.continuous_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coord

/--
info: 'TopComb.eq_of_half_lt_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_half_lt_coord

/--
info: 'TopComb.support_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_nonempty

/--
info: 'TopComb.eq_of_mem_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_mem_support

/--
info: 'TopComb.exists_smul_eq_of_classifyingSpaceProj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_classifyingSpaceProj_eq

/--
info: 'TopComb.support_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_smul

/--
info: 'TopComb.card_support_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_support_smul

/--
info: 'TopComb.classifyingSpaceProj_mem_skeletonStage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classifyingSpaceProj_mem_skeletonStage_iff

/--
info: 'TopComb.edgeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeSet

/--
info: 'TopComb.starSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starSet

/--
info: 'TopComb.proj_mem_edgeSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_mem_edgeSet_iff

/--
info: 'TopComb.proj_mem_starSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_mem_starSet_iff

/--
info: 'TopComb.starSet_union_edgeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starSet_union_edgeSet

/--
info: 'TopComb.isOpen_preimage_oneSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_preimage_oneSkeleton

/--
info: 'TopComb.isOpen_starSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_starSet

/--
info: 'TopComb.eventually_support_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_support_subset

/--
info: 'TopComb.isOpen_edgeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_edgeSet

/--
info: 'TopComb.halfLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfLabel

/--
info: 'TopComb.halfLabel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfLabel_eq

/--
info: 'TopComb.starLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starLabel

/--
info: 'TopComb.minLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.minLabel

/--
info: 'TopComb.minLabel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.minLabel_eq

/--
info: 'TopComb.edgeLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeLabel

/--
info: 'TopComb.fiberOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOver

/--
info: 'TopComb.fiberOver_overPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOver_overPairMap

/--
info: 'TopComb.borelRangeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelRangeIso

/--
info: 'TopComb.fiberOver_restrictPreimagePairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOver_restrictPreimagePairMap

/--
info: 'TopComb.fiberOver_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOver_pairMap

/--
info: 'TopComb.exists_extension_oneSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_oneSkeleton

/--
info: 'TopComb.borelTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelTower

/--
info: 'TopComb.exists_extension_of_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_degenerates

/-! ### `BorelPairs` -/

/--
info: 'TopComb.smulPairMap_borelPairFiberInclAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPairMap_borelPairFiberInclAt

/--
info: 'TopComb.isInvariantClass_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInvariantClass_fiber

/--
info: 'TopComb.degenerates_borelTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degenerates_borelTower

/--
info: 'TopComb.surjective_fiber_of_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiber_of_columnDegenerates

/--
info: 'TopComb.surjective_fiber_iff_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiber_iff_columnDegenerates

/--
info: 'TopComb.surjective_fiber_iff_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiber_iff_degenerates

/--
info: 'TopComb.pairPullbackModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPullbackModule

/--
info: 'TopComb.familyPairLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyPairLerayHirsch

/--
info: 'TopComb.familyPairLerayHirsch_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyPairLerayHirsch_single

/--
info: 'TopComb.pairSingularCup_rightUnitor_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSingularCup_rightUnitor_eq

/--
info: 'TopComb.pairLerayHirsch_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairLerayHirsch_single

/--
info: 'TopComb.familyPairLerayHirsch_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyPairLerayHirsch_apply

/--
info: 'TopComb.bijective_familyPairLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_familyPairLerayHirsch

/--
info: 'TopComb.exists_basis_pairPullbackModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_pairPullbackModule

/--
info: 'TopComb.exists_basis_borelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_borelPair

/--
info: 'TopComb.exists_basis_borelPair_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_borelPair_of_surjective

/-! ### `TrivialPairs` -/

/--
info: 'TopComb.InvolutionPairs.borelMapR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.borelMapR

/--
info: 'TopComb.InvolutionPairs.fromFiber_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fromFiber_map

/--
info: 'TopComb.InvolutionPairs.contract_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.contract_map

/--
info: 'TopComb.InvolutionPairs.evenPart_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evenPart_map

/--
info: 'TopComb.InvolutionPairs.squareTotal_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.squareTotal_map

/--
info: 'TopComb.InvolutionPairs.BorelRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.BorelRel

/--
info: 'TopComb.InvolutionPairs.OrdinaryRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.OrdinaryRel

/--
info: 'TopComb.InvolutionPairs.toBorelDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toBorelDouble

/--
info: 'TopComb.InvolutionPairs.toOrdinaryDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toOrdinaryDouble

/--
info: 'TopComb.InvolutionPairs.fromOrdinaryDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fromOrdinaryDouble

/--
info: 'TopComb.InvolutionPairs.toOrdinaryDouble_fromOrdinaryDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toOrdinaryDouble_fromOrdinaryDouble

/--
info: 'TopComb.InvolutionPairs.bottom_toBorelDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.bottom_toBorelDouble

/--
info: 'TopComb.InvolutionPairs.exists_toBorelDouble_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.exists_toBorelDouble_eq

/--
info: 'TopComb.InvolutionPairs.pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.pairAction

/--
info: 'TopComb.InvolutionPairs.toBorelDouble_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toBorelDouble_cup

/--
info: 'TopComb.InvolutionPairs.toBorelDouble_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toBorelDouble_pairAction

/--
info: 'TopComb.InvolutionPairs.evenPartPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evenPartPair

/--
info: 'TopComb.InvolutionPairs.toOrdinaryDouble_evenPartPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toOrdinaryDouble_evenPartPair

/--
info: 'TopComb.InvolutionPairs.squarePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.squarePair

/--
info: 'TopComb.InvolutionPairs.toOrdinaryDouble_squarePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toOrdinaryDouble_squarePair

/--
info: 'TopComb.InvolutionPairs.squarePair_squarePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.squarePair_squarePair

/--
info: 'TopComb.InvolutionPairs.evalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evalPair

/--
info: 'TopComb.InvolutionPairs.evalPair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evalPair_eq

/--
info: 'TopComb.InvolutionPairs.toOrdinaryDouble_evalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toOrdinaryDouble_evalPair

/--
info: 'TopComb.InvolutionPairs.evenPartPair_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evenPartPair_pairAction

/--
info: 'TopComb.InvolutionPairs.evenPartPair_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evenPartPair_smul

/--
info: 'TopComb.InvolutionPairs.evenPartPair_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evenPartPair_component

/--
info: 'TopComb.InvolutionPairs.classT_pairAction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.classT_pairAction_eq_zero

/--
info: 'TopComb.InvolutionPairs.exists_evenPartPair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.exists_evenPartPair_eq

/--
info: 'TopComb.InvolutionPairs.ordinaryCup_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.ordinaryCup_eq_mul

/--
info: 'TopComb.InvolutionPairs.evalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evalSpace

/--
info: 'TopComb.InvolutionPairs.evalPair_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.evalPair_cup

/--
info: 'TopComb.InvolutionPairs.forget_evalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.forget_evalPair

/-! ### `FixedPairs` -/

/--
info: 'TopComb.InvolutionPairs.pairAction_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.pairAction_mul

/--
info: 'TopComb.InvolutionPairs.TotalPairR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.TotalPairR

/--
info: 'TopComb.InvolutionPairs.pairRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.pairRelations

/--
info: 'TopComb.InvolutionPairs.SpecialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.SpecialPair

/--
info: 'TopComb.InvolutionPairs.specialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.specialPair

/--
info: 'TopComb.InvolutionPairs.specialPair_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.specialPair_pairAction

/--
info: 'TopComb.InvolutionPairs.specialPair_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.specialPair_powers

/--
info: 'TopComb.InvolutionPairs.specialPair_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.specialPair_classT

/--
info: 'TopComb.InvolutionPairs.liftSpecialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.liftSpecialPair

/--
info: 'TopComb.InvolutionPairs.liftSpecialPair_specialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.liftSpecialPair_specialPair

/--
info: 'TopComb.InvolutionPairs.exists_specialPair_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.exists_specialPair_add

/--
info: 'TopComb.InvolutionPairs.exists_specialPair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.exists_specialPair_eq

/--
info: 'TopComb.InvolutionPairs.fixedPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPairIncl

/--
info: 'TopComb.InvolutionPairs.resPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.resPair

/--
info: 'TopComb.InvolutionPairs.resPair_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.resPair_cup

/--
info: 'TopComb.InvolutionPairs.resPair_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.resPair_pairAction

/--
info: 'TopComb.InvolutionPairs.fixedPartPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPartPair

/--
info: 'TopComb.InvolutionPairs.fixedPartPair_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPartPair_apply

/--
info: 'TopComb.InvolutionPairs.toFixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toFixedPair

/--
info: 'TopComb.InvolutionPairs.toFixedPair_specialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toFixedPair_specialPair

/--
info: 'TopComb.InvolutionPairs.toFixedPair_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.toFixedPair_component

/--
info: 'TopComb.InvolutionPairs.specialPair_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.specialPair_eq_zero

/--
info: 'TopComb.InvolutionPairs.fixedPartPair_eq_zero_of_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPartPair_eq_zero_of_add

/--
info: 'TopComb.InvolutionPairs.injective_toFixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.injective_toFixedPair

/--
info: 'TopComb.InvolutionPairs.surjective_toFixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.surjective_toFixedPair

/--
info: 'TopComb.InvolutionPairs.fixedPairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPairEquiv

/--
info: 'TopComb.InvolutionPairs.fixedPairEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPairEval

/--
info: 'TopComb.InvolutionPairs.fixedPairEval_specialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPairEval_specialPair

/--
info: 'TopComb.InvolutionPairs.bijective_fixedPairEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.bijective_fixedPairEval

/--
info: 'TopComb.InvolutionPairs.fixedPairEval_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.fixedPairEval_cup

/--
info: 'TopComb.InvolutionPairs.forget_fixedPairEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.forget_fixedPairEval

/--
info: 'TopComb.InvolutionPairs.isBorelLocalIso_comp_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.isBorelLocalIso_comp_equiv

/--
info: 'TopComb.InvolutionPairs.relative_fixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.relative_fixedPair

/--
info: 'TopComb.InvolutionPairs.relative_of_taut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.relative_of_taut

/--
info: 'TopComb.InvolutionPairs.relative_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.relative_complex

/-! ### `Subcomplexes` -/

/--
info: 'TopComb.RelGCWComplex.isGCofibration_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isGCofibration_subtype

/--
info: 'TopComb.isGCofibration_fixed_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_fixed_subcomplex

/--
info: 'TopComb.InvolutionPairs.relative_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionPairs.relative_subcomplex

/-! ### `FixedSpheres` -/

/--
info: 'TopComb.BorelEuler.cyclicOp_eq_zero_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.cyclicOp_eq_zero_of_trivial

/--
info: 'TopComb.BorelEuler.eq_zero_of_transgresses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.eq_zero_of_transgresses

/--
info: 'TopComb.BorelEuler.transgression_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgression_eq_zero

/--
info: 'TopComb.BorelEuler.fiberRestriction_surjective_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.fiberRestriction_surjective_of_nonempty

/--
info: 'TopComb.BorelEuler.exists_isSphere_of_bettiSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.exists_isSphere_of_bettiSum

/--
info: 'TopComb.BorelEuler.isEmpty_or_sphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.isEmpty_or_sphereAction

/--
info: 'TopComb.BorelEuler.IsSphere.ordinaryGrade_one_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.ordinaryGrade_one_eq_zero_iff

/--
info: 'TopComb.BorelEuler.SphereAction.even_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.SphereAction.even_sub

/-! ### `Complexes` -/

/--
info: 'TopComb.BorelEuler.exists_class_two_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.exists_class_two_ne_zero

/--
info: 'TopComb.BorelEuler.IsSphere.subsingleton_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.subsingleton_reduced

/--
info: 'TopComb.BorelEuler.IsSphere.eq_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.eq_of_ne_zero

/--
info: 'TopComb.BorelEuler.nonempty_of_reduced_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.nonempty_of_reduced_ne_zero

/--
info: 'TopComb.BorelEuler.t2Space_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.t2Space_of_complex

/--
info: 'TopComb.BorelEuler.taut_and_finiteType_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.taut_and_finiteType_complex

/--
info: 'TopComb.BorelEuler.finiteType_complex_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.finiteType_complex_of_isEmpty

/--
info: 'TopComb.BorelEuler.isEmpty_or_sphereAction_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.isEmpty_or_sphereAction_complex

/--
info: 'TopComb.BorelEuler.sphereAction_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.sphereAction_complex

/-! ### `FreeParity` -/

/--
info: 'TopComb.BorelEuler.sum_range_X_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.sum_range_X_pow

/--
info: 'TopComb.BorelEuler.pullC_shift_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.pullC_shift_pow

/--
info: 'TopComb.BorelEuler.cyclicOp_false_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.cyclicOp_false_eq_pow

/--
info: 'TopComb.BorelEuler.shiftOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.shiftOp

/--
info: 'TopComb.BorelEuler.cyclicOp_true_shiftOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.cyclicOp_true_shiftOp

/--
info: 'TopComb.BorelEuler.shiftOp_cyclicOp_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.shiftOp_cyclicOp_true

/--
info: 'TopComb.BorelEuler.dC_shiftOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.dC_shiftOp

/--
info: 'TopComb.BorelEuler.transgresses_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.transgresses_shift

/--
info: 'TopComb.BorelEuler.totalProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.totalProj

/--
info: 'TopComb.BorelEuler.bijective_totalProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.bijective_totalProj

/--
info: 'TopComb.BorelEuler.IsSphere.odd_of_finiteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.IsSphere.odd_of_finiteType

/--
info: 'TopComb.BorelEuler.odd_of_isEmpty_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelEuler.odd_of_isEmpty_complex

/-! ### `RetractCovers` -/

/--
info: 'TopComb.BorelCyclicDegrees.classOfCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.classOfCocycle

/--
info: 'TopComb.BorelCyclicDegrees.iCycles_ofCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.iCycles_ofCocycle

/--
info: 'TopComb.BorelCyclicDegrees.coverPull_classOfCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.coverPull_classOfCocycle

/--
info: 'TopComb.BorelCyclicDegrees.classOfCocycle_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.classOfCocycle_eq_zero

/--
info: 'TopComb.BorelCyclicDegrees.classFamily_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.classFamily_eq

/--
info: 'TopComb.BorelCyclicDegrees.retractKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.retractKernel

/--
info: 'TopComb.BorelCyclicDegrees.retractProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.retractProj

/--
info: 'TopComb.BorelCyclicDegrees.retractProj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.retractProj_apply

/--
info: 'TopComb.BorelCyclicDegrees.dC_retractProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dC_retractProj

/--
info: 'TopComb.BorelCyclicDegrees.retractProj_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.retractProj_of_eq_zero

/--
info: 'TopComb.BorelCyclicDegrees.pbC_retractProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.pbC_retractProj

/--
info: 'TopComb.BorelCyclicDegrees.sub_coverPull_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.sub_coverPull_mem

/--
info: 'TopComb.BorelCyclicDegrees.exists_retractKernel_coverPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.exists_retractKernel_coverPull

/--
info: 'TopComb.BorelCyclicDegrees.dimension_retract_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_retract_kernel

/--
info: 'TopComb.BorelCyclicDegrees.dimension_retract_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_retract_cover

/-! ### `PairBetti` -/

/--
info: 'TopComb.RelativeDouble.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.collapse

/--
info: 'TopComb.RelativeDouble.collapse_comp_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.collapse_comp_collapse

/--
info: 'TopComb.RelativeDouble.mem_retractKernel_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mem_retractKernel_collapse

/--
info: 'TopComb.RelativeDouble.retractKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.retractKernelEquiv

/--
info: 'TopComb.RelativeDouble.retractKernelEquiv_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.retractKernelEquiv_coe

/--
info: 'TopComb.BorelCyclicDegrees.collapseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.collapseMap

/--
info: 'TopComb.BorelCyclicDegrees.totalCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.totalCollapse

/--
info: 'TopComb.BorelCyclicDegrees.totalSnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.totalSnd

/--
info: 'TopComb.BorelCyclicDegrees.bijective_totalSnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.bijective_totalSnd

/--
info: 'TopComb.BorelCyclicDegrees.totalKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.totalKernelEquiv

/--
info: 'TopComb.BorelCyclicDegrees.totalKernelEquiv_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.totalKernelEquiv_coe

/--
info: 'TopComb.BorelCyclicDegrees.fiberKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.fiberKernelEquiv

/--
info: 'TopComb.BorelCyclicDegrees.totalCollapse_quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.totalCollapse_quotientMap

/--
info: 'TopComb.BorelCyclicDegrees.toDegree_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.toDegree_fiber

/--
info: 'TopComb.BorelCyclicDegrees.dimension_borelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.dimension_borelPair

/-! ### `GradedDimensions` -/

/--
info: 'TopComb.GradedDimensions.exists_component_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedDimensions.exists_component_eq_zero

/--
info: 'TopComb.GradedDimensions.exists_subsingleton_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedDimensions.exists_subsingleton_of_finite

/--
info: 'TopComb.GradedDimensions.bijective_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedDimensions.bijective_components

/--
info: 'TopComb.GradedDimensions.finite_and_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedDimensions.finite_and_finrank_eq

/--
info: 'TopComb.GradedDimensions.finite_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedDimensions.finite_component

/-! ### `FixedPairs` -/

/--
info: 'TopComb.CyclicPairs.degreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.degreePart

/--
info: 'TopComb.CyclicPairs.finrank_degreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_degreePart

/--
info: 'TopComb.CyclicPairs.classAction_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.classAction_of

/--
info: 'TopComb.CyclicPairs.pow_classAction_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pow_classAction_mem

/--
info: 'TopComb.CyclicPairs.cohomologyOf_mul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.cohomologyOf_mul_apply

/--
info: 'TopComb.CyclicPairs.finrank_borelPair_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_borelPair_of_surjective

/--
info: 'TopComb.CyclicPairs.injective_classAction_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.injective_classAction_of_surjective

/--
info: 'TopComb.CyclicPairs.injective_pow_classAction_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.injective_pow_classAction_of_surjective

/--
info: 'TopComb.CyclicPairs.pairCohomology_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairCohomology_map_apply

/--
info: 'TopComb.CyclicPairs.exists_pow_mem_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.exists_pow_mem_restriction

/--
info: 'TopComb.CyclicPairs.surjective_fiber_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.surjective_fiber_of_trivial

/--
info: 'TopComb.CyclicPairs.sum_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.sum_finrank_eq

/--
info: 'TopComb.CyclicPairs.finrank_borelPair_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_borelPair_le

/--
info: 'TopComb.CyclicPairs.surjective_iff_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.surjective_iff_stable

/--
info: 'TopComb.CyclicPairs.finite_fixedTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finite_fixedTotal

/--
info: 'TopComb.CyclicPairs.exists_finrank_fixedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.exists_finrank_fixedPart

/--
info: 'TopComb.CyclicPairs.exists_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.exists_finrank_le

/--
info: 'TopComb.CyclicPairs.finrank_fixedTotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_fixedTotal_le

/--
info: 'TopComb.CyclicPairs.finrank_eq_iff_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_eq_iff_surjective

/--
info: 'TopComb.CyclicPairs.finrank_eq_iff_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.finrank_eq_iff_degenerates
