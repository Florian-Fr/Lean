module

import TopComb.TransformationGroups.BrieskornPages.SectorRoot
import TopComb.TransformationGroups.BrieskornPages.WeightedCone
import TopComb.TransformationGroups.BrieskornPages.ConeCohomology
import TopComb.TransformationGroups.BrieskornPages.BrieskornCone
import TopComb.TransformationGroups.BrieskornPages.CyclotomicAction
import TopComb.TransformationGroups.BrieskornPages.NormRelation
import TopComb.TransformationGroups.BrieskornPages.NeighbourhoodDeformation
import TopComb.TransformationGroups.BrieskornPages.StarProduct
import TopComb.TransformationGroups.BrieskornPages.RotatingPhase
import TopComb.TransformationGroups.BrieskornPages.BrieskornCoordinates
import TopComb.TransformationGroups.BrieskornPages.BrieskornPage
import TopComb.TransformationGroups.BrieskornPages.JoinModel
import TopComb.TransformationGroups.BrieskornPages.ShearCoordinates
import TopComb.TransformationGroups.BrieskornPages.ComplementaryArcs
import TopComb.TransformationGroups.BrieskornPages.BrieskornLinking

/-!
# Axiom audit: the pages of the Brieskorn manifolds

Every result of `TopComb/TransformationGroups/BrieskornPages/` depends only on the three standard
axioms.
-/

/-! ## `SectorRoot` -/

#check TopComb.isClosed_closedSector

/-- info: 'TopComb.isClosed_closedSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_closedSector

#check TopComb.inv_re_pos

/-- info: 'TopComb.inv_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_re_pos

#check TopComb.continuousOn_upperRoot

/-- info: 'TopComb.continuousOn_upperRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_upperRoot

#check TopComb.continuousOn_lowerRoot

/-- info: 'TopComb.continuousOn_lowerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_lowerRoot

#check TopComb.polar_cpow_inv

/-- info: 'TopComb.polar_cpow_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polar_cpow_inv

#check TopComb.upperRoot_polar

/-- info: 'TopComb.upperRoot_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperRoot_polar

#check TopComb.lowerRoot_polar

/-- info: 'TopComb.lowerRoot_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerRoot_polar

#check TopComb.exists_polar_of_im_nonneg

/-- info: 'TopComb.exists_polar_of_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_polar_of_im_nonneg

#check TopComb.exists_polar_of_im_nonpos

/-- info: 'TopComb.exists_polar_of_im_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_polar_of_im_nonpos

#check TopComb.rpow_inv_mul_exp_pow

/-- info: 'TopComb.rpow_inv_mul_exp_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rpow_inv_mul_exp_pow

#check TopComb.arg_polar_le

/-- info: 'TopComb.arg_polar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arg_polar_le

#check TopComb.sectorRoot_spec

/-- info: 'TopComb.sectorRoot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorRoot_spec

#check TopComb.upperRoot_eq_lowerRoot

/-- info: 'TopComb.upperRoot_eq_lowerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperRoot_eq_lowerRoot

#check TopComb.continuous_sectorRoot

/-- info: 'TopComb.continuous_sectorRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectorRoot

#check TopComb.sectorRoot_one

/-- info: 'TopComb.sectorRoot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectorRoot_one

#check TopComb.arg_eq_zero_of_mem

/-- info: 'TopComb.arg_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arg_eq_zero_of_mem

#check TopComb.closedSector_pow

/-- info: 'TopComb.closedSector_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedSector_pow

/-! ## `WeightedCone` -/

#check TopComb.WeightedCone.f_o

/-- info: 'TopComb.WeightedCone.f_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.f_o

#check TopComb.WeightedCone.addPow_f

/-- info: 'TopComb.WeightedCone.addPow_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.addPow_f

#check TopComb.WeightedCone.mem_posSet_addPow

/-- info: 'TopComb.WeightedCone.mem_posSet_addPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.mem_posSet_addPow

#check TopComb.WeightedCone.isClosed_over

/-- info: 'TopComb.WeightedCone.isClosed_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isClosed_over

#check TopComb.WeightedCone.scale_mem_posSet

/-- info: 'TopComb.WeightedCone.scale_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.scale_mem_posSet

#check TopComb.WeightedCone.isClosed_rotSector

/-- info: 'TopComb.WeightedCone.isClosed_rotSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isClosed_rotSector

#check TopComb.WeightedCone.contractibleSpace_over

/-- info: 'TopComb.WeightedCone.contractibleSpace_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.contractibleSpace_over

#check TopComb.WeightedCone.fst_mem_posSet

/-- info: 'TopComb.WeightedCone.fst_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.fst_mem_posSet

/-! ## `ConeCohomology` -/

#check TopComb.Cech.subsingleton_cohomology_singleton_of_contractibleSpace

/-- info: 'TopComb.Cech.subsingleton_cohomology_singleton_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_singleton_of_contractibleSpace

#check TopComb.IsConcentratedOn.subsingleton

/-- info: 'TopComb.IsConcentratedOn.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedOn.subsingleton

#check TopComb.isConcentratedOn_of_subsingleton

/-- info: 'TopComb.isConcentratedOn_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConcentratedOn_of_subsingleton

#check TopComb.IsConcentratedOn.union

/-- info: 'TopComb.IsConcentratedOn.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedOn.union

#check TopComb.IsConcentratedOn.isConcentrated

/-- info: 'TopComb.IsConcentratedOn.isConcentrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedOn.isConcentrated

#check TopComb.real_mul_mem_closedSector

/-- info: 'TopComb.real_mul_mem_closedSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.real_mul_mem_closedSector

#check TopComb.zero_mem_rotSector

/-- info: 'TopComb.zero_mem_rotSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_mem_rotSector

#check TopComb.real_mul_mem_rotSector

/-- info: 'TopComb.real_mul_mem_rotSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.real_mul_mem_rotSector

#check TopComb.exists_mem_rotSector

/-- info: 'TopComb.exists_mem_rotSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_rotSector

#check TopComb.mem_closedSector_two

/-- info: 'TopComb.mem_closedSector_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closedSector_two

#check TopComb.half_norm_le_of_mem_closedSector_three

/-- info: 'TopComb.half_norm_le_of_mem_closedSector_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_norm_le_of_mem_closedSector_three

#check TopComb.pow_three_of_mem_of_mem

/-- info: 'TopComb.pow_three_of_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_three_of_mem_of_mem

#check TopComb.WeightedCone.isConcentratedOn_over

/-- info: 'TopComb.WeightedCone.isConcentratedOn_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentratedOn_over

#check TopComb.WeightedCone.isConcentratedOn_rotSector

/-- info: 'TopComb.WeightedCone.isConcentratedOn_rotSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentratedOn_rotSector

#check TopComb.WeightedCone.isConcentrated_addPow_two

/-- info: 'TopComb.WeightedCone.isConcentrated_addPow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_addPow_two

#check TopComb.WeightedCone.isConcentrated_addPow_three

/-- info: 'TopComb.WeightedCone.isConcentrated_addPow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_addPow_three

/-! ## `BrieskornCone` -/

#check TopComb.IsConcentrated.of_homeomorph

/-- info: 'TopComb.IsConcentrated.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentrated.of_homeomorph

#check TopComb.finite_and_finrank_of_rankENat

/-- info: 'TopComb.finite_and_finrank_of_rankENat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_and_finrank_of_rankENat

#check TopComb.rankENat_cohomology_of_contractibleSpace

/-- info: 'TopComb.rankENat_cohomology_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankENat_cohomology_of_contractibleSpace

#check TopComb.WeightedCone.isClosed_ray

/-- info: 'TopComb.WeightedCone.isClosed_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isClosed_ray

#check TopComb.WeightedCone.mul_eq_norm_of_mem_ray

/-- info: 'TopComb.WeightedCone.mul_eq_norm_of_mem_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.mul_eq_norm_of_mem_ray

#check TopComb.WeightedCone.real_mul_mem_posSet_power

/-- info: 'TopComb.WeightedCone.real_mul_mem_posSet_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.real_mul_mem_posSet_power

#check TopComb.WeightedCone.contractibleSpace_ray

/-- info: 'TopComb.WeightedCone.contractibleSpace_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.contractibleSpace_ray

#check TopComb.WeightedCone.isConcentrated_power

/-- info: 'TopComb.WeightedCone.isConcentrated_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_power

#check TopComb.WeightedCone.brieskorn_f

/-- info: 'TopComb.WeightedCone.brieskorn_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.brieskorn_f

#check TopComb.WeightedCone.isConcentrated_brieskorn_unique

/-- info: 'TopComb.WeightedCone.isConcentrated_brieskorn_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_brieskorn_unique

#check TopComb.WeightedCone.isConcentrated_brieskorn_two

/-- info: 'TopComb.WeightedCone.isConcentrated_brieskorn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_brieskorn_two

#check TopComb.WeightedCone.isConcentrated_brieskorn_three

/-- info: 'TopComb.WeightedCone.isConcentrated_brieskorn_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_brieskorn_three

#check TopComb.WeightedCone.isConcentrated_brieskorn_three_five

/-- info: 'TopComb.WeightedCone.isConcentrated_brieskorn_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_brieskorn_three_five

/-! ## `CyclotomicAction` -/

#check TopComb.eq_bot_or_eq_top_of_aeval_eq_zero

/-- info: 'TopComb.eq_bot_or_eq_top_of_aeval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_bot_or_eq_top_of_aeval_eq_zero

#check TopComb.eq_bot_or_eq_top_of_three

/-- info: 'TopComb.eq_bot_or_eq_top_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_bot_or_eq_top_of_three

#check TopComb.aeval_cyclotomic_fifteen

/-- info: 'TopComb.aeval_cyclotomic_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aeval_cyclotomic_fifteen

#check TopComb.eq_bot_or_eq_top_of_three_five

/-- info: 'TopComb.eq_bot_or_eq_top_of_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_bot_or_eq_top_of_three_five

/-! ## `NormRelation` -/

#check TopComb.WeightedCone.contractibleSpace_addPow_one

/-- info: 'TopComb.WeightedCone.contractibleSpace_addPow_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.contractibleSpace_addPow_one

#check TopComb.WeightedCone.mul_mem_posSet

/-- info: 'TopComb.WeightedCone.mul_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.mul_mem_posSet

#check TopComb.WeightedCone.coe_pow_eq_one

/-- info: 'TopComb.WeightedCone.coe_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.coe_pow_eq_one

#check TopComb.WeightedCone.rootAction_continuousConstSMul

/-- info: 'TopComb.WeightedCone.rootAction_continuousConstSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.rootAction_continuousConstSMul

#check TopComb.WeightedCone.powMap_mem_iff

/-- info: 'TopComb.WeightedCone.powMap_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.powMap_mem_iff

#check TopComb.WeightedCone.isProperMap_powMap

/-- info: 'TopComb.WeightedCone.isProperMap_powMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isProperMap_powMap

#check TopComb.WeightedCone.isQuotientMap_powPosSet

/-- info: 'TopComb.WeightedCone.isQuotientMap_powPosSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isQuotientMap_powPosSet

#check TopComb.WeightedCone.rootEnd_pow

/-- info: 'TopComb.WeightedCone.rootEnd_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.rootEnd_pow

#check TopComb.WeightedCone.sum_rootMap_pow_eq_zero

/-- info: 'TopComb.WeightedCone.sum_rootMap_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.sum_rootMap_pow_eq_zero

/-! ## `NeighbourhoodDeformation` -/

#check TopComb.Cech.subsingleton_cohomology_of_deformations

/-- info: 'TopComb.Cech.subsingleton_cohomology_of_deformations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_deformations

#check TopComb.Cech.bijective_cohomologyRestriction_of_deformations

/-- info: 'TopComb.Cech.bijective_cohomologyRestriction_of_deformations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyRestriction_of_deformations

#check TopComb.Cech.bijective_subsetRestrict_of_deformations

/-- info: 'TopComb.Cech.bijective_subsetRestrict_of_deformations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_subsetRestrict_of_deformations

/-! ## `StarProduct` -/

#check TopComb.Cech.subsetMap_subsetRestrict

/-- info: 'TopComb.Cech.subsetMap_subsetRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetMap_subsetRestrict

#check TopComb.Cech.unionConnecting_map

/-- info: 'TopComb.Cech.unionConnecting_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionConnecting_map

#check TopComb.Cech.starProduct_apply

/-- info: 'TopComb.Cech.starProduct_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.starProduct_apply

#check TopComb.Cech.starProduct_map

/-- info: 'TopComb.Cech.starProduct_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.starProduct_map

#check TopComb.Cech.starProduct_restrict

/-- info: 'TopComb.Cech.starProduct_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.starProduct_restrict

/-! ## `RotatingPhase` -/

#check TopComb.RotatingPhase.sector_mono

/-- info: 'TopComb.RotatingPhase.sector_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_mono

#check TopComb.RotatingPhase.mem_sector_of_eq_zero

/-- info: 'TopComb.RotatingPhase.mem_sector_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.mem_sector_of_eq_zero

#check TopComb.RotatingPhase.mem_sector_iff

/-- info: 'TopComb.RotatingPhase.mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.mem_sector_iff

#check TopComb.RotatingPhase.exp_add_two_pi

/-- info: 'TopComb.RotatingPhase.exp_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.exp_add_two_pi

#check TopComb.RotatingPhase.sector_singleton_add_two_pi

/-- info: 'TopComb.RotatingPhase.sector_singleton_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_singleton_add_two_pi

#check TopComb.RotatingPhase.sector_Icc_add_two_pi

/-- info: 'TopComb.RotatingPhase.sector_Icc_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_Icc_add_two_pi

#check TopComb.RotatingPhase.sector_union

/-- info: 'TopComb.RotatingPhase.sector_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_union

#check TopComb.RotatingPhase.sector_union_eq_univ

/-- info: 'TopComb.RotatingPhase.sector_union_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_union_eq_univ

#check TopComb.RotatingPhase.isClosed_sector

/-- info: 'TopComb.RotatingPhase.isClosed_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.isClosed_sector

#check TopComb.RotatingPhase.g_exp_smul

/-- info: 'TopComb.RotatingPhase.g_exp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.g_exp_smul

#check TopComb.RotatingPhase.mapsTo_rot

/-- info: 'TopComb.RotatingPhase.mapsTo_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.mapsTo_rot

#check TopComb.RotatingPhase.mapsTo_rot_two_pi

/-- info: 'TopComb.RotatingPhase.mapsTo_rot_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.mapsTo_rot_two_pi

#check TopComb.RotatingPhase.subsetMap_rot_eq

/-- info: 'TopComb.RotatingPhase.subsetMap_rot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.subsetMap_rot_eq

#check TopComb.RotatingPhase.rotMap_restrict

/-- info: 'TopComb.RotatingPhase.rotMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.rotMap_restrict

#check TopComb.RotatingPhase.arg_mul_exp_neg

/-- info: 'TopComb.RotatingPhase.arg_mul_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.arg_mul_exp_neg

#check TopComb.RotatingPhase.turn_eq

/-- info: 'TopComb.RotatingPhase.turn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.turn_eq

#check TopComb.RotatingPhase.abs_sub_middle_lt

/-- info: 'TopComb.RotatingPhase.abs_sub_middle_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.abs_sub_middle_lt

#check TopComb.RotatingPhase.continuous_turn

/-- info: 'TopComb.RotatingPhase.continuous_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.continuous_turn

#check TopComb.RotatingPhase.hasNeighbourhoodDeformations_page

/-- info: 'TopComb.RotatingPhase.hasNeighbourhoodDeformations_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.hasNeighbourhoodDeformations_page

#check TopComb.RotatingPhase.bijective_restrict_page

/-- info: 'TopComb.RotatingPhase.bijective_restrict_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.bijective_restrict_page

#check TopComb.RotatingPhase.bijective_restrict_arc

/-- info: 'TopComb.RotatingPhase.bijective_restrict_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.bijective_restrict_arc

#check TopComb.RotatingPhase.starProduct_rot

/-- info: 'TopComb.RotatingPhase.starProduct_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.starProduct_rot

/-! ## `BrieskornCoordinates` -/

#check TopComb.IsConcentrated.finite_and_finrank

/-- info: 'TopComb.IsConcentrated.finite_and_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentrated.finite_and_finrank

#check TopComb.WeightedCone.diag_mem_posSet

/-- info: 'TopComb.WeightedCone.diag_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.diag_mem_posSet

#check TopComb.WeightedCone.diagEnd_mul

/-- info: 'TopComb.WeightedCone.diagEnd_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.diagEnd_mul

#check TopComb.WeightedCone.diagEnd_commute

/-- info: 'TopComb.WeightedCone.diagEnd_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.diagEnd_commute

#check TopComb.WeightedCone.single_pow

/-- info: 'TopComb.WeightedCone.single_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.single_pow

#check TopComb.WeightedCone.sum_diagEnd_pow_eq_zero

/-- info: 'TopComb.WeightedCone.sum_diagEnd_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.sum_diagEnd_pow_eq_zero

#check TopComb.WeightedCone.diagEnd_eq_sq_mul_sq

/-- info: 'TopComb.WeightedCone.diagEnd_eq_sq_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.diagEnd_eq_sq_mul_sq

#check TopComb.WeightedCone.irreducible_three_five

/-- info: 'TopComb.WeightedCone.irreducible_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.irreducible_three_five

#check TopComb.WeightedCone.irreducible_three

/-- info: 'TopComb.WeightedCone.irreducible_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.irreducible_three

/-! ## `BrieskornPage` -/

#check TopComb.Cech.bijective_cohomologyMap_of_homotopyInverse

/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_homotopyInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_homotopyInverse

#check TopComb.Brieskorn.mem_page_iff

/-- info: 'TopComb.Brieskorn.mem_page_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mem_page_iff

#check TopComb.Brieskorn.exists_twist

/-- info: 'TopComb.Brieskorn.exists_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_twist

#check TopComb.Brieskorn.twist_pow

/-- info: 'TopComb.Brieskorn.twist_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.twist_pow

#check TopComb.Brieskorn.twist_ne_zero

/-- info: 'TopComb.Brieskorn.twist_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.twist_ne_zero

#check TopComb.Brieskorn.exp_mul_twist

/-- info: 'TopComb.Brieskorn.exp_mul_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exp_mul_twist

#check TopComb.Brieskorn.f_twistProj

/-- info: 'TopComb.Brieskorn.f_twistProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.f_twistProj

#check TopComb.Brieskorn.unproj_self

/-- info: 'TopComb.Brieskorn.unproj_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.unproj_self

#check TopComb.Brieskorn.unproj_of_ne

/-- info: 'TopComb.Brieskorn.unproj_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.unproj_of_ne

#check TopComb.Brieskorn.continuous_unproj

/-- info: 'TopComb.Brieskorn.continuous_unproj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_unproj

#check TopComb.Brieskorn.unproj_ne_zero

/-- info: 'TopComb.Brieskorn.unproj_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.unproj_ne_zero

#check TopComb.Brieskorn.sum_unproj

/-- info: 'TopComb.Brieskorn.sum_unproj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_unproj

#check TopComb.Brieskorn.pageInv_pageMap

/-- info: 'TopComb.Brieskorn.pageInv_pageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pageInv_pageMap

#check TopComb.Brieskorn.wscale_mem_posSet

/-- info: 'TopComb.Brieskorn.wscale_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.wscale_mem_posSet

#check TopComb.Brieskorn.bijective_pagePull

/-- info: 'TopComb.Brieskorn.bijective_pagePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.bijective_pagePull

#check TopComb.Brieskorn.monodromyFactor_pow

/-- info: 'TopComb.Brieskorn.monodromyFactor_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.monodromyFactor_pow

#check TopComb.Brieskorn.exp_two_pi_div_weight

/-- info: 'TopComb.Brieskorn.exp_two_pi_div_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exp_two_pi_div_weight

#check TopComb.Brieskorn.pageEquiv_rot

/-- info: 'TopComb.Brieskorn.pageEquiv_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pageEquiv_rot

#check TopComb.Brieskorn.monodromy_of_diagEnd

/-- info: 'TopComb.Brieskorn.monodromy_of_diagEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.monodromy_of_diagEnd

#check TopComb.Brieskorn.monodromyFactor_of_two

/-- info: 'TopComb.Brieskorn.monodromyFactor_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.monodromyFactor_of_two

#check TopComb.Brieskorn.card_ne

/-- info: 'TopComb.Brieskorn.card_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.card_ne

#check TopComb.Brieskorn.page_three_five

/-- info: 'TopComb.Brieskorn.page_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.page_three_five

#check TopComb.Brieskorn.page_three

/-- info: 'TopComb.Brieskorn.page_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.page_three

/-! ## `JoinModel` -/

#check TopComb.JoinModel.isClosed_P

/-- info: 'TopComb.JoinModel.isClosed_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.isClosed_P

#check TopComb.JoinModel.isClosed_Q

/-- info: 'TopComb.JoinModel.isClosed_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.isClosed_Q

#check TopComb.JoinModel.fst_ne_zero

/-- info: 'TopComb.JoinModel.fst_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.fst_ne_zero

#check TopComb.JoinModel.snd_ne_zero

/-- info: 'TopComb.JoinModel.snd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.snd_ne_zero

#check TopComb.JoinModel.union_eq_univ

/-- info: 'TopComb.JoinModel.union_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.union_eq_univ

#check TopComb.JoinModel.norm_dir

/-- info: 'TopComb.JoinModel.norm_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.norm_dir

#check TopComb.JoinModel.subsingleton_cohomology_sphere

/-- info: 'TopComb.JoinModel.subsingleton_cohomology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.subsingleton_cohomology_sphere

#check TopComb.JoinModel.subsingleton_cohomology_P

/-- info: 'TopComb.JoinModel.subsingleton_cohomology_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.subsingleton_cohomology_P

#check TopComb.JoinModel.subsingleton_cohomology_Q

/-- info: 'TopComb.JoinModel.subsingleton_cohomology_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.subsingleton_cohomology_Q

#check TopComb.JoinModel.injective_connecting

/-- info: 'TopComb.JoinModel.injective_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.injective_connecting

#check TopComb.JoinModel.exists_cross_ne_zero

/-- info: 'TopComb.JoinModel.exists_cross_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.exists_cross_ne_zero

#check TopComb.JoinModel.exists_starProduct_ne_zero

/-- info: 'TopComb.JoinModel.exists_starProduct_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.exists_starProduct_ne_zero

/-! ## `ShearCoordinates` -/

#check TopComb.ne_zero_im

/-- info: 'TopComb.ne_zero_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_zero_im

#check TopComb.hasSignShear_two

/-- info: 'TopComb.hasSignShear_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSignShear_two

#check TopComb.hasSignShear_three

/-- info: 'TopComb.hasSignShear_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSignShear_three

#check TopComb.hasSignShear_five

/-- info: 'TopComb.hasSignShear_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSignShear_five

#check TopComb.exists_adapted_homeomorph

/-- info: 'TopComb.exists_adapted_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_adapted_homeomorph

/-! ## `ComplementaryArcs` -/

#check TopComb.Cech.bijective_cohomologyMap_val

/-- info: 'TopComb.Cech.bijective_cohomologyMap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_val

#check TopComb.Cech.injective_subsetMap_of_univ

/-- info: 'TopComb.Cech.injective_subsetMap_of_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_subsetMap_of_univ

#check TopComb.Cech.injective_subsetRestrict_of_univ

/-- info: 'TopComb.Cech.injective_subsetRestrict_of_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_subsetRestrict_of_univ

#check TopComb.Cech.starProduct_restrict_ne_zero_iff

/-- info: 'TopComb.Cech.starProduct_restrict_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.starProduct_restrict_ne_zero_iff

#check TopComb.RotatingPhase.sector_Icc_shift

/-- info: 'TopComb.RotatingPhase.sector_Icc_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_Icc_shift

#check TopComb.RotatingPhase.mem_sector_inter

/-- info: 'TopComb.RotatingPhase.mem_sector_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.mem_sector_inter

#check TopComb.RotatingPhase.IsLinked.change_end

/-- info: 'TopComb.RotatingPhase.IsLinked.change_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.IsLinked.change_end

#check TopComb.RotatingPhase.injective_rot

/-- info: 'TopComb.RotatingPhase.injective_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.injective_rot

#check TopComb.RotatingPhase.IsLinked.rotate

/-- info: 'TopComb.RotatingPhase.IsLinked.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.IsLinked.rotate

#check TopComb.RotatingPhase.IsLinked.of_isLinked

/-- info: 'TopComb.RotatingPhase.IsLinked.of_isLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.IsLinked.of_isLinked

#check TopComb.RotatingPhase.isLinked_of_quadrants

/-- info: 'TopComb.RotatingPhase.isLinked_of_quadrants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.isLinked_of_quadrants

/-! ## `BrieskornLinking` -/

#check TopComb.Brieskorn.bijective_sphereIncl

/-- info: 'TopComb.Brieskorn.bijective_sphereIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.bijective_sphereIncl

#check TopComb.Brieskorn.injective_orbitMap

/-- info: 'TopComb.Brieskorn.injective_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.injective_orbitMap

#check TopComb.Brieskorn.injective_projMap

/-- info: 'TopComb.Brieskorn.injective_projMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.injective_projMap

#check TopComb.Brieskorn.subsingleton_cohomology_rat

/-- info: 'TopComb.Brieskorn.subsingleton_cohomology_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.subsingleton_cohomology_rat

#check TopComb.Brieskorn.exists_mul_norm_le

/-- info: 'TopComb.Brieskorn.exists_mul_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_mul_norm_le

#check TopComb.Brieskorn.im_sq_eq

/-- info: 'TopComb.Brieskorn.im_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.im_sq_eq

#check TopComb.Brieskorn.isLinked

/-- info: 'TopComb.Brieskorn.isLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isLinked
