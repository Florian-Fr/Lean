module

import TopComb.SpectralSequence.CWCochains
import TopComb.SpectralSequence.CWComparison
import TopComb.SpectralSequence.CWFiltration

/-! # Axiom audit of the spectral sequences of filtered CW complexes -/

#check TopComb.existsUnique_comp_eq_of_basis
/--
info: 'TopComb.existsUnique_comp_eq_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_comp_eq_of_basis

#check TopComb.exists_extension_of_basis
/--
info: 'TopComb.exists_extension_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_basis

#check TopComb.cwCochains
/--
info: 'TopComb.cwCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochains

#check TopComb.cwCochains_d_apply
/--
info: 'TopComb.cwCochains_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochains_d_apply

#check TopComb.cwBasis
/--
info: 'TopComb.cwBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwBasis

#check TopComb.cwBasis_apply
/--
info: 'TopComb.cwBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwBasis_apply

#check TopComb.cwCochainsEquiv
/--
info: 'TopComb.cwCochainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsEquiv

#check TopComb.cwCochainsEquiv_apply
/--
info: 'TopComb.cwCochainsEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsEquiv_apply

#check TopComb.cwCochainsMap
/--
info: 'TopComb.cwCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap

#check TopComb.cwCochainsMap_f_apply
/--
info: 'TopComb.cwCochainsMap_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_f_apply

#check TopComb.cwCochainsMap_id
/--
info: 'TopComb.cwCochainsMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_id

#check TopComb.cwCochainsMap_comp
/--
info: 'TopComb.cwCochainsMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_comp

#check TopComb.cwCochainsMap_congr
/--
info: 'TopComb.cwCochainsMap_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_congr

#check TopComb.cellularChainComplexMap_cwBasis
/--
info: 'TopComb.cellularChainComplexMap_cwBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellularChainComplexMap_cwBasis

#check TopComb.cellularChainGroupMap_eq_zero_of_base
/--
info: 'TopComb.cellularChainGroupMap_eq_zero_of_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellularChainGroupMap_eq_zero_of_base

#check TopComb.cwIncl
/--
info: 'TopComb.cwIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwIncl

#check TopComb.isCellular_cwIncl
/--
info: 'TopComb.isCellular_cwIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellular_cwIncl

#check TopComb.cellularChainComplexMap_cwIncl_cwBasis
/--
info: 'TopComb.cellularChainComplexMap_cwIncl_cwBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellularChainComplexMap_cwIncl_cwBasis

#check TopComb.cwVanishing
/--
info: 'TopComb.cwVanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwVanishing

#check TopComb.mem_cwVanishing
/--
info: 'TopComb.mem_cwVanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwVanishing

#check TopComb.mem_cwVanishing_iff
/--
info: 'TopComb.mem_cwVanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwVanishing_iff

#check TopComb.cwVanishing_anti
/--
info: 'TopComb.cwVanishing_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwVanishing_anti

#check TopComb.cwVanishing_bot
/--
info: 'TopComb.cwVanishing_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwVanishing_bot

#check TopComb.cwVanishing_top
/--
info: 'TopComb.cwVanishing_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwVanishing_top

#check TopComb.cwVanishing_d_mem
/--
info: 'TopComb.cwVanishing_d_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwVanishing_d_mem

#check TopComb.cwRestrict
/--
info: 'TopComb.cwRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRestrict

#check TopComb.mem_skeletonLT_subcomplex_iff
/--
info: 'TopComb.mem_skeletonLT_subcomplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skeletonLT_subcomplex_iff

#check TopComb.isCellular_cwRestrict
/--
info: 'TopComb.isCellular_cwRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellular_cwRestrict

#check TopComb.cwCochainsMap_mem_cwVanishing
/--
info: 'TopComb.cwCochainsMap_mem_cwVanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_mem_cwVanishing

#check TopComb.cellularChainComplexMap_cwBasis_eq_zero
/--
info: 'TopComb.cellularChainComplexMap_cwBasis_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellularChainComplexMap_cwBasis_eq_zero

#check TopComb.existsUnique_cwCochainsMap_eq
/--
info: 'TopComb.existsUnique_cwCochainsMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_cwCochainsMap_eq

#check TopComb.cwCochainsMap_mem_cwVanishing_of_base
/--
info: 'TopComb.cwCochainsMap_mem_cwVanishing_of_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_mem_cwVanishing_of_base

#check TopComb.cwRelCochains
/--
info: 'TopComb.cwRelCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCochains

#check TopComb.isCellular_toRel
/--
info: 'TopComb.isCellular_toRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellular_toRel

#check TopComb.cwRelCochainsMap
/--
info: 'TopComb.cwRelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCochainsMap

#check TopComb.cwRelCochainsMap_mem
/--
info: 'TopComb.cwRelCochainsMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCochainsMap_mem

#check TopComb.existsUnique_cwRelCochainsMap_eq
/--
info: 'TopComb.existsUnique_cwRelCochainsMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_cwRelCochainsMap_eq

#check TopComb.cwRelCochainsEquiv
/--
info: 'TopComb.cwRelCochainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCochainsEquiv

#check TopComb.coe_cwRelCochainsEquiv
/--
info: 'TopComb.coe_cwRelCochainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cwRelCochainsEquiv

#check TopComb.cwRelCochainsEquiv_d
/--
info: 'TopComb.cwRelCochainsEquiv_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCochainsEquiv_d

#check TopComb.cwFiltrationSub
/--
info: 'TopComb.cwFiltrationSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwFiltrationSub

#check TopComb.mem_cwFiltrationSub
/--
info: 'TopComb.mem_cwFiltrationSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwFiltrationSub

#check TopComb.cwFiltrationSub_anti
/--
info: 'TopComb.cwFiltrationSub_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwFiltrationSub_anti

#check TopComb.cwFiltrationSub_d_mem
/--
info: 'TopComb.cwFiltrationSub_d_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwFiltrationSub_d_mem

#check TopComb.cwFiltration
/--
info: 'TopComb.cwFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwFiltration

#check TopComb.isFiniteBetween_cwFiltration
/--
info: 'TopComb.isFiniteBetween_cwFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteBetween_cwFiltration

#check TopComb.cwCochainsEquiv_cwIncl
/--
info: 'TopComb.cwCochainsEquiv_cwIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsEquiv_cwIncl

#check TopComb.cwStage
/--
info: 'TopComb.cwStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwStage

#check TopComb.coe_cwStage
/--
info: 'TopComb.coe_cwStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cwStage

#check TopComb.mem_cwStage_I
/--
info: 'TopComb.mem_cwStage_I' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwStage_I

#check TopComb.cwCochainsMap_cwIncl_mem
/--
info: 'TopComb.cwCochainsMap_cwIncl_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCochainsMap_cwIncl_mem

#check TopComb.cwRestrictRel
/--
info: 'TopComb.cwRestrictRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRestrictRel

#check TopComb.coe_cwRelCochainsEquiv_cwRestrictRel
/--
info: 'TopComb.coe_cwRelCochainsEquiv_cwRestrictRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cwRelCochainsEquiv_cwRestrictRel

#check TopComb.cwRestrictRel_d
/--
info: 'TopComb.cwRestrictRel_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRestrictRel_d

#check TopComb.cwRestrictRel_eq_zero_iff
/--
info: 'TopComb.cwRestrictRel_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRestrictRel_eq_zero_iff

#check TopComb.surjective_cwRestrictRel
/--
info: 'TopComb.surjective_cwRestrictRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cwRestrictRel

#check TopComb.cwPageZeroEquiv
/--
info: 'TopComb.cwPageZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPageZeroEquiv

#check TopComb.cwPageOneEquiv
/--
info: 'TopComb.cwPageOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPageOneEquiv

#check TopComb.cwSkeleta
/--
info: 'TopComb.cwSkeleta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwSkeleta

#check TopComb.mem_cwSkeleta_I
/--
info: 'TopComb.mem_cwSkeleta_I' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwSkeleta_I

#check TopComb.cwSkeleta_of_neg
/--
info: 'TopComb.cwSkeleta_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwSkeleta_of_neg

#check TopComb.cwSkeleta_eq_top
/--
info: 'TopComb.cwSkeleta_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwSkeleta_eq_top

#check TopComb.cwFiltrationSub_skeleta
/--
info: 'TopComb.cwFiltrationSub_skeleta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwFiltrationSub_skeleta

#check TopComb.cwExtendMap
/--
info: 'TopComb.cwExtendMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwExtendMap

#check TopComb.isMap_cwCochainsMap
/--
info: 'TopComb.isMap_cwCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMap_cwCochainsMap

#check TopComb.bijective_homologyMap_cwCochainsMap
/--
info: 'TopComb.bijective_homologyMap_cwCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_homologyMap_cwCochainsMap

#check TopComb.RespectsSubcomplex
/--
info: 'TopComb.RespectsSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RespectsSubcomplex

#check TopComb.cwPreimage
/--
info: 'TopComb.cwPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPreimage

#check TopComb.mem_cwPreimage
/--
info: 'TopComb.mem_cwPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwPreimage

#check TopComb.exists_subcomplex_preimage_iff
/--
info: 'TopComb.exists_subcomplex_preimage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subcomplex_preimage_iff

#check TopComb.IsCellMap
/--
info: 'TopComb.IsCellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellMap

#check TopComb.IsCellMap.respectsSubcomplex
/--
info: 'TopComb.IsCellMap.respectsSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellMap.respectsSubcomplex

#check TopComb.cwPullback
/--
info: 'TopComb.cwPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPullback

#check TopComb.mem_cwPullback
/--
info: 'TopComb.mem_cwPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cwPullback

#check TopComb.cwPullback_eq_top
/--
info: 'TopComb.cwPullback_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPullback_eq_top

#check TopComb.cwPullback_eq_bot
/--
info: 'TopComb.cwPullback_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPullback_eq_bot

#check TopComb.IsCycleOfClass.sub
/--
info: 'TopComb.IsCycleOfClass.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCycleOfClass.sub

#check TopComb.exists_comp_d_eq_of_isCycleOfClass_zero
/--
info: 'TopComb.exists_comp_d_eq_of_isCycleOfClass_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_comp_d_eq_of_isCycleOfClass_zero

#check TopComb.baseChainsSucc
/--
info: 'TopComb.baseChainsSucc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChainsSucc

#check TopComb.baseChainsToComplex
/--
info: 'TopComb.baseChainsToComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChainsToComplex

#check TopComb.baseChainsSucc_toComplex
/--
info: 'TopComb.baseChainsSucc_toComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChainsSucc_toComplex

#check TopComb.baseChainsSucc_proj
/--
info: 'TopComb.baseChainsSucc_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChainsSucc_proj

#check TopComb.IsSkeletalFamily
/--
info: 'TopComb.IsSkeletalFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkeletalFamily

#check TopComb.skeletalChainMap
/--
info: 'TopComb.skeletalChainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalChainMap

#check TopComb.skeletalChainMap_f
/--
info: 'TopComb.skeletalChainMap_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalChainMap_f

#check TopComb.SameClasses
/--
info: 'TopComb.SameClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameClasses

#check TopComb.nonempty_homotopy_skeletalChainMap
/--
info: 'TopComb.nonempty_homotopy_skeletalChainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopy_skeletalChainMap

#check TopComb.IsSkeletalLift
/--
info: 'TopComb.IsSkeletalLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkeletalLift

#check TopComb.exists_isSkeletalLift
/--
info: 'TopComb.exists_isSkeletalLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSkeletalLift

#check TopComb.IsSkeletalLift.homologyMap_eq
/--
info: 'TopComb.IsSkeletalLift.homologyMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkeletalLift.homologyMap_eq

#check TopComb.projective_cellularChainComplex_X
/--
info: 'TopComb.projective_cellularChainComplex_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_cellularChainComplex_X

#check TopComb.cwSingularMap
/--
info: 'TopComb.cwSingularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwSingularMap

#check TopComb.homologyMap_cwSingularMap
/--
info: 'TopComb.homologyMap_cwSingularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_cwSingularMap

#check TopComb.quasiIso_cwSingularMap
/--
info: 'TopComb.quasiIso_cwSingularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_cwSingularMap

#check TopComb.nonempty_homotopy_cwSingularMap
/--
info: 'TopComb.nonempty_homotopy_cwSingularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopy_cwSingularMap

#check TopComb.quasiIso_cwSingularMap_dual
/--
info: 'TopComb.quasiIso_cwSingularMap_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_cwSingularMap_dual

#check TopComb.cwCohomologyIso
/--
info: 'TopComb.cwCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCohomologyIso

#check TopComb.cwCohomologyIso_inv
/--
info: 'TopComb.cwCohomologyIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCohomologyIso_inv

#check TopComb.IsSkeletalLift.cwCohomologyIso_inv_eq
/--
info: 'TopComb.IsSkeletalLift.cwCohomologyIso_inv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkeletalLift.cwCohomologyIso_inv_eq

#check TopComb.cwCohomologyIso_inv_naturality
/--
info: 'TopComb.cwCohomologyIso_inv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwCohomologyIso_inv_naturality

#check TopComb.bijective_singularCohomologyMap_iff
/--
info: 'TopComb.bijective_singularCohomologyMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_iff

#check TopComb.cwAbsoluteCohomologyIso
/--
info: 'TopComb.cwAbsoluteCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwAbsoluteCohomologyIso

#check TopComb.cwAbsoluteCohomologyIso_hom_naturality
/--
info: 'TopComb.cwAbsoluteCohomologyIso_hom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwAbsoluteCohomologyIso_hom_naturality

#check TopComb.bijective_singularCohomologyMap_iff_of_isCellular
/--
info: 'TopComb.bijective_singularCohomologyMap_iff_of_isCellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_iff_of_isCellular

#check TopComb.cwRelCohomologyIso
/--
info: 'TopComb.cwRelCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwRelCohomologyIso

#check TopComb.cwPageOneSingularEquiv
/--
info: 'TopComb.cwPageOneSingularEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwPageOneSingularEquiv
