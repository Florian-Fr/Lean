module

import TopComb.CechBorel.StableStems.SegmentProducts
import TopComb.CechBorel.StableStems.ConeSuspension
import TopComb.CechBorel.StableStems.FunctionalSquares
import TopComb.CechBorel.StableStems.SphereLoops
import TopComb.CechBorel.StableStems.Additivity
import TopComb.CechBorel.StableStems.FreeClasses
import TopComb.CechBorel.StableStems.HopfConstruction
import TopComb.CechBorel.StableStems.StemSquares

/-! # Axiom audit of the library: stable stems and Steenrod squares

Prints the statements on the Steenrod squares on mapping cones of maps of spheres and the
homomorphisms of the stable stems given by them, used for Theorems VII.11.2–VII.11.4 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StemsAndSquares.lean`. -/

#check TopComb.Cech.SegDisk
/-- info: 'TopComb.Cech.SegDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SegDisk

#check TopComb.Cech.exists_segmentClass
/-- info: 'TopComb.Cech.exists_segmentClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_segmentClass

#check TopComb.Cech.segmentClass
/-- info: 'TopComb.Cech.segmentClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segmentClass

#check TopComb.Cech.isModuleGenerator_segmentClass
/-- info: 'TopComb.Cech.isModuleGenerator_segmentClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModuleGenerator_segmentClass

#check TopComb.Cech.segPair
/-- info: 'TopComb.Cech.segPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segPair

#check TopComb.Cech.segCross
/-- info: 'TopComb.Cech.segCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segCross

#check TopComb.Cech.segCross_apply
/-- info: 'TopComb.Cech.segCross_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segCross_apply

#check TopComb.Cech.bijective_segCross
/-- info: 'TopComb.Cech.bijective_segCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segCross

#check TopComb.Cech.sq_segCross
/-- info: 'TopComb.Cech.sq_segCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_segCross

#check TopComb.Cech.sq_segment_ne_zero_iff
/-- info: 'TopComb.Cech.sq_segment_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_segment_ne_zero_iff

#check TopComb.Cech.bijective_restrictMap_of_contractible
/-- info: 'TopComb.Cech.bijective_restrictMap_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_of_contractible

#check TopComb.Cech.IsSuspension
/-- info: 'TopComb.Cech.IsSuspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSuspension

#check TopComb.Cech.coneArcMap
/-- info: 'TopComb.Cech.coneArcMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneArcMap

#check TopComb.Cech.toMapCone_mkCyl_eq_iff
/-- info: 'TopComb.Cech.toMapCone_mkCyl_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone_mkCyl_eq_iff

#check TopComb.Cech.toMapCone_mkCyl_eq_mkBase_iff
/-- info: 'TopComb.Cech.toMapCone_mkCyl_eq_mkBase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone_mkCyl_eq_mkBase_iff

#check TopComb.Cech.toMapCone_mkBase_eq_iff
/-- info: 'TopComb.Cech.toMapCone_mkBase_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toMapCone_mkBase_eq_iff

#check TopComb.Cech.mapCone_ind
/-- info: 'TopComb.Cech.mapCone_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapCone_ind

#check TopComb.Cech.mkCyl_mem_arc
/-- info: 'TopComb.Cech.mkCyl_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mkCyl_mem_arc

#check TopComb.Cech.mkBase_mem_arc
/-- info: 'TopComb.Cech.mkBase_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mkBase_mem_arc

#check TopComb.Cech.isClosedEmbedding_coneArcMap
/-- info: 'TopComb.Cech.isClosedEmbedding_coneArcMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_coneArcMap

#check TopComb.Cech.sq_arc_ne_zero_iff
/-- info: 'TopComb.Cech.sq_arc_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_arc_ne_zero_iff

#check TopComb.Cech.coneSuspensionSlice
/-- info: 'TopComb.Cech.coneSuspensionSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSuspensionSlice

#check TopComb.Cech.coneSuspensionFun
/-- info: 'TopComb.Cech.coneSuspensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSuspensionFun

#check TopComb.Cech.coneSuspensionFun_cyl
/-- info: 'TopComb.Cech.coneSuspensionFun_cyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSuspensionFun_cyl

#check TopComb.Cech.coneSuspensionFun_base
/-- info: 'TopComb.Cech.coneSuspensionFun_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSuspensionFun_base

#check TopComb.Cech.continuous_coneSuspensionFun
/-- info: 'TopComb.Cech.continuous_coneSuspensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_coneSuspensionFun

#check TopComb.Cech.suspension_base
/-- info: 'TopComb.Cech.suspension_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.suspension_base

#check TopComb.Cech.surjective_coneSuspensionFun
/-- info: 'TopComb.Cech.surjective_coneSuspensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_coneSuspensionFun

#check TopComb.Cech.coneSuspensionFun_preimage
/-- info: 'TopComb.Cech.coneSuspensionFun_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSuspensionFun_preimage

#check TopComb.Cech.injOn_coneSuspensionFun
/-- info: 'TopComb.Cech.injOn_coneSuspensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injOn_coneSuspensionFun

#check TopComb.Cech.sq_mapCone_suspension_ne_zero_iff
/-- info: 'TopComb.Cech.sq_mapCone_suspension_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_mapCone_suspension_ne_zero_iff

#check TopComb.Cech.cylinderMap
/-- info: 'TopComb.Cech.cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderMap

#check TopComb.Cech.cylinderMap_incl
/-- info: 'TopComb.Cech.cylinderMap_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderMap_incl

#check TopComb.Cech.cylinderMap_mkBase
/-- info: 'TopComb.Cech.cylinderMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderMap_mkBase

#check TopComb.Cech.range_incl_subset
/-- info: 'TopComb.Cech.range_incl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_incl_subset

#check TopComb.Cech.cylinderBase_apply
/-- info: 'TopComb.Cech.cylinderBase_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderBase_apply

#check TopComb.Cech.cylinderBase_cylinderMap
/-- info: 'TopComb.Cech.cylinderBase_cylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylinderBase_cylinderMap

#check TopComb.Cech.relPull_cylinderConnecting
/-- info: 'TopComb.Cech.relPull_cylinderConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relPull_cylinderConnecting

#check TopComb.Cech.IsFunctionalSquare
/-- info: 'TopComb.Cech.IsFunctionalSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFunctionalSquare

#check TopComb.Cech.IsFunctionalSquare.comp
/-- info: 'TopComb.Cech.IsFunctionalSquare.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFunctionalSquare.comp

#check TopComb.Cech.exists_isFunctionalSquare
/-- info: 'TopComb.Cech.exists_isFunctionalSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isFunctionalSquare

#check TopComb.Cech.subsingleton_unitSphere
/-- info: 'TopComb.Cech.subsingleton_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_unitSphere

#check TopComb.Cech.finrank_unitSphere
/-- info: 'TopComb.Cech.finrank_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_unitSphere

#check TopComb.Cech.exists_sphereGenerator
/-- info: 'TopComb.Cech.exists_sphereGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_sphereGenerator

#check TopComb.Cech.IsFunctionalSquare.ne_zero_iff
/-- info: 'TopComb.Cech.IsFunctionalSquare.ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFunctionalSquare.ne_zero_iff

#check TopComb.Cech.exists_isFunctionalSquare_sphere
/-- info: 'TopComb.Cech.exists_isFunctionalSquare_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isFunctionalSquare_sphere

#check TopComb.Cech.sq_mapCone_ne_zero_iff_of_homotopic
/-- info: 'TopComb.Cech.sq_mapCone_ne_zero_iff_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_mapCone_ne_zero_iff_of_homotopic

#check TopComb.Cech.sq_mapCone_eq_zero_of_nullhomotopic
/-- info: 'TopComb.Cech.sq_mapCone_eq_zero_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_mapCone_eq_zero_of_nullhomotopic

#check TopComb.Cech.segParam
/-- info: 'TopComb.Cech.segParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segParam

#check TopComb.Cech.segParam_injective
/-- info: 'TopComb.Cech.segParam_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segParam_injective

#check TopComb.Cech.segParam_surjective
/-- info: 'TopComb.Cech.segParam_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segParam_surjective

#check TopComb.Cech.segParam_eq_iff
/-- info: 'TopComb.Cech.segParam_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segParam_eq_iff

#check TopComb.Cech.segSphereSuspension
/-- info: 'TopComb.Cech.segSphereSuspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segSphereSuspension

#check TopComb.Cech.segSphereSuspension_apply
/-- info: 'TopComb.Cech.segSphereSuspension_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segSphereSuspension_apply

#check TopComb.Cech.isSuspension_sphere
/-- info: 'TopComb.Cech.isSuspension_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSuspension_sphere

#check TopComb.Cech.sq_toSphere_suspension_ne_zero_iff
/-- info: 'TopComb.Cech.sq_toSphere_suspension_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_toSphere_suspension_ne_zero_iff

#check TopComb.Cech.coneSquare
/-- info: 'TopComb.Cech.coneSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSquare

#check TopComb.Cech.coneSquare_mk_eq_one_iff
/-- info: 'TopComb.Cech.coneSquare_mk_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSquare_mk_eq_one_iff

#check TopComb.Cech.zmod_two_ext
/-- info: 'TopComb.Cech.zmod_two_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.zmod_two_ext

#check TopComb.Cech.coneSquare_sphereSuspensionHom
/-- info: 'TopComb.Cech.coneSquare_sphereSuspensionHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSquare_sphereSuspensionHom

#check TopComb.Cech.wedgeInl
/-- info: 'TopComb.Cech.wedgeInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeInl

#check TopComb.Cech.wedgeInr
/-- info: 'TopComb.Cech.wedgeInr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeInr

#check TopComb.Cech.wedgeFst
/-- info: 'TopComb.Cech.wedgeFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeFst

#check TopComb.Cech.wedgeSnd
/-- info: 'TopComb.Cech.wedgeSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeSnd

#check TopComb.Cech.eq_groupMap_wedgeSnd
/-- info: 'TopComb.Cech.eq_groupMap_wedgeSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_groupMap_wedgeSnd

#check TopComb.Cech.wedge_decomposition
/-- info: 'TopComb.Cech.wedge_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedge_decomposition

#check TopComb.Cech.wedgeLift
/-- info: 'TopComb.Cech.wedgeLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeLift

#check TopComb.Cech.wedgeLift_inl
/-- info: 'TopComb.Cech.wedgeLift_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeLift_inl

#check TopComb.Cech.wedgeLift_inr
/-- info: 'TopComb.Cech.wedgeLift_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.wedgeLift_inr

#check TopComb.Cech.groupMap_eq_self_of_homotopic
/-- info: 'TopComb.Cech.groupMap_eq_self_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_eq_self_of_homotopic

#check TopComb.Cech.exists_isFunctionalSquare_add
/-- info: 'TopComb.Cech.exists_isFunctionalSquare_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isFunctionalSquare_add

#check TopComb.Cech.loopClass
/-- info: 'TopComb.Cech.loopClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopClass

#check TopComb.Cech.loopClass_mul
/-- info: 'TopComb.Cech.loopClass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopClass_mul

#check TopComb.Cech.toSphere_sphereGenLoop
/-- info: 'TopComb.Cech.toSphere_sphereGenLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSphere_sphereGenLoop

#check TopComb.Cech.coneSquare_mul
/-- info: 'TopComb.Cech.coneSquare_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coneSquare_mul

#check TopComb.Cech.stemSquareAt
/-- info: 'TopComb.Cech.stemSquareAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquareAt

#check TopComb.Cech.stemSquare
/-- info: 'TopComb.Cech.stemSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare

#check TopComb.Cech.stemSquare_ι
/-- info: 'TopComb.Cech.stemSquare_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_ι

#check TopComb.Cech.stemSquare_ι_mk_eq_one_iff
/-- info: 'TopComb.Cech.stemSquare_ι_mk_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_ι_mk_eq_one_iff

#check TopComb.Cech.exists_homotopic_toSphere
/-- info: 'TopComb.Cech.exists_homotopic_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_homotopic_toSphere

#check TopComb.Cech.homotopic_toSphere_mem_orbit
/-- info: 'TopComb.Cech.homotopic_toSphere_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.homotopic_toSphere_mem_orbit

#check TopComb.Cech.loopClass_eq_of_homotopic_toSphere
/-- info: 'TopComb.Cech.loopClass_eq_of_homotopic_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopClass_eq_of_homotopic_toSphere

#check TopComb.Cech.freeClass
/-- info: 'TopComb.Cech.freeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.freeClass

#check TopComb.Cech.freeClass_eq
/-- info: 'TopComb.Cech.freeClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.freeClass_eq

#check TopComb.Cech.stableClassAux
/-- info: 'TopComb.Cech.stableClassAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClassAux

#check TopComb.Cech.stableClass
/-- info: 'TopComb.Cech.stableClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClass

#check TopComb.Cech.stableClass_eq_ι
/-- info: 'TopComb.Cech.stableClass_eq_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClass_eq_ι

#check TopComb.Cech.stableClass_toSphere
/-- info: 'TopComb.Cech.stableClass_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClass_toSphere

#check TopComb.Cech.stableClass_eq_of_homotopic
/-- info: 'TopComb.Cech.stableClass_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClass_eq_of_homotopic

#check TopComb.Cech.stableClass_eq_zero_of_nullhomotopic
/-- info: 'TopComb.Cech.stableClass_eq_zero_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableClass_eq_zero_of_nullhomotopic

#check TopComb.Cech.stemSquare_stableClass_eq_one_iff
/-- info: 'TopComb.Cech.stemSquare_stableClass_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_stableClass_eq_one_iff

#check TopComb.Cech.finrank_double
/-- info: 'TopComb.Cech.finrank_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_double

#check TopComb.Cech.finrank_withLp_prod_real
/-- info: 'TopComb.Cech.finrank_withLp_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_withLp_prod_real

#check TopComb.Cech.euclideanCoord
/-- info: 'TopComb.Cech.euclideanCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanCoord

#check TopComb.Cech.norm_hopf_symm
/-- info: 'TopComb.Cech.norm_hopf_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_hopf_symm

#check TopComb.Cech.hopfSphereMap
/-- info: 'TopComb.Cech.hopfSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfSphereMap

#check TopComb.Cech.hopfCoord
/-- info: 'TopComb.Cech.hopfCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfCoord

#check TopComb.Cech.hopfCoord_injective
/-- info: 'TopComb.Cech.hopfCoord_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfCoord_injective

#check TopComb.Cech.norm_hopfCoord
/-- info: 'TopComb.Cech.norm_hopfCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_hopfCoord

#check TopComb.Cech.continuous_hopfCoord
/-- info: 'TopComb.Cech.continuous_hopfCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_hopfCoord

#check TopComb.Cech.hopf_point_pos
/-- info: 'TopComb.Cech.hopf_point_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopf_point_pos

#check TopComb.Cech.hopfConeCyl
/-- info: 'TopComb.Cech.hopfConeCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeCyl

#check TopComb.Cech.hopfConeCyl_fst
/-- info: 'TopComb.Cech.hopfConeCyl_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeCyl_fst

#check TopComb.Cech.hopfConeBase
/-- info: 'TopComb.Cech.hopfConeBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeBase

#check TopComb.Cech.hopfConeBase_injective
/-- info: 'TopComb.Cech.hopfConeBase_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeBase_injective

#check TopComb.Cech.hopfConeCyl_one
/-- info: 'TopComb.Cech.hopfConeCyl_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeCyl_one

#check TopComb.Cech.hopfConeLift
/-- info: 'TopComb.Cech.hopfConeLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeLift

#check TopComb.Cech.hopfConeCyl_zero
/-- info: 'TopComb.Cech.hopfConeCyl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeCyl_zero

#check TopComb.Cech.hopfConeMap
/-- info: 'TopComb.Cech.hopfConeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeMap

#check TopComb.Cech.hopfConeMap_cyl
/-- info: 'TopComb.Cech.hopfConeMap_cyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeMap_cyl

#check TopComb.Cech.hopfConeMap_base
/-- info: 'TopComb.Cech.hopfConeMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeMap_base

#check TopComb.Cech.continuous_hopfConeMap
/-- info: 'TopComb.Cech.continuous_hopfConeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_hopfConeMap

#check TopComb.Cech.hopfConeCyl_eq_infty_iff
/-- info: 'TopComb.Cech.hopfConeCyl_eq_infty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeCyl_eq_infty_iff

#check TopComb.Cech.hopfConeMap_injective
/-- info: 'TopComb.Cech.hopfConeMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeMap_injective

#check TopComb.Cech.exists_hopfCoord_smul
/-- info: 'TopComb.Cech.exists_hopfCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_hopfCoord_smul

#check TopComb.Cech.hopfConeMap_surjective
/-- info: 'TopComb.Cech.hopfConeMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfConeMap_surjective

#check TopComb.Cech.mapConeHopfHomeomorph
/-- info: 'TopComb.Cech.mapConeHopfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapConeHopfHomeomorph

#check TopComb.Cech.IsCohomologyProjectiveSpace.sq_ne_zero
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.sq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.sq_ne_zero

#check TopComb.Cech.sq_mapCone_hopfSphereMap_ne_zero
/-- info: 'TopComb.Cech.sq_mapCone_hopfSphereMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_mapCone_hopfSphereMap_ne_zero

#check TopComb.Cech.complexMul
/-- info: 'TopComb.Cech.complexMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.complexMul

#check TopComb.Cech.isCohomologyProjectiveSpace_complexPlane
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_complexPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_complexPlane

#check TopComb.Cech.etaStem
/-- info: 'TopComb.Cech.etaStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.etaStem

#check TopComb.Cech.nuStem
/-- info: 'TopComb.Cech.nuStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nuStem

#check TopComb.Cech.sigmaStem
/-- info: 'TopComb.Cech.sigmaStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaStem

#check TopComb.Cech.stemSquare_etaStem
/-- info: 'TopComb.Cech.stemSquare_etaStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_etaStem

#check TopComb.Cech.stemSquare_nuStem
/-- info: 'TopComb.Cech.stemSquare_nuStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_nuStem

#check TopComb.Cech.stemSquare_sigmaStem
/-- info: 'TopComb.Cech.stemSquare_sigmaStem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_sigmaStem

#check TopComb.Cech.odd_zsmul_zmod_two
/-- info: 'TopComb.Cech.odd_zsmul_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_zsmul_zmod_two

#check TopComb.Cech.stemSquare_odd_zsmul
/-- info: 'TopComb.Cech.stemSquare_odd_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_odd_zsmul

#check TopComb.Cech.exists_odd_zsmul_eq
/-- info: 'TopComb.Cech.exists_odd_zsmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_odd_zsmul_eq

#check TopComb.Cech.stemSquare_eq_one_of_odd_generator
/-- info: 'TopComb.Cech.stemSquare_eq_one_of_odd_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stemSquare_eq_one_of_odd_generator

#check TopComb.Cech.not_two_nsmul_of_stemSquare
/-- info: 'TopComb.Cech.not_two_nsmul_of_stemSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_two_nsmul_of_stemSquare

#check TopComb.Cech.bijective_stemSquare_one
/-- info: 'TopComb.Cech.bijective_stemSquare_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_stemSquare_one

#check TopComb.Cech.stableStemOneEquiv
/-- info: 'TopComb.Cech.stableStemOneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stableStemOneEquiv

#check TopComb.Cech.sq_two_mapCone_ne_zero_iff
/-- info: 'TopComb.Cech.sq_two_mapCone_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_two_mapCone_ne_zero_iff

#check TopComb.Cech.sq_four_mapCone_ne_zero_iff
/-- info: 'TopComb.Cech.sq_four_mapCone_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_four_mapCone_ne_zero_iff

#check TopComb.Cech.sq_eight_mapCone_ne_zero_iff
/-- info: 'TopComb.Cech.sq_eight_mapCone_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_eight_mapCone_ne_zero_iff
