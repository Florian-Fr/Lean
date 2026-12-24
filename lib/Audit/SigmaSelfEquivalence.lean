module

import TopComb.TransformationGroups.SigmaSelfEquivalenceOrientation

/-! # Axiom audit of the library: the self-equivalences of `Σ_k^{2n-1}`

Prints the statements on homeomorphisms of `D²` and on the self-equivalences of the `O(n)`-spaces
`Σ_k^{2n-1}` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SigmaSelfEquivalence.lean`. -/

#check TopComb.circleDegree_comp
/-- info: 'TopComb.circleDegree_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_comp

#check TopComb.circleDegree_homeomorph
/-- info: 'TopComb.circleDegree_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_homeomorph

#check TopComb.exists_circleHomeomorph_lift
/-- info: 'TopComb.exists_circleHomeomorph_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleHomeomorph_lift

#check TopComb.exists_circle_isotopy
/-- info: 'TopComb.exists_circle_isotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_isotopy

#check TopComb.norm_diskHomeomorph_lt_one
/-- info: 'TopComb.norm_diskHomeomorph_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskHomeomorph_lt_one

#check TopComb.norm_diskHomeomorph_eq_one_iff
/-- info: 'TopComb.norm_diskHomeomorph_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskHomeomorph_eq_one_iff

#check TopComb.continuous_circleInclusion
/-- info: 'TopComb.continuous_circleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleInclusion

#check TopComb.coe_circleMk
/-- info: 'TopComb.coe_circleMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circleMk

#check TopComb.continuous_circleMk
/-- info: 'TopComb.continuous_circleMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleMk

#check TopComb.coe_circleInDisk
/-- info: 'TopComb.coe_circleInDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circleInDisk

#check TopComb.continuous_circleInDisk
/-- info: 'TopComb.continuous_circleInDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleInDisk

#check TopComb.circleInDisk_diskBoundaryFun
/-- info: 'TopComb.circleInDisk_diskBoundaryFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleInDisk_diskBoundaryFun

#check TopComb.circleInDisk_injective
/-- info: 'TopComb.circleInDisk_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleInDisk_injective

#check TopComb.coe_diskBoundary
/-- info: 'TopComb.coe_diskBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskBoundary

#check TopComb.diskBoundary_trans
/-- info: 'TopComb.diskBoundary_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBoundary_trans

#check TopComb.coe_diskConj
/-- info: 'TopComb.coe_diskConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskConj

#check TopComb.circleDegree_diskConj
/-- info: 'TopComb.circleDegree_diskConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_diskConj

#check TopComb.diskBoundary_conj
/-- info: 'TopComb.diskBoundary_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBoundary_conj

#check TopComb.coe_circleDir
/-- info: 'TopComb.coe_circleDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circleDir

#check TopComb.norm_mul_circleDir
/-- info: 'TopComb.norm_mul_circleDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_mul_circleDir

#check TopComb.norm_real_mul_circle
/-- info: 'TopComb.norm_real_mul_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_real_mul_circle

#check TopComb.circleDir_real_mul
/-- info: 'TopComb.circleDir_real_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDir_real_mul

#check TopComb.continuousOn_circleDir
/-- info: 'TopComb.continuousOn_circleDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_circleDir

#check TopComb.norm_radialFun
/-- info: 'TopComb.norm_radialFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialFun

#check TopComb.radialFun_radialFun
/-- info: 'TopComb.radialFun_radialFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialFun_radialFun

#check TopComb.radialFun_id
/-- info: 'TopComb.radialFun_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialFun_id

#check TopComb.continuous_radialFun
/-- info: 'TopComb.continuous_radialFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialFun

#check TopComb.diskExtend_of_mem
/-- info: 'TopComb.diskExtend_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskExtend_of_mem

#check TopComb.norm_diskExtend_le
/-- info: 'TopComb.norm_diskExtend_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskExtend_le

#check TopComb.continuousOn_diskExtend
/-- info: 'TopComb.continuousOn_diskExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_diskExtend

#check TopComb.diskExtend_circle
/-- info: 'TopComb.diskExtend_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskExtend_circle

#check TopComb.alexanderFun_of_le
/-- info: 'TopComb.alexanderFun_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alexanderFun_of_le

#check TopComb.alexanderFun_of_ge
/-- info: 'TopComb.alexanderFun_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alexanderFun_of_ge

#check TopComb.norm_alexanderFun_le
/-- info: 'TopComb.norm_alexanderFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_alexanderFun_le

#check TopComb.div_mem_closedBall
/-- info: 'TopComb.div_mem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.div_mem_closedBall

#check TopComb.alexanderFun_symm_alexanderFun
/-- info: 'TopComb.alexanderFun_symm_alexanderFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alexanderFun_symm_alexanderFun

#check TopComb.continuous_alexanderFun
/-- info: 'TopComb.continuous_alexanderFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_alexanderFun

#check TopComb.isDiskHomeomorph_of_bijective
/-- info: 'TopComb.isDiskHomeomorph_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDiskHomeomorph_of_bijective

#check TopComb.disk_homotopicWith_radial
/-- info: 'TopComb.disk_homotopicWith_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disk_homotopicWith_radial

#check TopComb.disk_homotopicWith_id
/-- info: 'TopComb.disk_homotopicWith_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disk_homotopicWith_id

#check TopComb.disk_homotopicWith_id_or
/-- info: 'TopComb.disk_homotopicWith_id_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disk_homotopicWith_id_or

#check TopComb.continuous_rotPieceFun_family
/-- info: 'TopComb.continuous_rotPieceFun_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rotPieceFun_family

#check TopComb.rotPieceFun_congr
/-- info: 'TopComb.rotPieceFun_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPieceFun_congr

#check TopComb.continuous_halfDiskRetract
/-- info: 'TopComb.continuous_halfDiskRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfDiskRetract

#check TopComb.halfDiskRetract_of_mem
/-- info: 'TopComb.halfDiskRetract_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskRetract_of_mem

#check TopComb.exists_eq_rotPiece
/-- info: 'TopComb.exists_eq_rotPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_rotPiece

#check TopComb.SigmaAngle.rotPieceFun_sigmaPhi
/-- info: 'TopComb.SigmaAngle.rotPieceFun_sigmaPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.rotPieceFun_sigmaPhi

#check TopComb.SigmaAngle.exists_rotFamily
/-- info: 'TopComb.SigmaAngle.exists_rotFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.exists_rotFamily

#check TopComb.SigmaAngle.rotMap_inl
/-- info: 'TopComb.SigmaAngle.rotMap_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.rotMap_inl

#check TopComb.SigmaAngle.rotMap_inr
/-- info: 'TopComb.SigmaAngle.rotMap_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.rotMap_inr

#check TopComb.SigmaAngle.rotMap_smul
/-- info: 'TopComb.SigmaAngle.rotMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.rotMap_smul

#check TopComb.SigmaAngle.diskCoord_rotMap
/-- info: 'TopComb.SigmaAngle.diskCoord_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.diskCoord_rotMap

#check TopComb.SigmaAngle.isSelfEquivalence_rotMap
/-- info: 'TopComb.SigmaAngle.isSelfEquivalence_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.isSelfEquivalence_rotMap

#check TopComb.SigmaAngle.homotopicWith_rotMap
/-- info: 'TopComb.SigmaAngle.homotopicWith_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaAngle.homotopicWith_rotMap

#check TopComb.SigmaPiece.neg_fst
/-- info: 'TopComb.SigmaPiece.neg_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.neg_fst

#check TopComb.SigmaPiece.neg_snd
/-- info: 'TopComb.SigmaPiece.neg_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.neg_snd

#check TopComb.rotPieceFun_eq_self
/-- info: 'TopComb.rotPieceFun_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPieceFun_eq_self

#check TopComb.rotPieceFun_eq_neg
/-- info: 'TopComb.rotPieceFun_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPieceFun_eq_neg

#check TopComb.sigmaNeg_inl
/-- info: 'TopComb.sigmaNeg_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaNeg_inl

#check TopComb.sigmaNeg_inr
/-- info: 'TopComb.sigmaNeg_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaNeg_inr

#check TopComb.isSelfEquivalence_sigmaNeg
/-- info: 'TopComb.isSelfEquivalence_sigmaNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSelfEquivalence_sigmaNeg

#check TopComb.sigmaNeg_smul
/-- info: 'TopComb.sigmaNeg_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaNeg_smul

#check TopComb.sigmaNeg_sigmaNeg
/-- info: 'TopComb.sigmaNeg_sigmaNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaNeg_sigmaNeg

#check TopComb.sigmaNeg_smul_crossSection
/-- info: 'TopComb.sigmaNeg_smul_crossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaNeg_smul_crossSection

#check TopComb.rotMap_const
/-- info: 'TopComb.rotMap_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotMap_const

#check TopComb.eq_of_continuousOn_int_mul
/-- info: 'TopComb.eq_of_continuousOn_int_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_continuousOn_int_mul

#check TopComb.arc_eq_range
/-- info: 'TopComb.arc_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arc_eq_range

#check TopComb.isPreconnected_arc
/-- info: 'TopComb.isPreconnected_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_arc

#check TopComb.IsHalfTurnFrame.sign_eq
/-- info: 'TopComb.IsHalfTurnFrame.sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfTurnFrame.sign_eq

#check TopComb.exists_eq_rotMap
/-- info: 'TopComb.exists_eq_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_rotMap

#check TopComb.isPreconnected_diameter
/-- info: 'TopComb.isPreconnected_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_diameter

#check TopComb.sigmaSpace_homotopicWith_id_or_neg
/-- info: 'TopComb.sigmaSpace_homotopicWith_id_or_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpace_homotopicWith_id_or_neg

#check TopComb.apply_sigmaBasePiece
/-- info: 'TopComb.apply_sigmaBasePiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_sigmaBasePiece

#check TopComb.sigmaSpace_not_homotopicWith_neg
/-- info: 'TopComb.sigmaSpace_not_homotopicWith_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpace_not_homotopicWith_neg

#check TopComb.card_selfEquivalenceClasses_sigmaSpace
/-- info: 'TopComb.card_selfEquivalenceClasses_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_selfEquivalenceClasses_sigmaSpace

#check TopComb.SpaceOver.IsSelfEquivalence.isEquivariantSelfHomeomorph
/-- info: 'TopComb.SpaceOver.IsSelfEquivalence.isEquivariantSelfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsSelfEquivalence.isEquivariantSelfHomeomorph

#check TopComb.SpaceOver.inducedFun_proj
/-- info: 'TopComb.SpaceOver.inducedFun_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.inducedFun_proj

#check TopComb.SpaceOver.proj_surjective
/-- info: 'TopComb.SpaceOver.proj_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.proj_surjective

#check TopComb.SpaceOver.continuous_inducedFun
/-- info: 'TopComb.SpaceOver.continuous_inducedFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.continuous_inducedFun

#check TopComb.SpaceOver.inducedHomeomorph_proj
/-- info: 'TopComb.SpaceOver.inducedHomeomorph_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.inducedHomeomorph_proj

#check TopComb.SpaceOver.inducedHomeomorph_eq
/-- info: 'TopComb.SpaceOver.inducedHomeomorph_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.inducedHomeomorph_eq

#check TopComb.diskOrbitStructure_apply
/-- info: 'TopComb.diskOrbitStructure_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_apply

#check TopComb.isEquivariantSelfHomeomorph_of_covers
/-- info: 'TopComb.isEquivariantSelfHomeomorph_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantSelfHomeomorph_of_covers

#check TopComb.exists_homotopicWith_overDisk
/-- info: 'TopComb.exists_homotopicWith_overDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopicWith_overDisk

#check TopComb.sigmaReflection_inl
/-- info: 'TopComb.sigmaReflection_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaReflection_inl

#check TopComb.sigmaReflection_inr
/-- info: 'TopComb.sigmaReflection_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaReflection_inr

#check TopComb.sigmaReflection_sigmaReflection
/-- info: 'TopComb.sigmaReflection_sigmaReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaReflection_sigmaReflection

#check TopComb.diskCoord_sigmaReflection
/-- info: 'TopComb.diskCoord_sigmaReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCoord_sigmaReflection

#check TopComb.proj_sigmaReflection
/-- info: 'TopComb.proj_sigmaReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_sigmaReflection

#check TopComb.homotopicWith_id_or_neg_of_degree_one
/-- info: 'TopComb.homotopicWith_id_or_neg_of_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_id_or_neg_of_degree_one

#check TopComb.circleDegree_inducedHomeomorph_or
/-- info: 'TopComb.circleDegree_inducedHomeomorph_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_inducedHomeomorph_or

#check TopComb.homotopicWith_sigmaReflection
/-- info: 'TopComb.homotopicWith_sigmaReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_sigmaReflection

#check TopComb.Cech.ActsBy.of_isOpenEmbedding
/-- info: 'TopComb.Cech.ActsBy.of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy.of_isOpenEmbedding

#check TopComb.Cech.ActsBy.of_homotopic
/-- info: 'TopComb.Cech.ActsBy.of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy.of_homotopic

#check TopComb.Cech.ActsBy.unique
/-- info: 'TopComb.Cech.ActsBy.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy.unique

#check TopComb.Cech.isOrientable_of_isOpenEmbedding
/-- info: 'TopComb.Cech.isOrientable_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_isOpenEmbedding

#check TopComb.isOpenEmbedding_of_isOpen_image
/-- info: 'TopComb.isOpenEmbedding_of_isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_of_isOpen_image

#check TopComb.SigmaSpace.tubePiece_fst
/-- info: 'TopComb.SigmaSpace.tubePiece_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_fst

#check TopComb.SigmaSpace.tubePiece_snd
/-- info: 'TopComb.SigmaSpace.tubePiece_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_snd

#check TopComb.SigmaSpace.tubePiece_snd_of_le
/-- info: 'TopComb.SigmaSpace.tubePiece_snd_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_snd_of_le

#check TopComb.SigmaSpace.tubePiece_snd_of_ge
/-- info: 'TopComb.SigmaSpace.tubePiece_snd_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_snd_of_ge

#check TopComb.SigmaSpace.tubePiece_mem
/-- info: 'TopComb.SigmaSpace.tubePiece_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_mem

#check TopComb.SigmaSpace.continuous_tubePiece
/-- info: 'TopComb.SigmaSpace.continuous_tubePiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_tubePiece

#check TopComb.SigmaSpace.shrinkTorus_fst
/-- info: 'TopComb.SigmaSpace.shrinkTorus_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.shrinkTorus_fst

#check TopComb.SigmaSpace.shrinkTorus_snd
/-- info: 'TopComb.SigmaSpace.shrinkTorus_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.shrinkTorus_snd

#check TopComb.SigmaSpace.norm_shrinkTorus_snd
/-- info: 'TopComb.SigmaSpace.norm_shrinkTorus_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.norm_shrinkTorus_snd

#check TopComb.SigmaSpace.shrinkTorus_one
/-- info: 'TopComb.SigmaSpace.shrinkTorus_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.shrinkTorus_one

#check TopComb.SigmaSpace.continuous_shrinkTorus
/-- info: 'TopComb.SigmaSpace.continuous_shrinkTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_shrinkTorus

#check TopComb.SigmaSpace.tubeChart_of_le
/-- info: 'TopComb.SigmaSpace.tubeChart_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubeChart_of_le

#check TopComb.SigmaSpace.normalize_val
/-- info: 'TopComb.SigmaSpace.normalize_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.normalize_val

#check TopComb.SigmaSpace.tubeChart_of_ge
/-- info: 'TopComb.SigmaSpace.tubeChart_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubeChart_of_ge

#check TopComb.SigmaSpace.continuous_tubeChart
/-- info: 'TopComb.SigmaSpace.continuous_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.continuous_tubeChart

#check TopComb.SigmaSpace.mem_sigmaTorus_of_inl_eq_inr
/-- info: 'TopComb.SigmaSpace.mem_sigmaTorus_of_inl_eq_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.mem_sigmaTorus_of_inl_eq_inr

#check TopComb.SigmaSpace.inl_injective
/-- info: 'TopComb.SigmaSpace.inl_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.inl_injective

#check TopComb.SigmaSpace.tubeChart_injective
/-- info: 'TopComb.SigmaSpace.tubeChart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubeChart_injective

#check TopComb.SigmaSpace.pieceTube_snd
/-- info: 'TopComb.SigmaSpace.pieceTube_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.pieceTube_snd

#check TopComb.SigmaSpace.norm_pieceTube_snd_le
/-- info: 'TopComb.SigmaSpace.norm_pieceTube_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.norm_pieceTube_snd_le

#check TopComb.SigmaSpace.tubePiece_pieceTube
/-- info: 'TopComb.SigmaSpace.tubePiece_pieceTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubePiece_pieceTube

#check TopComb.SigmaSpace.tubeChart_pieceTube
/-- info: 'TopComb.SigmaSpace.tubeChart_pieceTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.tubeChart_pieceTube

#check TopComb.SigmaSpace.exists_tubeChart_eq_inr
/-- info: 'TopComb.SigmaSpace.exists_tubeChart_eq_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.exists_tubeChart_eq_inr

#check TopComb.SigmaSpace.image_tubeChart_ball
/-- info: 'TopComb.SigmaSpace.image_tubeChart_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.image_tubeChart_ball

#check TopComb.SigmaSpace.isOpenEmbedding_tubeChart
/-- info: 'TopComb.SigmaSpace.isOpenEmbedding_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isOpenEmbedding_tubeChart

#check TopComb.SigmaSpace.compl_range_tubeChart
/-- info: 'TopComb.SigmaSpace.compl_range_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.compl_range_tubeChart

#check TopComb.SigmaSpace.isOpenEmbedding_swap_tubeChart
/-- info: 'TopComb.SigmaSpace.isOpenEmbedding_swap_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isOpenEmbedding_swap_tubeChart

#check TopComb.SigmaSpace.mem_range_tubeChart_or
/-- info: 'TopComb.SigmaSpace.mem_range_tubeChart_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.mem_range_tubeChart_or

#check TopComb.SigmaSpace.isLocallyEuclidean_sphere
/-- info: 'TopComb.SigmaSpace.isLocallyEuclidean_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isLocallyEuclidean_sphere

#check TopComb.SigmaSpace.isLocallyEuclidean
/-- info: 'TopComb.SigmaSpace.isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isLocallyEuclidean

#check TopComb.SigmaSpace.secondCountableTopology
/-- info: 'TopComb.SigmaSpace.secondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.secondCountableTopology

#check TopComb.SigmaSpace.connectedSpace_sphere
/-- info: 'TopComb.SigmaSpace.connectedSpace_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.connectedSpace_sphere

#check TopComb.SigmaSpace.preconnectedSpace
/-- info: 'TopComb.SigmaSpace.preconnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.preconnectedSpace

#check TopComb.SigmaSpace.isOrientable_sphere
/-- info: 'TopComb.SigmaSpace.isOrientable_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isOrientable_sphere

#check TopComb.SigmaSpace.isOrientable
/-- info: 'TopComb.SigmaSpace.isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isOrientable

#check TopComb.collarAngle_lower
/-- info: 'TopComb.collarAngle_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarAngle_lower

#check TopComb.collarRot_smul
/-- info: 'TopComb.collarRot_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarRot_smul

#check TopComb.halfDiskCoord_collarRot
/-- info: 'TopComb.halfDiskCoord_collarRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskCoord_collarRot

#check TopComb.continuous_collarRot
/-- info: 'TopComb.continuous_collarRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarRot

#check TopComb.collarRot_crossSection
/-- info: 'TopComb.collarRot_crossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarRot_crossSection

#check TopComb.collarRot_bijective
/-- info: 'TopComb.collarRot_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarRot_bijective

#check TopComb.sigmaPhi_zpow_eq_collarRot
/-- info: 'TopComb.sigmaPhi_zpow_eq_collarRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_eq_collarRot

#check TopComb.sigmaPsi_crossSection
/-- info: 'TopComb.sigmaPsi_crossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPsi_crossSection

#check TopComb.planeRotation_flip_rotation
/-- info: 'TopComb.planeRotation_flip_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_flip_rotation

#check TopComb.collarRot_sigmaPsi_collarRot
/-- info: 'TopComb.collarRot_sigmaPsi_collarRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarRot_sigmaPsi_collarRot

#check TopComb.linearScale_pos
/-- info: 'TopComb.linearScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearScale_pos

#check TopComb.linearScale_sq
/-- info: 'TopComb.linearScale_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearScale_sq

#check TopComb.continuous_linearScale
/-- info: 'TopComb.continuous_linearScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_linearScale

#check TopComb.linearScale_neg
/-- info: 'TopComb.linearScale_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearScale_neg

#check TopComb.inner_linearVec
/-- info: 'TopComb.inner_linearVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_linearVec

#check TopComb.norm_linearVec_sq
/-- info: 'TopComb.norm_linearVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_linearVec_sq

#check TopComb.linearPiece_fst
/-- info: 'TopComb.linearPiece_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearPiece_fst

#check TopComb.linearPiece_snd
/-- info: 'TopComb.linearPiece_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearPiece_snd

#check TopComb.continuous_linearHeight
/-- info: 'TopComb.continuous_linearHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_linearHeight

#check TopComb.inner_linearPiece
/-- info: 'TopComb.inner_linearPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_linearPiece

#check TopComb.norm_linearPiece_sq
/-- info: 'TopComb.norm_linearPiece_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_linearPiece_sq

#check TopComb.linearPiece_mem_iff
/-- info: 'TopComb.linearPiece_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearPiece_mem_iff

#check TopComb.continuous_linearPiece
/-- info: 'TopComb.continuous_linearPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_linearPiece

#check TopComb.linearVec_neg
/-- info: 'TopComb.linearVec_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearVec_neg

#check TopComb.linearPiece_neg
/-- info: 'TopComb.linearPiece_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearPiece_neg

#check TopComb.linearHeight_neg
/-- info: 'TopComb.linearHeight_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearHeight_neg

#check TopComb.eq_of_linearPiece_eq
/-- info: 'TopComb.eq_of_linearPiece_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_linearPiece_eq

#check TopComb.exists_linearPiece_eq
/-- info: 'TopComb.exists_linearPiece_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearPiece_eq

#check TopComb.linearChart_of_le
/-- info: 'TopComb.linearChart_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearChart_of_le

#check TopComb.linearChart_of_ge
/-- info: 'TopComb.linearChart_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearChart_of_ge

#check TopComb.continuous_linearChart
/-- info: 'TopComb.continuous_linearChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_linearChart

#check TopComb.diskCoord_linearChart_re
/-- info: 'TopComb.diskCoord_linearChart_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCoord_linearChart_re

#check TopComb.linearChart_injective
/-- info: 'TopComb.linearChart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearChart_injective

#check TopComb.image_linearChart_ball
/-- info: 'TopComb.image_linearChart_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_linearChart_ball

#check TopComb.isOpenEmbedding_linearChart
/-- info: 'TopComb.isOpenEmbedding_linearChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_linearChart

#check TopComb.rotMap_sigmaReflection_linearChart
/-- info: 'TopComb.rotMap_sigmaReflection_linearChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotMap_sigmaReflection_linearChart

#check TopComb.bumpAngle_lower_of_le
/-- info: 'TopComb.bumpAngle_lower_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bumpAngle_lower_of_le

#check TopComb.bumpAngle_of_im_eq_zero
/-- info: 'TopComb.bumpAngle_of_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bumpAngle_of_im_eq_zero

#check TopComb.exists_equivariantHomeomorph_rotMap
/-- info: 'TopComb.exists_equivariantHomeomorph_rotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_rotMap

#check TopComb.actsBy_sigmaNeg
/-- info: 'TopComb.actsBy_sigmaNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_sigmaNeg

#check TopComb.actsBy_prod_neg
/-- info: 'TopComb.actsBy_prod_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_prod_neg

#check TopComb.actsBy_sigmaReflection
/-- info: 'TopComb.actsBy_sigmaReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_sigmaReflection

#check TopComb.SigmaSpace.connectedSpace
/-- info: 'TopComb.SigmaSpace.connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.connectedSpace

#check TopComb.actsBy_one_sigmaReflection_iff
/-- info: 'TopComb.actsBy_one_sigmaReflection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_one_sigmaReflection_iff

#check TopComb.actsBy_one_of_degree_one
/-- info: 'TopComb.actsBy_one_of_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_one_of_degree_one

#check TopComb.actsBy_one_of_isSelfEquivalence
/-- info: 'TopComb.actsBy_one_of_isSelfEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_one_of_isSelfEquivalence

#check TopComb.actsBy_of_degree_neg_one
/-- info: 'TopComb.actsBy_of_degree_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actsBy_of_degree_neg_one

#check TopComb.exists_orientationReversing_iff
/-- info: 'TopComb.exists_orientationReversing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orientationReversing_iff
