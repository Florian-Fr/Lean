module

public import TopComb.TransformationGroups.KnotSpaceGram
public import TopComb.TransformationGroups.KnotSpaceModel
public import TopComb.TransformationGroups.KnotSpaceClass
public import TopComb.TransformationGroups.KnotSpaceCollar
public import TopComb.TransformationGroups.KnotSpaceExhaust
public import TopComb.TransformationGroups.KnotSpaceCircle
public import TopComb.TransformationGroups.KnotSpaceHomology
public import TopComb.TransformationGroups.KnotSpaceAmenable
public import TopComb.TransformationGroups.KnotSpaceLocal
public import TopComb.TransformationGroups.KnotSpaceFlat
public import TopComb.TransformationGroups.KnotSpaceRep
public import TopComb.TransformationGroups.KnotSpaceChart
public import TopComb.TransformationGroups.KnotSpaceConverse
public import TopComb.TransformationGroups.KnotSpaceReflections
public import TopComb.TransformationGroups.KnotSpaceSimplyConnected
public import TopComb.TransformationGroups.KnotSpaceFundamental
public import TopComb.TransformationGroups.KnotSpacePoints
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.TransformationGroups.KnotSpacePush
public import TopComb.TransformationGroups.KnotSpaceTransitive
public import TopComb.TransformationGroups.KnotSpaceHalfBall
public import TopComb.TransformationGroups.KnotSpaceTransfer
public import TopComb.TransformationGroups.KnotSpaceHalfBallSlice
public import TopComb.TransformationGroups.KnotSpaceDisk
public import TopComb.TransformationGroups.KnotSpaceHalfBallInvariant
public import TopComb.TransformationGroups.KnotSpaceHalfBallTheorem

/-! # Axiom audit of the library: orthogonal group spaces over contractible manifolds

Prints the public definitions and theorems of `TopComb.TransformationGroups.KnotSpace*` and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/KnotSpaces.lean`. -/

#check TopComb.FramePair

/-- info: 'TopComb.FramePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramePair

#check TopComb.pairGram

/-- info: 'TopComb.pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram

#check TopComb.continuous_pairGram

/-- info: 'TopComb.continuous_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairGram

#check TopComb.gramCone

/-- info: 'TopComb.gramCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramCone

#check TopComb.isClosed_gramCone

/-- info: 'TopComb.isClosed_gramCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_gramCone

#check TopComb.pairGram_mem

/-- info: 'TopComb.pairGram_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_mem

#check TopComb.pairGram_smul

/-- info: 'TopComb.pairGram_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_smul

#check TopComb.exists_smul_eq_of_pairGram_eq

/-- info: 'TopComb.exists_smul_eq_of_pairGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_pairGram_eq

#check TopComb.frameRight

/-- info: 'TopComb.frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight

#check TopComb.frameRight_smul

/-- info: 'TopComb.frameRight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_smul

#check TopComb.continuous_frameRight

/-- info: 'TopComb.continuous_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frameRight

#check TopComb.frameRight_frameRight

/-- info: 'TopComb.frameRight_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_frameRight

#check TopComb.frameRight_one

/-- info: 'TopComb.frameRight_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_one

#check TopComb.frameRight_inverse

/-- info: 'TopComb.frameRight_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_inverse

#check TopComb.pairGram_frameRight

/-- info: 'TopComb.pairGram_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_frameRight

#check TopComb.stabilizer_le_stabilizer_frameRight

/-- info: 'TopComb.stabilizer_le_stabilizer_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_le_stabilizer_frameRight

#check TopComb.stabilizer_frameRight

/-- info: 'TopComb.stabilizer_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_frameRight

#check TopComb.rootA

/-- info: 'TopComb.rootA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootA

#check TopComb.rootB

/-- info: 'TopComb.rootB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootB

#check TopComb.four_mul_rootA_sq

/-- info: 'TopComb.four_mul_rootA_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.four_mul_rootA_sq

#check TopComb.rootA_pos

/-- info: 'TopComb.rootA_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootA_pos

#check TopComb.rootA_mul_rootB

/-- info: 'TopComb.rootA_mul_rootB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootA_mul_rootB

#check TopComb.four_mul_normSq_rootB

/-- info: 'TopComb.four_mul_normSq_rootB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.four_mul_normSq_rootB

#check TopComb.continuous_rootA

/-- info: 'TopComb.continuous_rootA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rootA

#check TopComb.continuousOn_rootB

/-- info: 'TopComb.continuousOn_rootB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_rootB

#check TopComb.basePair

/-- info: 'TopComb.basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basePair

#check TopComb.pairGram_basePair

/-- info: 'TopComb.pairGram_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_basePair

#check TopComb.gramSection

/-- info: 'TopComb.gramSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSection

#check TopComb.pairGram_gramSection

/-- info: 'TopComb.pairGram_gramSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_gramSection

#check TopComb.continuousOn_gramSection

/-- info: 'TopComb.continuousOn_gramSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_gramSection

#check TopComb.range_pairGram

/-- info: 'TopComb.range_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_pairGram

#check TopComb.stabilizer_basePair

/-- info: 'TopComb.stabilizer_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_basePair

#check TopComb.coneStructure

/-- info: 'TopComb.coneStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneStructure

#check TopComb.coneStructure_zero

/-- info: 'TopComb.coneStructure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneStructure_zero

#check TopComb.coneStructure_boundary

/-- info: 'TopComb.coneStructure_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneStructure_boundary

#check TopComb.coneStructure_interior

/-- info: 'TopComb.coneStructure_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneStructure_interior

#check TopComb.snd_frameRight_eq_zero

/-- info: 'TopComb.snd_frameRight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snd_frameRight_eq_zero

#check TopComb.exists_eq_norm_mul_sq

/-- info: 'TopComb.exists_eq_norm_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_norm_mul_sq

#check TopComb.orbitTypeOf_framePair

/-- info: 'TopComb.orbitTypeOf_framePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_framePair

#check TopComb.isProperMap_pairGram

/-- info: 'TopComb.isProperMap_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_pairGram

#check TopComb.gramHomeomorph

/-- info: 'TopComb.gramHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramHomeomorph

#check TopComb.coe_gramHomeomorph_mk

/-- info: 'TopComb.coe_gramHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_gramHomeomorph_mk

#check TopComb.orbitStructure_eq_coneStructure

/-- info: 'TopComb.orbitStructure_eq_coneStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitStructure_eq_coneStructure

#check TopComb.gramOrbitMap

/-- info: 'TopComb.gramOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramOrbitMap

#check TopComb.GramSpace

/-- info: 'TopComb.GramSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace

#check TopComb.GramSpace.pairGram_snd

/-- info: 'TopComb.GramSpace.pairGram_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.pairGram_snd

#check TopComb.GramSpace.mk

/-- info: 'TopComb.GramSpace.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.mk

#check TopComb.GramSpace.continuous_mk

/-- info: 'TopComb.GramSpace.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.continuous_mk

#check TopComb.gramSpaceOver

/-- info: 'TopComb.gramSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver

#check TopComb.gramSpaceOver_proj

/-- info: 'TopComb.gramSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_proj

#check TopComb.equivalent_gramSpaceOver

/-- info: 'TopComb.equivalent_gramSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_gramSpaceOver

#check TopComb.gramSpaceOver_equivalent_of_homotopy

/-- info: 'TopComb.gramSpaceOver_equivalent_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_equivalent_of_homotopy

#check TopComb.gramSpaceOver_equivalent_of_angle

/-- info: 'TopComb.gramSpaceOver_equivalent_of_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_equivalent_of_angle

#check TopComb.gramSpaceOver_equivalent_of_rotation

/-- info: 'TopComb.gramSpaceOver_equivalent_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_equivalent_of_rotation

#check TopComb.gramSpaceOver_equivalent_conj

/-- info: 'TopComb.gramSpaceOver_equivalent_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_equivalent_conj

#check TopComb.exists_exp_mul_eq_of_homotopic

/-- info: 'TopComb.exists_exp_mul_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exp_mul_eq_of_homotopic

#check TopComb.homotopic_of_exp_mul_eq

/-- info: 'TopComb.homotopic_of_exp_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_exp_mul_eq

#check TopComb.exists_exp_eq_of_contractible

/-- info: 'TopComb.exists_exp_eq_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exp_eq_of_contractible

#check TopComb.knotStructure

/-- info: 'TopComb.knotStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.knotStructure

#check TopComb.IsGramFamily

/-- info: 'TopComb.IsGramFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGramFamily

#check TopComb.IsGramFamily.knotStructure_eq

/-- info: 'TopComb.IsGramFamily.knotStructure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGramFamily.knotStructure_eq

#check TopComb.gramAngle

/-- info: 'TopComb.gramAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramAngle

#check TopComb.coe_gramAngle

/-- info: 'TopComb.coe_gramAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_gramAngle

#check TopComb.IsGramFamily.snd_eq

/-- info: 'TopComb.IsGramFamily.snd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGramFamily.snd_eq

#check TopComb.conjFamily

/-- info: 'TopComb.conjFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjFamily

#check TopComb.IsGramFamily.conj

/-- info: 'TopComb.IsGramFamily.conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGramFamily.conj

#check TopComb.gramAngle_conj

/-- info: 'TopComb.gramAngle_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramAngle_conj

#check TopComb.smul_mem_gramCone

/-- info: 'TopComb.smul_mem_gramCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_gramCone

#check TopComb.exists_isGramFamily

/-- info: 'TopComb.exists_isGramFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGramFamily

#check TopComb.gramSpaceOver_equivalent_of_homotopic

/-- info: 'TopComb.gramSpaceOver_equivalent_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_equivalent_of_homotopic

#check TopComb.planeCoeff

/-- info: 'TopComb.planeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoeff

#check TopComb.continuous_planeCoeff

/-- info: 'TopComb.continuous_planeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeCoeff

#check TopComb.basePair_eq

/-- info: 'TopComb.basePair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basePair_eq

#check TopComb.frameRight_planeCoeff

/-- info: 'TopComb.frameRight_planeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_planeCoeff

#check TopComb.planeCoeff_frameRight

/-- info: 'TopComb.planeCoeff_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoeff_frameRight

#check TopComb.eq_mul_conj_of_stabilizer_le

/-- info: 'TopComb.eq_mul_conj_of_stabilizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_mul_conj_of_stabilizer_le

#check TopComb.frameRight_stabilizer_two

/-- info: 'TopComb.frameRight_stabilizer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_stabilizer_two

#check TopComb.homotopic_of_gramSpaceOver_equivalent

/-- info: 'TopComb.homotopic_of_gramSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_gramSpaceOver_equivalent

#check TopComb.BoundaryCollar.maxIcc

/-- info: 'TopComb.BoundaryCollar.maxIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.maxIcc

#check TopComb.BoundaryCollar.pushTo

/-- info: 'TopComb.BoundaryCollar.pushTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushTo

#check TopComb.BoundaryCollar.pushTo_apply

/-- info: 'TopComb.BoundaryCollar.pushTo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushTo_apply

#check TopComb.BoundaryCollar.pushTo_of_notMem

/-- info: 'TopComb.BoundaryCollar.pushTo_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushTo_of_notMem

#check TopComb.BoundaryCollar.continuous_pushTo

/-- info: 'TopComb.BoundaryCollar.continuous_pushTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.continuous_pushTo

#check TopComb.BoundaryCollar.pushTo_zero

/-- info: 'TopComb.BoundaryCollar.pushTo_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushTo_zero

#check TopComb.BoundaryCollar.bottom_eq

/-- info: 'TopComb.BoundaryCollar.bottom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottom_eq

#check TopComb.BoundaryCollar.pushTo_eq_bottom

/-- info: 'TopComb.BoundaryCollar.pushTo_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushTo_eq_bottom

#check TopComb.BoundaryCollar.contractibleSpace_compl

/-- info: 'TopComb.BoundaryCollar.contractibleSpace_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.contractibleSpace_compl

#check TopComb.BoundaryCollar.scaleIcc

/-- info: 'TopComb.BoundaryCollar.scaleIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.scaleIcc

#check TopComb.BoundaryCollar.scale_pos

/-- info: 'TopComb.BoundaryCollar.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.scale_pos

#check TopComb.BoundaryCollar.isEmbedding_scaleIcc

/-- info: 'TopComb.BoundaryCollar.isEmbedding_scaleIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isEmbedding_scaleIcc

#check TopComb.BoundaryCollar.range_scaleIcc_image

/-- info: 'TopComb.BoundaryCollar.range_scaleIcc_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.range_scaleIcc_image

#check TopComb.BoundaryCollar.delete

/-- info: 'TopComb.BoundaryCollar.delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.delete

#check TopComb.BoundaryCollar.delete_bottom

/-- info: 'TopComb.BoundaryCollar.delete_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.delete_bottom

#check TopComb.BoundaryCollar.exists_eq_zero_iff

/-- info: 'TopComb.BoundaryCollar.exists_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_eq_zero_iff

#check TopComb.rampFrame

/-- info: 'TopComb.rampFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampFrame

#check TopComb.rampFrame_mkCyl

/-- info: 'TopComb.rampFrame_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampFrame_mkCyl

#check TopComb.rampCollarFrame

/-- info: 'TopComb.rampCollarFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampCollarFrame

#check TopComb.rampCollarFrame_mk

/-- info: 'TopComb.rampCollarFrame_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampCollarFrame_mk

#check TopComb.columnPair

/-- info: 'TopComb.columnPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.columnPair

#check TopComb.continuous_columnPair

/-- info: 'TopComb.continuous_columnPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_columnPair

#check TopComb.columnPair_mul

/-- info: 'TopComb.columnPair_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.columnPair_mul

#check TopComb.transpose_mul_self_apply

/-- info: 'TopComb.transpose_mul_self_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_mul_self_apply

#check TopComb.pairGram_columnPair_fst

/-- info: 'TopComb.pairGram_columnPair_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_columnPair_fst

#check TopComb.pairGram_columnPair_det

/-- info: 'TopComb.pairGram_columnPair_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_columnPair_det

#check TopComb.pairGram_columnPair_congr

/-- info: 'TopComb.pairGram_columnPair_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_columnPair_congr

#check TopComb.trace_det_ramp

/-- info: 'TopComb.trace_det_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_det_ramp

#check TopComb.isProper_of_connected

/-- info: 'TopComb.isProper_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProper_of_connected

#check TopComb.exists_gram_descend

/-- info: 'TopComb.exists_gram_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gram_descend

#check TopComb.exists_framePair_map

/-- info: 'TopComb.exists_framePair_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_framePair_map

#check TopComb.pairGram_smul_real

/-- info: 'TopComb.pairGram_smul_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_smul_real

#check TopComb.exists_gramSpaceOver_equivalent

/-- info: 'TopComb.exists_gramSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gramSpaceOver_equivalent

#check TopComb.degreeHom

/-- info: 'TopComb.degreeHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeHom

#check TopComb.degreeHom_mk

/-- info: 'TopComb.degreeHom_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeHom_mk

#check TopComb.loopHomology

/-- info: 'TopComb.loopHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology

#check TopComb.singularHomologyMap_loopHomology

/-- info: 'TopComb.singularHomologyMap_loopHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyMap_loopHomology

#check TopComb.exists_loopHomology_eq

/-- info: 'TopComb.exists_loopHomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_loopHomology_eq

#check TopComb.circleHomologyDegree

/-- info: 'TopComb.circleHomologyDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleHomologyDegree

#check TopComb.circleHomologyDegree_loopHomology

/-- info: 'TopComb.circleHomologyDegree_loopHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleHomologyDegree_loopHomology

#check TopComb.circlePairing

/-- info: 'TopComb.circlePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing

#check TopComb.circlePairing_apply

/-- info: 'TopComb.circlePairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_apply

#check TopComb.circlePairing_loopHomology

/-- info: 'TopComb.circlePairing_loopHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_loopHomology

#check TopComb.circlePairing_map

/-- info: 'TopComb.circlePairing_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_map

#check TopComb.circlePairing_congr

/-- info: 'TopComb.circlePairing_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_congr

#check TopComb.circlePairing_mul

/-- info: 'TopComb.circlePairing_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_mul

#check TopComb.circlePairing_inv

/-- info: 'TopComb.circlePairing_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_inv

#check TopComb.exists_circlePairing_generator

/-- info: 'TopComb.exists_circlePairing_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circlePairing_generator

#check TopComb.exists_loop_lift

/-- info: 'TopComb.exists_loop_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_loop_lift

#check TopComb.exists_exp_eq_of_degree_eq_zero

/-- info: 'TopComb.exists_exp_eq_of_degree_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exp_eq_of_degree_eq_zero

#check TopComb.circlePairing_eq_iff_homotopic

/-- info: 'TopComb.circlePairing_eq_iff_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePairing_eq_iff_homotopic

#check TopComb.sheetValue

/-- info: 'TopComb.sheetValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sheetValue

#check TopComb.sheetValue_eq

/-- info: 'TopComb.sheetValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sheetValue_eq

#check TopComb.exists_equivariant_real

/-- info: 'TopComb.exists_equivariant_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_real

#check TopComb.exists_circlePairing_eq

/-- info: 'TopComb.exists_circlePairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circlePairing_eq

#check TopComb.zerothHom

/-- info: 'TopComb.zerothHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zerothHom

#check TopComb.zerothHom_pointClass

/-- info: 'TopComb.zerothHom_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zerothHom_pointClass

#check TopComb.zeroth_addHom_ext

/-- info: 'TopComb.zeroth_addHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroth_addHom_ext

#check TopComb.pathConnectedSpace_of_zeroth

/-- info: 'TopComb.pathConnectedSpace_of_zeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathConnectedSpace_of_zeroth

#check TopComb.subsingleton_cohomology_of_contractible

/-- info: 'TopComb.subsingleton_cohomology_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_of_contractible

#check TopComb.BoundaryCollar.contractibleSpace_interior

/-- info: 'TopComb.BoundaryCollar.contractibleSpace_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.contractibleSpace_interior

#check TopComb.BoundaryCollar.isClosed_range_bottom

/-- info: 'TopComb.BoundaryCollar.isClosed_range_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosed_range_bottom

#check TopComb.BoundaryCollar.bottomHomeomorph

/-- info: 'TopComb.BoundaryCollar.bottomHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottomHomeomorph

#check TopComb.BoundaryCollar.exists_interior_duality

/-- info: 'TopComb.BoundaryCollar.exists_interior_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_interior_duality

#check TopComb.BoundaryCollar.exists_boundary_iso

/-- info: 'TopComb.BoundaryCollar.exists_boundary_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_boundary_iso

#check TopComb.BoundaryCollar.subsingleton_cohomology_boundary

/-- info: 'TopComb.BoundaryCollar.subsingleton_cohomology_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.subsingleton_cohomology_boundary

#check TopComb.BoundaryCollar.exists_top_iso

/-- info: 'TopComb.BoundaryCollar.exists_top_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_top_iso

#check TopComb.BoundaryCollar.pathConnectedSpace_compl

/-- info: 'TopComb.BoundaryCollar.pathConnectedSpace_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pathConnectedSpace_compl

#check TopComb.BoundaryCollar.knotMeridian

/-- info: 'TopComb.BoundaryCollar.knotMeridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.knotMeridian

#check TopComb.BoundaryCollar.exists_meridian_iso

/-- info: 'TopComb.BoundaryCollar.exists_meridian_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_iso

#check TopComb.BoundaryCollar.exists_meridian_surjective

/-- info: 'TopComb.BoundaryCollar.exists_meridian_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_surjective

#check TopComb.BoundaryCollar.homotopic_iff_meridian

/-- info: 'TopComb.BoundaryCollar.homotopic_iff_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.homotopic_iff_meridian

#check TopComb.BoundaryCollar.exists_meridian_values

/-- info: 'TopComb.BoundaryCollar.exists_meridian_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_values

#check TopComb.BoundaryCollar.isLocallyConstant_circlePairing_meridian

/-- info: 'TopComb.BoundaryCollar.isLocallyConstant_circlePairing_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallyConstant_circlePairing_meridian

#check TopComb.BoundaryCollar.bottom_bottomHomeomorph_symm

/-- info: 'TopComb.BoundaryCollar.bottom_bottomHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottom_bottomHomeomorph_symm

#check TopComb.BoundaryCollar.complHomeomorph

/-- info: 'TopComb.BoundaryCollar.complHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.complHomeomorph

#check TopComb.BoundaryCollar.knotAngle

/-- info: 'TopComb.BoundaryCollar.knotAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.knotAngle

#check TopComb.BoundaryCollar.knotAngle_homotopic_iff

/-- info: 'TopComb.BoundaryCollar.knotAngle_homotopic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.knotAngle_homotopic_iff

#check TopComb.BoundaryCollar.knotAngle_homotopic_inv_iff

/-- info: 'TopComb.BoundaryCollar.knotAngle_homotopic_inv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.knotAngle_homotopic_inv_iff

#check TopComb.BoundaryCollar.knotDegree

/-- info: 'TopComb.BoundaryCollar.knotDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.knotDegree

#check TopComb.BoundaryCollar.gramSpaceOver_equivalent_iff

/-- info: 'TopComb.BoundaryCollar.gramSpaceOver_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.gramSpaceOver_equivalent_iff

#check TopComb.BoundaryCollar.exists_knotAngle_eq

/-- info: 'TopComb.BoundaryCollar.exists_knotAngle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_knotAngle_eq

#check TopComb.BoundaryCollar.exists_gramFamily_values

/-- info: 'TopComb.BoundaryCollar.exists_gramFamily_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_gramFamily_values

#check TopComb.BoundaryCollar.IsAmenable

/-- info: 'TopComb.BoundaryCollar.IsAmenable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.IsAmenable

#check TopComb.BoundaryCollar.isAmenable_iff

/-- info: 'TopComb.BoundaryCollar.isAmenable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isAmenable_iff

#check TopComb.BoundaryCollar.exists_amenable_classes

/-- info: 'TopComb.BoundaryCollar.exists_amenable_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_amenable_classes

#check TopComb.ModelSpace

/-- info: 'TopComb.ModelSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ModelSpace

#check TopComb.ModelSpace.smul_def

/-- info: 'TopComb.ModelSpace.smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ModelSpace.smul_def

#check TopComb.ModelSpace.isLocallySmooth

/-- info: 'TopComb.ModelSpace.isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ModelSpace.isLocallySmooth

#check TopComb.GramSpace.baseMap

/-- info: 'TopComb.GramSpace.baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.baseMap

#check TopComb.GramSpace.isOpenEmbedding_baseMap

/-- info: 'TopComb.GramSpace.isOpenEmbedding_baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isOpenEmbedding_baseMap

#check TopComb.GramSpace.modelMap

/-- info: 'TopComb.GramSpace.modelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.modelMap

#check TopComb.GramSpace.isOpenEmbedding_modelMap

/-- info: 'TopComb.GramSpace.isOpenEmbedding_modelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isOpenEmbedding_modelMap

#check TopComb.isGramFamily_model

/-- info: 'TopComb.isGramFamily_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGramFamily_model

#check TopComb.IsGramFamily.comap

/-- info: 'TopComb.IsGramFamily.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGramFamily.comap

#check TopComb.exists_isLinearSlice_gramSpace

/-- info: 'TopComb.exists_isLinearSlice_gramSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLinearSlice_gramSpace

#check TopComb.IsLocallyFlatAt

/-- info: 'TopComb.IsLocallyFlatAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyFlatAt

#check TopComb.HalfOpen

/-- info: 'TopComb.HalfOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfOpen

#check TopComb.gramConeHomeomorph

/-- info: 'TopComb.gramConeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramConeHomeomorph

#check TopComb.gramConeHomeomorph_fst

/-- info: 'TopComb.gramConeHomeomorph_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramConeHomeomorph_fst

#check TopComb.gramConeHomeomorph_snd_eq_zero

/-- info: 'TopComb.gramConeHomeomorph_snd_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramConeHomeomorph_snd_eq_zero

#check TopComb.BoundaryCollar.openCollar

/-- info: 'TopComb.BoundaryCollar.openCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.openCollar

#check TopComb.BoundaryCollar.isOpenEmbedding_openCollar

/-- info: 'TopComb.BoundaryCollar.isOpenEmbedding_openCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isOpenEmbedding_openCollar

#check TopComb.BoundaryCollar.openCollar_mem_range

/-- info: 'TopComb.BoundaryCollar.openCollar_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.openCollar_mem_range

#check TopComb.BoundaryCollar.openCollar_eq_bottom

/-- info: 'TopComb.BoundaryCollar.openCollar_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.openCollar_eq_bottom

#check TopComb.BoundaryCollar.coneChart

/-- info: 'TopComb.BoundaryCollar.coneChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.coneChart

#check TopComb.BoundaryCollar.isOpenEmbedding_coneChart

/-- info: 'TopComb.BoundaryCollar.isOpenEmbedding_coneChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isOpenEmbedding_coneChart

#check TopComb.BoundaryCollar.coneChart_mem_range

/-- info: 'TopComb.BoundaryCollar.coneChart_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.coneChart_mem_range

#check TopComb.BoundaryCollar.coneChart_eq_bottom

/-- info: 'TopComb.BoundaryCollar.coneChart_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.coneChart_eq_bottom

#check TopComb.BoundaryCollar.coneChart_mem_image

/-- info: 'TopComb.BoundaryCollar.coneChart_mem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.coneChart_mem_image

#check TopComb.homotopic_circle_of_contractible

/-- info: 'TopComb.homotopic_circle_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_circle_of_contractible

#check TopComb.exists_chart_at

/-- info: 'TopComb.exists_chart_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chart_at

#check TopComb.BoundaryCollar.exists_isLinearSlice_interior

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_interior

#check TopComb.BoundaryCollar.exists_isLinearSlice_boundary

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_boundary

#check TopComb.BoundaryCollar.exists_isLinearSlice_flat

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_flat

#check TopComb.SpaceOver.Equivalent.exists_isLinearSlice

/-- info: 'TopComb.SpaceOver.Equivalent.exists_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.exists_isLinearSlice

#check TopComb.BoundaryCollar.exists_isLinearSlice_of_notMem

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_of_notMem

#check TopComb.BoundaryCollar.isUnit_knotDegree_iff

/-- info: 'TopComb.BoundaryCollar.isUnit_knotDegree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isUnit_knotDegree_iff

#check TopComb.BoundaryCollar.exists_isLinearSlice_of_isLocallyFlatAt

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_of_isLocallyFlatAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_of_isLocallyFlatAt

#check TopComb.eq_zero_of_eq_neg_self

/-- info: 'TopComb.eq_zero_of_eq_neg_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_eq_neg_self

#check TopComb.eq_cos_add_sin_of_fourier

/-- info: 'TopComb.eq_cos_add_sin_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_cos_add_sin_of_fourier

#check TopComb.IsPairRep

/-- info: 'TopComb.IsPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep

#check TopComb.IsPairRep.fixed_of_rotation

/-- info: 'TopComb.IsPairRep.fixed_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.fixed_of_rotation

#check TopComb.IsPairRep.fixed_of_flip

/-- info: 'TopComb.IsPairRep.fixed_of_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.fixed_of_flip

#check TopComb.IsPairRep.rotation

/-- info: 'TopComb.IsPairRep.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.rotation

#check TopComb.fixedVectors

/-- info: 'TopComb.fixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedVectors

#check TopComb.oddVectors

/-- info: 'TopComb.oddVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddVectors

#check TopComb.mem_fixedVectors

/-- info: 'TopComb.mem_fixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedVectors

#check TopComb.mem_oddVectors

/-- info: 'TopComb.mem_oddVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_oddVectors

#check TopComb.oddVectors_fixed_two

/-- info: 'TopComb.oddVectors_fixed_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddVectors_fixed_two

#check TopComb.planeRotation_pi_mul_self

/-- info: 'TopComb.planeRotation_pi_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_pi_mul_self

#check TopComb.IsPairRep.add_rotation_mem

/-- info: 'TopComb.IsPairRep.add_rotation_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.add_rotation_mem

#check TopComb.IsPairRep.sub_rotation_mem

/-- info: 'TopComb.IsPairRep.sub_rotation_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.sub_rotation_mem

#check TopComb.exists_smul_mem_plane

/-- info: 'TopComb.exists_smul_mem_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_mem_plane

#check TopComb.exists_eq_smul_sigmaE0

/-- info: 'TopComb.exists_eq_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_smul_sigmaE0

#check TopComb.IsPairRep.exists_map

/-- info: 'TopComb.IsPairRep.exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.exists_map

#check TopComb.exists_smul_reflection

/-- info: 'TopComb.exists_smul_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_reflection

#check TopComb.IsPairRep.eq_top

/-- info: 'TopComb.IsPairRep.eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.eq_top

#check TopComb.IsPairRep.exists_equiv

/-- info: 'TopComb.IsPairRep.exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.exists_equiv

#check TopComb.norm_pairGram_eq_iff

/-- info: 'TopComb.norm_pairGram_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_pairGram_eq_iff

#check TopComb.pairGram_fst_eq_zero_iff

/-- info: 'TopComb.pairGram_fst_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_fst_eq_zero_iff

#check TopComb.GramChart

/-- info: 'TopComb.GramChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart

#check TopComb.GramChart.isPairRep

/-- info: 'TopComb.GramChart.isPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.isPairRep

#check TopComb.GramChart.base_mem_iff

/-- info: 'TopComb.GramChart.base_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.base_mem_iff

#check TopComb.GramChart.base_mem_boundary_iff

/-- info: 'TopComb.GramChart.base_mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.base_mem_boundary_iff

#check TopComb.rep_inv_apply

/-- info: 'TopComb.rep_inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rep_inv_apply

#check TopComb.rep_mul_apply

/-- info: 'TopComb.rep_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rep_mul_apply

#check TopComb.GramChart.base_rep

/-- info: 'TopComb.GramChart.base_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.base_rep

#check TopComb.GramChart.isClosed_saturation

/-- info: 'TopComb.GramChart.isClosed_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.isClosed_saturation

#check TopComb.lineVectors

/-- info: 'TopComb.lineVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineVectors

#check TopComb.fixedVectors_le_lineVectors

/-- info: 'TopComb.fixedVectors_le_lineVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedVectors_le_lineVectors

#check TopComb.rep_pi_mem

/-- info: 'TopComb.rep_pi_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rep_pi_mem

#check TopComb.GramChart.eq_or_eq_of_base_eq

/-- info: 'TopComb.GramChart.eq_or_eq_of_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.eq_or_eq_of_base_eq

#check TopComb.GramChart.finrank_fixedVectors

/-- info: 'TopComb.GramChart.finrank_fixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.finrank_fixedVectors

#check TopComb.GramChart.finrank_lineVectors

/-- info: 'TopComb.GramChart.finrank_lineVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.finrank_lineVectors

#check TopComb.GramChart.finrank_add

/-- info: 'TopComb.GramChart.finrank_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.finrank_add

#check TopComb.GramChart.finrank_oddVectors

/-- info: 'TopComb.GramChart.finrank_oddVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.finrank_oddVectors

#check TopComb.pairGram_zero

/-- info: 'TopComb.pairGram_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_zero

#check TopComb.isOpenQuotientMap_pairGram

/-- info: 'TopComb.isOpenQuotientMap_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_pairGram

#check TopComb.exists_homeomorph_prod

/-- info: 'TopComb.exists_homeomorph_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_prod

#check TopComb.GramChart.exists_homeomorph

/-- info: 'TopComb.GramChart.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.exists_homeomorph

#check TopComb.GramChart.exists_coneChart

/-- info: 'TopComb.GramChart.exists_coneChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramChart.exists_coneChart

#check TopComb.contractibleSpace_cone_ne_zero

/-- info: 'TopComb.contractibleSpace_cone_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_cone_ne_zero

#check TopComb.isPreconnected_cone_interior

/-- info: 'TopComb.isPreconnected_cone_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_cone_interior

#check TopComb.homotopic_of_coneChart

/-- info: 'TopComb.homotopic_of_coneChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_coneChart

#check TopComb.IsSlice.isOpen_of_fixed

/-- info: 'TopComb.IsSlice.isOpen_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpen_of_fixed

#check TopComb.exists_gramChart

/-- info: 'TopComb.exists_gramChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gramChart

#check TopComb.BoundaryCollar.isLocallyFlatAt_of_gramSpace

/-- info: 'TopComb.BoundaryCollar.isLocallyFlatAt_of_gramSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallyFlatAt_of_gramSpace

#check TopComb.BoundaryCollar.exists_isLinearSlice_of_isAmenable

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_of_isAmenable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_of_isAmenable

#check TopComb.BoundaryCollar.exists_isLinearSlice_iff

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_iff

#check TopComb.BoundaryCollar.isLocallySmooth_iff

/-- info: 'TopComb.BoundaryCollar.isLocallySmooth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallySmooth_iff

#check TopComb.BoundaryCollar.exists_locallySmooth_classes

/-- info: 'TopComb.BoundaryCollar.exists_locallySmooth_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_locallySmooth_classes

#check TopComb.hyperplaneReflection

/-- info: 'TopComb.hyperplaneReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hyperplaneReflection

#check TopComb.hyperplaneReflection_smul

/-- info: 'TopComb.hyperplaneReflection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hyperplaneReflection_smul

#check TopComb.hyperplaneReflection_smul_of_inner

/-- info: 'TopComb.hyperplaneReflection_smul_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hyperplaneReflection_smul_of_inner

#check TopComb.hyperplaneReflection_eq_of_neg

/-- info: 'TopComb.hyperplaneReflection_eq_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hyperplaneReflection_eq_of_neg

#check TopComb.continuous_hyperplaneReflection

/-- info: 'TopComb.continuous_hyperplaneReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hyperplaneReflection

#check TopComb.stabilizer_framePair_induction

/-- info: 'TopComb.stabilizer_framePair_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_framePair_induction

#check TopComb.continuous_gramSection

/-- info: 'TopComb.continuous_gramSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_gramSection

#check TopComb.locallyPathConnectedSpace_of_isLocallyEuclideanAt

/-- info: 'TopComb.locallyPathConnectedSpace_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_of_isLocallyEuclideanAt

#check TopComb.semilocallySimplyConnectedSpace_of_isLocallyEuclideanAt

/-- info: 'TopComb.semilocallySimplyConnectedSpace_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.semilocallySimplyConnectedSpace_of_isLocallyEuclideanAt

#check TopComb.orthUnit

/-- info: 'TopComb.orthUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthUnit

#check TopComb.nonempty_orthUnit_of_eq

/-- info: 'TopComb.nonempty_orthUnit_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orthUnit_of_eq

#check TopComb.nonempty_orthUnit_of_three_le

/-- info: 'TopComb.nonempty_orthUnit_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orthUnit_of_three_le

#check TopComb.norm_pairGram_eq_of_orthUnit

/-- info: 'TopComb.norm_pairGram_eq_of_orthUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_pairGram_eq_of_orthUnit

#check TopComb.exists_path_orthUnit

/-- info: 'TopComb.exists_path_orthUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_path_orthUnit

#check TopComb.exists_lift_prod_contractible

/-- info: 'TopComb.exists_lift_prod_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_prod_contractible

#check TopComb.eq_of_isPreconnected_image_snd

/-- info: 'TopComb.eq_of_isPreconnected_image_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_isPreconnected_image_snd

#check TopComb.simplyConnectedSpace_of_section

/-- info: 'TopComb.simplyConnectedSpace_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_of_section

#check TopComb.GramSpace.sect

/-- info: 'TopComb.GramSpace.sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.sect

#check TopComb.GramSpace.fst_smul_sect

/-- info: 'TopComb.GramSpace.fst_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.fst_smul_sect

#check TopComb.GramSpace.snd_smul_sect

/-- info: 'TopComb.GramSpace.snd_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.snd_smul_sect

#check TopComb.GramSpace.exists_smul_sect

/-- info: 'TopComb.GramSpace.exists_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.exists_smul_sect

#check TopComb.GramSpace.isQuotientMap_smul_sect

/-- info: 'TopComb.GramSpace.isQuotientMap_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isQuotientMap_smul_sect

#check TopComb.GramSpace.simplyConnectedSpace_of_orthUnit

/-- info: 'TopComb.GramSpace.simplyConnectedSpace_of_orthUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.simplyConnectedSpace_of_orthUnit

#check TopComb.GramSpace.simplyConnectedSpace

/-- info: 'TopComb.GramSpace.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.simplyConnectedSpace

#check TopComb.wildPoints

/-- info: 'TopComb.wildPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wildPoints

#check TopComb.IsLocallyFlatAt.of_translate

/-- info: 'TopComb.IsLocallyFlatAt.of_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyFlatAt.of_translate

#check TopComb.isClosed_wildPoints

/-- info: 'TopComb.isClosed_wildPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_wildPoints

#check TopComb.IsLocallyFlatAt.mem_closure_compl

/-- info: 'TopComb.IsLocallyFlatAt.mem_closure_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyFlatAt.mem_closure_compl

#check TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints

/-- info: 'TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints

#check TopComb.closedBallCollar

/-- info: 'TopComb.closedBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedBallCollar

#check TopComb.closedBallCollar_bottom

/-- info: 'TopComb.closedBallCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedBallCollar_bottom

#check TopComb.isOpenEmbedding_interior_closedBallCollar

/-- info: 'TopComb.isOpenEmbedding_interior_closedBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_interior_closedBallCollar

#check TopComb.contractibleSpace_closedBall_one

/-- info: 'TopComb.contractibleSpace_closedBall_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_closedBall_one

#check TopComb.simplyConnectedSpace_knotSpace_compl_wildPoints

/-- info: 'TopComb.simplyConnectedSpace_knotSpace_compl_wildPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_knotSpace_compl_wildPoints

#check TopComb.discreteTopology_of_chartedSpace_zero

/-- info: 'TopComb.discreteTopology_of_chartedSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteTopology_of_chartedSpace_zero

#check TopComb.exists_eq_sum_pointClass

/-- info: 'TopComb.exists_eq_sum_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_sum_pointClass

#check TopComb.valueAt

/-- info: 'TopComb.valueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueAt

#check TopComb.valueAt_map

/-- info: 'TopComb.valueAt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueAt_map

#check TopComb.valueAt_eq

/-- info: 'TopComb.valueAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueAt_eq

#check TopComb.exists_valueAt_eq_one

/-- info: 'TopComb.exists_valueAt_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_valueAt_eq_one

#check TopComb.valueAt_dualClass_of_ne

/-- info: 'TopComb.valueAt_dualClass_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueAt_dualClass_of_ne

#check TopComb.exists_eq_sum_dualClass

/-- info: 'TopComb.exists_eq_sum_dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_sum_dualClass

#check TopComb.isUnit_valueAt_dualClass

/-- info: 'TopComb.isUnit_valueAt_dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_valueAt_dualClass

#check TopComb.BoundaryCollar.exists_meridian_relation

/-- info: 'TopComb.BoundaryCollar.exists_meridian_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_relation

#check TopComb.BoundaryCollar.exists_meridian_values_points

/-- info: 'TopComb.BoundaryCollar.exists_meridian_values_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_values_points

#check TopComb.BoundaryCollar.isLocallyFlatAt_points

/-- info: 'TopComb.BoundaryCollar.isLocallyFlatAt_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallyFlatAt_points

#check TopComb.BoundaryCollar.pathConnectedSpace_boundary

/-- info: 'TopComb.BoundaryCollar.pathConnectedSpace_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pathConnectedSpace_boundary

#check TopComb.sum_units_eq

/-- info: 'TopComb.sum_units_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_units_eq

#check TopComb.card_signs

/-- info: 'TopComb.card_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_signs

#check TopComb.BoundaryCollar.exists_signs

/-- info: 'TopComb.BoundaryCollar.exists_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_signs

#check TopComb.BoundaryCollar.exists_locallySmooth_classes_points

/-- info: 'TopComb.BoundaryCollar.exists_locallySmooth_classes_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_locallySmooth_classes_points

#check TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryCollar

/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryCollar

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary

/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_boundary

#check TopComb.nonempty_chartedSpace_of_isLocallyEuclidean

/-- info: 'TopComb.nonempty_chartedSpace_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_chartedSpace_of_isLocallyEuclidean

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_interior

/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_chartedSpace_interior

#check TopComb.angleAlong

/-- info: 'TopComb.angleAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.angleAlong

#check TopComb.degreeAlong

/-- info: 'TopComb.degreeAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeAlong

#check TopComb.IsAmenableAlong

/-- info: 'TopComb.IsAmenableAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAmenableAlong

#check TopComb.BoundaryCollar.isLocallySmooth_iff_along

/-- info: 'TopComb.BoundaryCollar.isLocallySmooth_iff_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallySmooth_iff_along

#check TopComb.BoundaryCollar.exists_isLinearSlice_iff_along

/-- info: 'TopComb.BoundaryCollar.exists_isLinearSlice_iff_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLinearSlice_iff_along

#check TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints_along

/-- info: 'TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints_along

#check TopComb.BoundaryCollar.exists_amenable_classes_along

/-- info: 'TopComb.BoundaryCollar.exists_amenable_classes_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_amenable_classes_along

#check TopComb.BoundaryCollar.exists_locallySmooth_classes_along

/-- info: 'TopComb.BoundaryCollar.exists_locallySmooth_classes_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_locallySmooth_classes_along

#check TopComb.BoundaryCollar.isAmenable_iff_isAmenableAlong

/-- info: 'TopComb.BoundaryCollar.isAmenable_iff_isAmenableAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isAmenable_iff_isAmenableAlong

#check TopComb.BoundaryCollar.exists_locallySmooth_classes_points_along

/-- info: 'TopComb.BoundaryCollar.exists_locallySmooth_classes_points_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_locallySmooth_classes_points_along

#check TopComb.IsManifoldWithBoundaryOfDim.exists_collar_and_charts

/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_collar_and_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_collar_and_charts

#check TopComb.coe_mem_boundary_diff

/-- info: 'TopComb.coe_mem_boundary_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mem_boundary_diff

#check TopComb.IsAmenableOverManifold

/-- info: 'TopComb.IsAmenableOverManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAmenableOverManifold

#check TopComb.isotopicToId

/-- info: 'TopComb.isotopicToId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopicToId

#check TopComb.isotopicToId_mono

/-- info: 'TopComb.isotopicToId_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopicToId_mono

#check TopComb.apply_eq_of_mem_isotopicToId

/-- info: 'TopComb.apply_eq_of_mem_isotopicToId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_of_mem_isotopicToId

#check TopComb.exists_isotopicToId_of_homeomorph

/-- info: 'TopComb.exists_isotopicToId_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_of_homeomorph

#check TopComb.exists_isotopicToId_restrict

/-- info: 'TopComb.exists_isotopicToId_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_restrict

#check TopComb.conj_mem_isotopicToId

/-- info: 'TopComb.conj_mem_isotopicToId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_isotopicToId

#check TopComb.push

/-- info: 'TopComb.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push

#check TopComb.continuous_push

/-- info: 'TopComb.continuous_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_push

#check TopComb.push_zero

/-- info: 'TopComb.push_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_zero

#check TopComb.push_center

/-- info: 'TopComb.push_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_center

#check TopComb.push_of_le

/-- info: 'TopComb.push_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.push_of_le

#check TopComb.norm_push_sub

/-- info: 'TopComb.norm_push_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_push_sub

#check TopComb.bijective_push

/-- info: 'TopComb.bijective_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_push

#check TopComb.eventually_exists_isotopicToId

/-- info: 'TopComb.eventually_exists_isotopicToId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_isotopicToId

#check TopComb.exists_isotopicToId_move

/-- info: 'TopComb.exists_isotopicToId_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_move

#check TopComb.exists_isotopicToId_swap

/-- info: 'TopComb.exists_isotopicToId_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_swap

#check TopComb.exists_isotopicToId_perm_rel

/-- info: 'TopComb.exists_isotopicToId_perm_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_perm_rel

#check TopComb.exists_isotopicToId_perm

/-- info: 'TopComb.exists_isotopicToId_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopicToId_perm

#check TopComb.BoundaryCollar.extendOver

/-- info: 'TopComb.BoundaryCollar.extendOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.extendOver

#check TopComb.BoundaryCollar.extendOver_onI

/-- info: 'TopComb.BoundaryCollar.extendOver_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.extendOver_onI

#check TopComb.BoundaryCollar.extendOver_regular

/-- info: 'TopComb.BoundaryCollar.extendOver_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.extendOver_regular

#check TopComb.BoundaryCollar.continuous_extendOver

/-- info: 'TopComb.BoundaryCollar.continuous_extendOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.continuous_extendOver

#check TopComb.BoundaryCollar.extendOver_comp

/-- info: 'TopComb.BoundaryCollar.extendOver_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.extendOver_comp

#check TopComb.BoundaryCollar.exists_extend

/-- info: 'TopComb.BoundaryCollar.exists_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_extend

#check TopComb.exists_perm_signs

/-- info: 'TopComb.exists_perm_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perm_signs

#check TopComb.eq_of_sum_eq_zero

/-- info: 'TopComb.eq_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_sum_eq_zero

#check TopComb.GramSpace.exists_equivariantHomeomorph_comp

/-- info: 'TopComb.GramSpace.exists_equivariantHomeomorph_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.exists_equivariantHomeomorph_comp

#check TopComb.BoundaryCollar.complMap

/-- info: 'TopComb.BoundaryCollar.complMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.complMap

#check TopComb.BoundaryCollar.exists_unit_circlePairing_comp

/-- info: 'TopComb.BoundaryCollar.exists_unit_circlePairing_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_unit_circlePairing_comp

#check TopComb.BoundaryCollar.exists_unit_values_comp

/-- info: 'TopComb.BoundaryCollar.exists_unit_values_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_unit_values_comp

#check TopComb.BoundaryCollar.exists_equivariantHomeomorph_points

/-- info: 'TopComb.BoundaryCollar.exists_equivariantHomeomorph_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_equivariantHomeomorph_points

#check TopComb.BoundaryCollar.exists_equivariantHomeomorph_points_along

/-- info: 'TopComb.BoundaryCollar.exists_equivariantHomeomorph_points_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_equivariantHomeomorph_points_along

#check TopComb.sqNorm

/-- info: 'TopComb.sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqNorm

#check TopComb.continuous_sqNorm

/-- info: 'TopComb.continuous_sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sqNorm

#check TopComb.sqNorm_smul

/-- info: 'TopComb.sqNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqNorm_smul

#check TopComb.sqNorm_nonneg

/-- info: 'TopComb.sqNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqNorm_nonneg

#check TopComb.convexOn_sqNorm

/-- info: 'TopComb.convexOn_sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexOn_sqNorm

#check TopComb.HalfBall

/-- info: 'TopComb.HalfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall

#check TopComb.HalfBall.cap

/-- info: 'TopComb.HalfBall.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.cap

#check TopComb.HalfBall.flat

/-- info: 'TopComb.HalfBall.flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flat

#check TopComb.HalfBall.isClosed_cap

/-- info: 'TopComb.HalfBall.isClosed_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isClosed_cap

#check TopComb.HalfBall.convex_halfBall

/-- info: 'TopComb.HalfBall.convex_halfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.convex_halfBall

#check TopComb.HalfBall.isCompact_halfBall

/-- info: 'TopComb.HalfBall.isCompact_halfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isCompact_halfBall

#check TopComb.HalfBall.isPreconnected_compl_cap

/-- info: 'TopComb.HalfBall.isPreconnected_compl_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isPreconnected_compl_cap

#check TopComb.HalfBall.collar

/-- info: 'TopComb.HalfBall.collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.collar

#check TopComb.HalfBall.collar_bottom

/-- info: 'TopComb.HalfBall.collar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.collar_bottom

#check TopComb.HalfBall.coord

/-- info: 'TopComb.HalfBall.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.coord

#check TopComb.HalfBall.norm_sq_eq_sqNorm

/-- info: 'TopComb.HalfBall.norm_sq_eq_sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.norm_sq_eq_sqNorm

#check TopComb.HalfBall.S2

/-- info: 'TopComb.HalfBall.S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.S2

#check TopComb.HalfBall.pr

/-- info: 'TopComb.HalfBall.pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr

#check TopComb.HalfBall.sqNorm_pr

/-- info: 'TopComb.HalfBall.sqNorm_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_pr

#check TopComb.HalfBall.pr_injective

/-- info: 'TopComb.HalfBall.pr_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr_injective

#check TopComb.HalfBall.ofCoord

/-- info: 'TopComb.HalfBall.ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.ofCoord

#check TopComb.HalfBall.pr_ofCoord

/-- info: 'TopComb.HalfBall.pr_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr_ofCoord

#check TopComb.HalfBall.continuous_ofCoord

/-- info: 'TopComb.HalfBall.continuous_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.continuous_ofCoord

#check TopComb.HalfBall.unit

/-- info: 'TopComb.HalfBall.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.unit

#check TopComb.HalfBall.sqNorm_unit

/-- info: 'TopComb.HalfBall.sqNorm_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_unit

#check TopComb.HalfBall.unit_smul

/-- info: 'TopComb.HalfBall.unit_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.unit_smul

#check TopComb.HalfBall.unit_of_sqNorm_eq_one

/-- info: 'TopComb.HalfBall.unit_of_sqNorm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.unit_of_sqNorm_eq_one

#check TopComb.HalfBall.continuousOn_unit

/-- info: 'TopComb.HalfBall.continuousOn_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.continuousOn_unit

#check TopComb.HalfBall.south

/-- info: 'TopComb.HalfBall.south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.south

#check TopComb.HalfBall.pr_south

/-- info: 'TopComb.HalfBall.pr_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr_south

#check TopComb.HalfBall.eq_south

/-- info: 'TopComb.HalfBall.eq_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.eq_south

#check TopComb.HalfBall.lift

/-- info: 'TopComb.HalfBall.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.lift

#check TopComb.HalfBall.plus

/-- info: 'TopComb.HalfBall.plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.plus

#check TopComb.HalfBall.finite_lift

/-- info: 'TopComb.HalfBall.finite_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.finite_lift

#check TopComb.HalfBall.finite_plus

/-- info: 'TopComb.HalfBall.finite_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.finite_plus

#check TopComb.HalfBall.raise

/-- info: 'TopComb.HalfBall.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.raise

#check TopComb.HalfBall.continuous_raise

/-- info: 'TopComb.HalfBall.continuous_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.continuous_raise

#check TopComb.HalfBall.sqNorm_raise_ne_zero

/-- info: 'TopComb.HalfBall.sqNorm_raise_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_raise_ne_zero

#check TopComb.HalfBall.raise_of_nonneg

/-- info: 'TopComb.HalfBall.raise_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.raise_of_nonneg

#check TopComb.HalfBall.raise_one

/-- info: 'TopComb.HalfBall.raise_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.raise_one

#check TopComb.HalfBall.unit_snd_nonneg_iff

/-- info: 'TopComb.HalfBall.unit_snd_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.unit_snd_nonneg_iff

#check TopComb.HalfBall.unit_raise_eq

/-- info: 'TopComb.HalfBall.unit_raise_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.unit_raise_eq

#check TopComb.HalfBall.ne_south

/-- info: 'TopComb.HalfBall.ne_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.ne_south

#check TopComb.HalfBall.ofCoord_raise_notMem

/-- info: 'TopComb.HalfBall.ofCoord_raise_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.ofCoord_raise_notMem

#check TopComb.HalfBall.capHom

/-- info: 'TopComb.HalfBall.capHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.capHom

#check TopComb.HalfBall.pr_capHom

/-- info: 'TopComb.HalfBall.pr_capHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr_capHom

#check TopComb.HalfBall.capMap

/-- info: 'TopComb.HalfBall.capMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.capMap

#check TopComb.HalfBall.sqNorm_cap

/-- info: 'TopComb.HalfBall.sqNorm_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_cap

#check TopComb.HalfBall.ofCoord_notMem

/-- info: 'TopComb.HalfBall.ofCoord_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.ofCoord_notMem

#check TopComb.HalfBall.capIncl

/-- info: 'TopComb.HalfBall.capIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.capIncl

#check TopComb.HalfBall.capMap_capIncl

/-- info: 'TopComb.HalfBall.capMap_capIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.capMap_capIncl

#check TopComb.HalfBall.homotopic_capMap

/-- info: 'TopComb.HalfBall.homotopic_capMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.homotopic_capMap

#check TopComb.exists_isLinearSlice_transfer

/-- info: 'TopComb.exists_isLinearSlice_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLinearSlice_transfer

#check TopComb.isLinearBoundarySlice_of_prod

/-- info: 'TopComb.isLinearBoundarySlice_of_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearBoundarySlice_of_prod

#check TopComb.FrameE

/-- info: 'TopComb.FrameE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FrameE

#check TopComb.norm_frameE_sq

/-- info: 'TopComb.norm_frameE_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_frameE_sq

#check TopComb.isLocallySmooth_frameSphere

/-- info: 'TopComb.isLocallySmooth_frameSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_frameSphere

#check TopComb.diskFamily

/-- info: 'TopComb.diskFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFamily

#check TopComb.diskFamilyHomeomorph

/-- info: 'TopComb.diskFamilyHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFamilyHomeomorph

#check TopComb.isLocallySmooth_diskFamily

/-- info: 'TopComb.isLocallySmooth_diskFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_diskFamily

#check TopComb.HalfBall.height

/-- info: 'TopComb.HalfBall.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.height

#check TopComb.HalfBall.height_mem

/-- info: 'TopComb.HalfBall.height_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.height_mem

#check TopComb.HalfBall.one_sub_sq_pos

/-- info: 'TopComb.HalfBall.one_sub_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.one_sub_sq_pos

#check TopComb.HalfBall.sqNorm_flatChart

/-- info: 'TopComb.HalfBall.sqNorm_flatChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_flatChart

#check TopComb.HalfBall.norm_sq_le

/-- info: 'TopComb.HalfBall.norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.norm_sq_le

#check TopComb.HalfBall.flatChart

/-- info: 'TopComb.HalfBall.flatChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatChart

#check TopComb.HalfBall.flatChart_mem_cap

/-- info: 'TopComb.HalfBall.flatChart_mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatChart_mem_cap

#check TopComb.HalfBall.flatChart_mem_flat

/-- info: 'TopComb.HalfBall.flatChart_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatChart_mem_flat

#check TopComb.HalfBall.flatChart_snd_lt

/-- info: 'TopComb.HalfBall.flatChart_snd_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatChart_snd_lt

#check TopComb.HalfBall.isOpenEmbedding_flatChart

/-- info: 'TopComb.HalfBall.isOpenEmbedding_flatChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isOpenEmbedding_flatChart

#check TopComb.HalfBall.norm_le_of_mem_flat

/-- info: 'TopComb.HalfBall.norm_le_of_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.norm_le_of_mem_flat

#check TopComb.HalfBall.flatChart_zero

/-- info: 'TopComb.HalfBall.flatChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatChart_zero

#check TopComb.HalfBall.prodHomeomorph

/-- info: 'TopComb.HalfBall.prodHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.prodHomeomorph

#check TopComb.HalfBall.exists_isLinearBoundarySlice

/-- info: 'TopComb.HalfBall.exists_isLinearBoundarySlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_isLinearBoundarySlice

#check TopComb.diskCircle

/-- info: 'TopComb.diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCircle

#check TopComb.isClosed_diskCircle

/-- info: 'TopComb.isClosed_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_diskCircle

#check TopComb.knotStructure_diskCircle

/-- info: 'TopComb.knotStructure_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.knotStructure_diskCircle

#check TopComb.diskCircleHomeomorph

/-- info: 'TopComb.diskCircleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCircleHomeomorph

#check TopComb.diskDegree

/-- info: 'TopComb.diskDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskDegree

#check TopComb.homotopic_iff_diskDegree

/-- info: 'TopComb.homotopic_iff_diskDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_iff_diskDegree

#check TopComb.isPreconnected_compl_diskCircle

/-- info: 'TopComb.isPreconnected_compl_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_compl_diskCircle

#check TopComb.gramSpaceOver_disk_equivalent_iff

/-- info: 'TopComb.gramSpaceOver_disk_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpaceOver_disk_equivalent_iff

#check TopComb.reImPair

/-- info: 'TopComb.reImPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reImPair

#check TopComb.pairGram_reImPair

/-- info: 'TopComb.pairGram_reImPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_reImPair

#check TopComb.exists_brieskornFamily

/-- info: 'TopComb.exists_brieskornFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_brieskornFamily

#check TopComb.sigmaSpace_equivalent_gramSpace_iff

/-- info: 'TopComb.sigmaSpace_equivalent_gramSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpace_equivalent_gramSpace_iff

#check TopComb.nonempty_orientation_points

/-- info: 'TopComb.nonempty_orientation_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_points

#check TopComb.HalfBall.pole

/-- info: 'TopComb.HalfBall.pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pole

#check TopComb.HalfBall.sqNorm_pole_pos

/-- info: 'TopComb.HalfBall.sqNorm_pole_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_pole_pos

#check TopComb.HalfBall.pr_pole

/-- info: 'TopComb.HalfBall.pr_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pr_pole

#check TopComb.HalfBall.isOpenEmbedding_pole

/-- info: 'TopComb.HalfBall.isOpenEmbedding_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isOpenEmbedding_pole

#check TopComb.HalfBall.snd_pos_of_mem_lift

/-- info: 'TopComb.HalfBall.snd_pos_of_mem_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.snd_pos_of_mem_lift

#check TopComb.HalfBall.snd_pole_south

/-- info: 'TopComb.HalfBall.snd_pole_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.snd_pole_south

#check TopComb.HalfBall.pole_mem_plus

/-- info: 'TopComb.HalfBall.pole_mem_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.pole_mem_plus

#check TopComb.HalfBall.equator

/-- info: 'TopComb.HalfBall.equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.equator

#check TopComb.HalfBall.inv

/-- info: 'TopComb.HalfBall.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.inv

#check TopComb.HalfBall.ball

/-- info: 'TopComb.HalfBall.ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.ball

#check TopComb.HalfBall.inv_capIncl

/-- info: 'TopComb.HalfBall.inv_capIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.inv_capIncl

#check TopComb.HalfBall.inv_eq_iff_homotopic

/-- info: 'TopComb.HalfBall.inv_eq_iff_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.inv_eq_iff_homotopic

#check TopComb.HalfBall.inv_inv

/-- info: 'TopComb.HalfBall.inv_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.inv_inv

#check TopComb.HalfBall.exists_inv_south

/-- info: 'TopComb.HalfBall.exists_inv_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_inv_south

#check TopComb.HalfBall.exists_slices_iff

/-- info: 'TopComb.HalfBall.exists_slices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_slices_iff

#check TopComb.natAbs_sum_units

/-- info: 'TopComb.natAbs_sum_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_sum_units

#check TopComb.exists_units_sum_eq

/-- info: 'TopComb.exists_units_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_units_sum_eq

#check TopComb.HalfBall.exists_orientations

/-- info: 'TopComb.HalfBall.exists_orientations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_orientations

#check TopComb.HalfBall.southPt

/-- info: 'TopComb.HalfBall.southPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.southPt

#check TopComb.HalfBall.liftPt

/-- info: 'TopComb.HalfBall.liftPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.liftPt

#check TopComb.HalfBall.south_notMem_lift

/-- info: 'TopComb.HalfBall.south_notMem_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.south_notMem_lift

#check TopComb.HalfBall.sum_plus

/-- info: 'TopComb.HalfBall.sum_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sum_plus

#check TopComb.HalfBall.card_lift

/-- info: 'TopComb.HalfBall.card_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.card_lift

#check TopComb.HalfBall.flatIncl

/-- info: 'TopComb.HalfBall.flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.flatIncl

#check TopComb.HalfBall.nonempty_part_equiv

/-- info: 'TopComb.HalfBall.nonempty_part_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.nonempty_part_equiv

#check TopComb.HalfBall.locallySmooth_iff

/-- info: 'TopComb.HalfBall.locallySmooth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.locallySmooth_iff

#check TopComb.HalfBall.exists_family

/-- info: 'TopComb.HalfBall.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_family

#check TopComb.HalfBall.exists_signs_sum

/-- info: 'TopComb.HalfBall.exists_signs_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_signs_sum

#check TopComb.HalfBall.le_and_even_of_locallySmooth

/-- info: 'TopComb.HalfBall.le_and_even_of_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.le_and_even_of_locallySmooth

#check TopComb.HalfBall.exists_locallySmooth

/-- info: 'TopComb.HalfBall.exists_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_locallySmooth

#check TopComb.HalfBall.lower

/-- info: 'TopComb.HalfBall.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.lower

#check TopComb.HalfBall.isClosed_lower

/-- info: 'TopComb.HalfBall.isClosed_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isClosed_lower

#check TopComb.HalfBall.isConnected_compl_lower

/-- info: 'TopComb.HalfBall.isConnected_compl_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isConnected_compl_lower

#check TopComb.HalfBall.sqNorm_coe_cap

/-- info: 'TopComb.HalfBall.sqNorm_coe_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqNorm_coe_cap

#check TopComb.HalfBall.exists_extend_halfBall

/-- info: 'TopComb.HalfBall.exists_extend_halfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_extend_halfBall

#check TopComb.HalfBall.exists_equivariantHomeomorph

/-- info: 'TopComb.HalfBall.exists_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_equivariantHomeomorph
