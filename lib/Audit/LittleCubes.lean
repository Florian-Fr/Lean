module

import TopComb.LittleCubes.InfiniteCubes
import TopComb.LittleCubes.LoopSpaces

/-! # Axiom audit of the library: operads and little cubes

Operads and the equivariance of the structural map, the endomorphism operad and the actions of
operads, the little cubes operad, the equivariant homotopy equivalence with the ordered
configuration spaces, the action on iterated loop spaces, and the little cubes epicycles.
Run with `lake env lean -DwarningAsError=true Audit/LittleCubes.lean`. -/

#check TopComb.sum_finSigmaFinEquiv
/-- info: 'TopComb.sum_finSigmaFinEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_finSigmaFinEquiv
#check TopComb.finSigmaFinEquiv_assoc
/-- info: 'TopComb.finSigmaFinEquiv_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finSigmaFinEquiv_assoc
#check TopComb.blockEquiv_apply
/-- info: 'TopComb.blockEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockEquiv_apply
#check TopComb.blockPermutation_apply
/-- info: 'TopComb.blockPermutation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockPermutation_apply
#check TopComb.sumPermutation_apply
/-- info: 'TopComb.sumPermutation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sumPermutation_apply
#check TopComb.TopOperad.comp_relabel
/-- info: 'TopComb.TopOperad.comp_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopOperad.comp_relabel
#check TopComb.TopOperad.Hom.map_relabel
/-- info: 'TopComb.TopOperad.Hom.map_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopOperad.Hom.map_relabel
#check TopComb.BlockPerm.toPerm_injective
/-- info: 'TopComb.BlockPerm.toPerm_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPerm.toPerm_injective
#check TopComb.BlockPerm.equivWreath
/-- info: 'TopComb.BlockPerm.equivWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPerm.equivWreath
#check TopComb.BlockPerm.op_smul_def
/-- info: 'TopComb.BlockPerm.op_smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockPerm.op_smul_def
#check TopComb.TopOperad.comp_blockPerm
/-- info: 'TopComb.TopOperad.comp_blockPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopOperad.comp_blockPerm
#check TopComb.endOperad
/-- info: 'TopComb.endOperad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.endOperad
#check TopComb.EndSpace.kContinuous_comp
/-- info: 'TopComb.EndSpace.kContinuous_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EndSpace.kContinuous_comp
#check TopComb.not_isSymmetricFree_endOperad
/-- info: 'TopComb.not_isSymmetricFree_endOperad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isSymmetricFree_endOperad
#check TopComb.operadActionEquiv
/-- info: 'TopComb.operadActionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.operadActionEquiv
#check TopComb.operadActionEquiv_act
/-- info: 'TopComb.operadActionEquiv_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.operadActionEquiv_act
#check TopComb.OperadAction.isMorphism_iff
/-- info: 'TopComb.OperadAction.isMorphism_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperadAction.isMorphism_iff
#check TopComb.LittleCube.exists_toMap_eq_iff
/-- info: 'TopComb.LittleCube.exists_toMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LittleCube.exists_toMap_eq_iff
#check TopComb.LittleCube.separated_iff
/-- info: 'TopComb.LittleCube.separated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LittleCube.separated_iff
#check TopComb.CubeConfiguration.isEmbedding_toMap
/-- info: 'TopComb.CubeConfiguration.isEmbedding_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeConfiguration.isEmbedding_toMap
#check TopComb.CubeConfiguration.cube_compose
/-- info: 'TopComb.CubeConfiguration.cube_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeConfiguration.cube_compose
#check TopComb.CubeConfiguration.continuous_compose
/-- info: 'TopComb.CubeConfiguration.continuous_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeConfiguration.continuous_compose
#check TopComb.littleCubes
/-- info: 'TopComb.littleCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.littleCubes
#check TopComb.isSymmetricFree_littleCubes
/-- info: 'TopComb.isSymmetricFree_littleCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSymmetricFree_littleCubes
#check TopComb.evCentres_point
/-- info: 'TopComb.evCentres_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evCentres_point
#check TopComb.centres_largestCubes
/-- info: 'TopComb.centres_largestCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centres_largestCubes
#check TopComb.cubesEquivConfiguration
/-- info: 'TopComb.cubesEquivConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubesEquivConfiguration
#check TopComb.cubesEquivConfiguration_toFun
/-- info: 'TopComb.cubesEquivConfiguration_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubesEquivConfiguration_toFun
#check TopComb.cubesLoop_toMap
/-- info: 'TopComb.cubesLoop_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubesLoop_toMap
#check TopComb.cubesLoop_of_notMem
/-- info: 'TopComb.cubesLoop_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubesLoop_of_notMem
#check TopComb.continuous_cubesLoop
/-- info: 'TopComb.continuous_cubesLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cubesLoop
#check TopComb.loopSpaceAction
/-- info: 'TopComb.loopSpaceAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopSpaceAction
#check TopComb.loopSpaceOperadAction
/-- info: 'TopComb.loopSpaceOperadAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopSpaceOperadAction
#check TopComb.WreathTower.swap_mul_pair_smul_towerJoin
/-- info: 'TopComb.WreathTower.swap_mul_pair_smul_towerJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.swap_mul_pair_smul_towerJoin
#check TopComb.WreathTower.towerMap_homotopic
/-- info: 'TopComb.WreathTower.towerMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerMap_homotopic
#check TopComb.WreathTower.towerEquiv
/-- info: 'TopComb.WreathTower.towerEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerEquiv
#check TopComb.WreathTower.sphereProductTower
/-- info: 'TopComb.WreathTower.sphereProductTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sphereProductTower
#check TopComb.WreathTower.infiniteSphereProductTower
/-- info: 'TopComb.WreathTower.infiniteSphereProductTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteSphereProductTower
#check TopComb.pairEquivSphere
/-- info: 'TopComb.pairEquivSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairEquivSphere
#check TopComb.WreathTower.continuous_cubeEpicycleMap
/-- info: 'TopComb.WreathTower.continuous_cubeEpicycleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.continuous_cubeEpicycleMap
#check TopComb.WreathTower.cubeEpicycleMap_eq_comp
/-- info: 'TopComb.WreathTower.cubeEpicycleMap_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cubeEpicycleMap_eq_comp
#check TopComb.WreathTower.cubeEpicycleMap_smul
/-- info: 'TopComb.WreathTower.cubeEpicycleMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cubeEpicycleMap_smul
#check TopComb.WreathTower.cubeEpicyclesEquiv
/-- info: 'TopComb.WreathTower.cubeEpicyclesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cubeEpicyclesEquiv
#check TopComb.InfiniteCubeConfiguration.isOpen_iff
/-- info: 'TopComb.InfiniteCubeConfiguration.isOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteCubeConfiguration.isOpen_iff
#check TopComb.InfiniteCubeConfiguration.exists_isTrivialFrom
/-- info: 'TopComb.InfiniteCubeConfiguration.exists_isTrivialFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteCubeConfiguration.exists_isTrivialFrom
#check TopComb.InfiniteCubeConfiguration.kContinuous_compose
/-- info: 'TopComb.InfiniteCubeConfiguration.kContinuous_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteCubeConfiguration.kContinuous_compose
#check TopComb.infiniteLittleCubes
/-- info: 'TopComb.infiniteLittleCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infiniteLittleCubes
#check TopComb.isSymmetricFree_infiniteLittleCubes
/-- info: 'TopComb.isSymmetricFree_infiniteLittleCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSymmetricFree_infiniteLittleCubes
#check TopComb.littleCubesInclusion
/-- info: 'TopComb.littleCubesInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.littleCubesInclusion
#check TopComb.WreathTower.kContinuous_infiniteCubeEpicycleMap
/-- info: 'TopComb.WreathTower.kContinuous_infiniteCubeEpicycleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.kContinuous_infiniteCubeEpicycleMap
#check TopComb.WreathTower.infiniteCubeEpicycleMap_smul
/-- info: 'TopComb.WreathTower.infiniteCubeEpicycleMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteCubeEpicycleMap_smul
