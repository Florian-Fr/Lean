module

import TopComb.TransformationGroups.ExercisesIOrbitTypesSigma
import TopComb.TransformationGroups.InfiniteSphereJoinTopology
import TopComb.TransformationGroups.InfiniteSphereJoinAction
import TopComb.TransformationGroups.ExercisesIIEmbeddingInvolution
import TopComb.TransformationGroups.ExercisesIDegreeZeroSymmetric
import TopComb.TransformationGroups.ExercisesISimplicialApproximation
import TopComb.TransformationGroups.ExercisesIEquivariantApproximation

/-! # Axiom audit of the library: exercises of Chapters I–III of Bredon's book, second part

Prints the library statements for Exercises I.3, I.6, I.7 and II.6 and the remark of p. 148 on
`S^∞ * K` of G. E. Bredon, *Introduction to Compact Transformation Groups*, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/ExercisesOneToThreeMore.lean`. -/

#check TopComb.nonempty_equivariantHomeomorph_orbit
/-- info: 'TopComb.nonempty_equivariantHomeomorph_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_orbit

#check TopComb.exists_smul_sigmaE0_eq
/-- info: 'TopComb.exists_smul_sigmaE0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_sigmaE0_eq

#check TopComb.exists_smul_sigmaE0_sigmaE1_eq
/-- info: 'TopComb.exists_smul_sigmaE0_sigmaE1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_sigmaE0_sigmaE1_eq

#check TopComb.stabilizer_sigmaE0
/-- info: 'TopComb.stabilizer_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_sigmaE0

#check TopComb.stabilizer_sigmaE0_sigmaE1
/-- info: 'TopComb.stabilizer_sigmaE0_sigmaE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_sigmaE0_sigmaE1

#check TopComb.norm_homeomorph_closedBall_eq_one_iff
/-- info: 'TopComb.norm_homeomorph_closedBall_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_homeomorph_closedBall_eq_one_iff

#check TopComb.SigmaSpace.norm_orbitSpace_homeomorph_eq_one_iff
/-- info: 'TopComb.SigmaSpace.norm_orbitSpace_homeomorph_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.norm_orbitSpace_homeomorph_eq_one_iff

#check TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_boundary
/-- info: 'TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_boundary

#check TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_interior
/-- info: 'TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_interior

#check TopComb.MilnorJoinPair.weight_pair
/-- info: 'TopComb.MilnorJoinPair.weight_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.weight_pair

#check TopComb.MilnorJoinPair.fst_pair
/-- info: 'TopComb.MilnorJoinPair.fst_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fst_pair

#check TopComb.MilnorJoinPair.snd_pair
/-- info: 'TopComb.MilnorJoinPair.snd_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.snd_pair

#check TopComb.MilnorJoinPair.map
/-- info: 'TopComb.MilnorJoinPair.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.map

#check TopComb.MilnorJoinPair.weight_map
/-- info: 'TopComb.MilnorJoinPair.weight_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.weight_map

#check TopComb.MilnorJoinPair.fst_map
/-- info: 'TopComb.MilnorJoinPair.fst_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fst_map

#check TopComb.MilnorJoinPair.snd_map
/-- info: 'TopComb.MilnorJoinPair.snd_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.snd_map

#check TopComb.MilnorJoinPair.isOpen_fst
/-- info: 'TopComb.MilnorJoinPair.isOpen_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.isOpen_fst

#check TopComb.MilnorJoinPair.isOpen_snd
/-- info: 'TopComb.MilnorJoinPair.isOpen_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.isOpen_snd

#check TopComb.MilnorJoinPair.exists_of_mem_nhds
/-- info: 'TopComb.MilnorJoinPair.exists_of_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.exists_of_mem_nhds

#check TopComb.MilnorJoinPair.basic_mem_nhds
/-- info: 'TopComb.MilnorJoinPair.basic_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.basic_mem_nhds

#check TopComb.MilnorJoinPair.continuous_map
/-- info: 'TopComb.MilnorJoinPair.continuous_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_map

#check TopComb.MilnorJoinPair.map_surjective
/-- info: 'TopComb.MilnorJoinPair.map_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.map_surjective

#check TopComb.MilnorJoinPair.isOpenMap_map
/-- info: 'TopComb.MilnorJoinPair.isOpenMap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.isOpenMap_map

#check TopComb.MilnorJoinPair.natWeight
/-- info: 'TopComb.MilnorJoinPair.natWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.natWeight

#check TopComb.MilnorJoinPair.support_natWeight_subset
/-- info: 'TopComb.MilnorJoinPair.support_natWeight_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.support_natWeight_subset

#check TopComb.MilnorJoinPair.toMilnorJoin
/-- info: 'TopComb.MilnorJoinPair.toMilnorJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.toMilnorJoin

#check TopComb.MilnorJoinPair.toMilnorJoin_injective
/-- info: 'TopComb.MilnorJoinPair.toMilnorJoin_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.toMilnorJoin_injective

#check TopComb.MilnorJoinPair.continuous_toMilnorJoin
/-- info: 'TopComb.MilnorJoinPair.continuous_toMilnorJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_toMilnorJoin

#check TopComb.MilnorJoinPair.isEmbedding_toMilnorJoin
/-- info: 'TopComb.MilnorJoinPair.isEmbedding_toMilnorJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.isEmbedding_toMilnorJoin

#check TopComb.MilnorJoinPair.metrizableSpace
/-- info: 'TopComb.MilnorJoinPair.metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.metrizableSpace

#check TopComb.MilnorJoinPair.moveFst
/-- info: 'TopComb.MilnorJoinPair.moveFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.moveFst

#check TopComb.MilnorJoinPair.continuous_moveFst
/-- info: 'TopComb.MilnorJoinPair.continuous_moveFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_moveFst

#check TopComb.MilnorJoinPair.one_sub_mul_mem
/-- info: 'TopComb.MilnorJoinPair.one_sub_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.one_sub_mul_mem

#check TopComb.MilnorJoinPair.pos_of_one_sub_mul_pos
/-- info: 'TopComb.MilnorJoinPair.pos_of_one_sub_mul_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.pos_of_one_sub_mul_pos

#check TopComb.MilnorJoinPair.shrinkSnd
/-- info: 'TopComb.MilnorJoinPair.shrinkSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.shrinkSnd

#check TopComb.MilnorJoinPair.continuous_shrinkSnd
/-- info: 'TopComb.MilnorJoinPair.continuous_shrinkSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_shrinkSnd

#check TopComb.MilnorJoinPair.contractibleSpace
/-- info: 'TopComb.MilnorJoinPair.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.contractibleSpace

#check TopComb.LeftJoin
/-- info: 'TopComb.LeftJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin

#check TopComb.LeftJoin.mk
/-- info: 'TopComb.LeftJoin.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.mk

#check TopComb.LeftJoin.weight
/-- info: 'TopComb.LeftJoin.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight

#check TopComb.LeftJoin.fst
/-- info: 'TopComb.LeftJoin.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.fst

#check TopComb.LeftJoin.snd
/-- info: 'TopComb.LeftJoin.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd

#check TopComb.LeftJoin.weight_nonneg
/-- info: 'TopComb.LeftJoin.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_nonneg

#check TopComb.LeftJoin.weight_le_one
/-- info: 'TopComb.LeftJoin.weight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_le_one

#check TopComb.LeftJoin.weight_mk
/-- info: 'TopComb.LeftJoin.weight_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_mk

#check TopComb.LeftJoin.fst_mk
/-- info: 'TopComb.LeftJoin.fst_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.fst_mk

#check TopComb.LeftJoin.snd_mk
/-- info: 'TopComb.LeftJoin.snd_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd_mk

#check TopComb.LeftJoin.ext
/-- info: 'TopComb.LeftJoin.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.ext

#check TopComb.LeftJoin.continuous_weight
/-- info: 'TopComb.LeftJoin.continuous_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.continuous_weight

#check TopComb.LeftJoin.zeroHomeomorph
/-- info: 'TopComb.LeftJoin.zeroHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.zeroHomeomorph

#check TopComb.LeftJoin.oneHomeomorph
/-- info: 'TopComb.LeftJoin.oneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.oneHomeomorph

#check TopComb.LeftJoin.weight_oneHomeomorph
/-- info: 'TopComb.LeftJoin.weight_oneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_oneHomeomorph

#check TopComb.LeftJoin.snd_oneHomeomorph
/-- info: 'TopComb.LeftJoin.snd_oneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd_oneHomeomorph

#check TopComb.LeftJoin.contractibleSpace
/-- info: 'TopComb.LeftJoin.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.contractibleSpace

#check TopComb.LeftJoin.prodHomotopyEquiv
/-- info: 'TopComb.LeftJoin.prodHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.prodHomotopyEquiv

#check TopComb.LeftJoin.not_finitistic
/-- info: 'TopComb.LeftJoin.not_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.not_finitistic

#check TopComb.LeftJoin.not_finitistic_prod
/-- info: 'TopComb.LeftJoin.not_finitistic_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.not_finitistic_prod

#check TopComb.LeftJoin.weight_smul
/-- info: 'TopComb.LeftJoin.weight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_smul

#check TopComb.LeftJoin.fst_smul
/-- info: 'TopComb.LeftJoin.fst_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.fst_smul

#check TopComb.LeftJoin.snd_smul
/-- info: 'TopComb.LeftJoin.snd_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd_smul

#check TopComb.LeftJoin.mem_fixedPoints_iff
/-- info: 'TopComb.LeftJoin.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.mem_fixedPoints_iff

#check TopComb.LeftJoin.fixedHomeomorph
/-- info: 'TopComb.LeftJoin.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.fixedHomeomorph

#check TopComb.LeftJoin.weight_fixedHomeomorph
/-- info: 'TopComb.LeftJoin.weight_fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_fixedHomeomorph

#check TopComb.LeftJoin.snd_fixedHomeomorph
/-- info: 'TopComb.LeftJoin.snd_fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd_fixedHomeomorph

#check TopComb.LeftJoin.orbitMap
/-- info: 'TopComb.LeftJoin.orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.orbitMap

#check TopComb.LeftJoin.orbitMap_injective
/-- info: 'TopComb.LeftJoin.orbitMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.orbitMap_injective

#check TopComb.LeftJoin.orbitHomeomorph
/-- info: 'TopComb.LeftJoin.orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.orbitHomeomorph

#check TopComb.LeftJoin.weight_orbitHomeomorph
/-- info: 'TopComb.LeftJoin.weight_orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.weight_orbitHomeomorph

#check TopComb.LeftJoin.fst_orbitHomeomorph
/-- info: 'TopComb.LeftJoin.fst_orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.fst_orbitHomeomorph

#check TopComb.LeftJoin.snd_orbitHomeomorph
/-- info: 'TopComb.LeftJoin.snd_orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.snd_orbitHomeomorph

#check TopComb.Cech.IsIntCohomologySphere.of_homotopyEquiv
/-- info: 'TopComb.Cech.IsIntCohomologySphere.of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.of_homotopyEquiv

#check TopComb.Cech.isIntCohomologySphere_zero
/-- info: 'TopComb.Cech.isIntCohomologySphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_zero

#check TopComb.Cech.isIntCohomologySphere_euclideanSphere
/-- info: 'TopComb.Cech.isIntCohomologySphere_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_euclideanSphere

#check TopComb.LeftJoin.isIntCohomologySphere_prod
/-- info: 'TopComb.LeftJoin.isIntCohomologySphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.isIntCohomologySphere_prod

#check TopComb.LeftJoin.prodFixedHomeomorph
/-- info: 'TopComb.LeftJoin.prodFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeftJoin.prodFixedHomeomorph

#check TopComb.Cech.infiniteSphere_neg_one_smul
/-- info: 'TopComb.Cech.infiniteSphere_neg_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphere_neg_one_smul

#check TopComb.Cech.fixedPoints_infiniteSphere
/-- info: 'TopComb.Cech.fixedPoints_infiniteSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_infiniteSphere

#check TopComb.Cech.eq_one_of_smul_infiniteSphere_eq
/-- info: 'TopComb.Cech.eq_one_of_smul_infiniteSphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_one_of_smul_infiniteSphere_eq

#check TopComb.exists_odd_map_zero_iff_fixed
/-- info: 'TopComb.exists_odd_map_zero_iff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_odd_map_zero_iff_fixed

#check TopComb.involutionRepresentation
/-- info: 'TopComb.involutionRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionRepresentation

#check TopComb.involutionRepresentation_apply
/-- info: 'TopComb.involutionRepresentation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionRepresentation_apply

#check TopComb.exists_equivariant_isEmbedding_involutionRepresentation
/-- info: 'TopComb.exists_equivariant_isEmbedding_involutionRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_isEmbedding_involutionRepresentation

#check TopComb.degree_neg_map
/-- info: 'TopComb.degree_neg_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_neg_map

#check TopComb.degree_eq_zero_of_even
/-- info: 'TopComb.degree_eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_eq_zero_of_even

#check TopComb.isProperMap_of_homogeneous_two
/-- info: 'TopComb.isProperMap_of_homogeneous_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_of_homogeneous_two

#check TopComb.symmetricTraceless
/-- info: 'TopComb.symmetricTraceless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricTraceless

#check TopComb.mem_symmetricTraceless
/-- info: 'TopComb.mem_symmetricTraceless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_symmetricTraceless

#check TopComb.conj_mem_symmetricTraceless
/-- info: 'TopComb.conj_mem_symmetricTraceless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_symmetricTraceless

#check TopComb.symmetricTracelessRepresentation
/-- info: 'TopComb.symmetricTracelessRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricTracelessRepresentation

#check TopComb.symmetricTracelessRepresentation_apply
/-- info: 'TopComb.symmetricTracelessRepresentation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricTracelessRepresentation_apply

#check TopComb.continuous_symmetricTracelessRepresentation
/-- info: 'TopComb.continuous_symmetricTracelessRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_symmetricTracelessRepresentation

#check TopComb.symmetricTracelessEquiv
/-- info: 'TopComb.symmetricTracelessEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmetricTracelessEquiv

#check TopComb.finrank_symmetricTraceless_three
/-- info: 'TopComb.finrank_symmetricTraceless_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_symmetricTraceless_three

#check TopComb.tracelessSquare
/-- info: 'TopComb.tracelessSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare

#check TopComb.tracelessSquare_coe
/-- info: 'TopComb.tracelessSquare_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare_coe

#check TopComb.tracelessSquare_equivariant
/-- info: 'TopComb.tracelessSquare_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare_equivariant

#check TopComb.tracelessSquare_smul
/-- info: 'TopComb.tracelessSquare_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare_smul

#check TopComb.tracelessSquare_eq_zero_iff
/-- info: 'TopComb.tracelessSquare_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare_eq_zero_iff

#check TopComb.tracelessSquare_neg
/-- info: 'TopComb.tracelessSquare_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tracelessSquare_neg

#check TopComb.isProperMap_tracelessSquare
/-- info: 'TopComb.isProperMap_tracelessSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_tracelessSquare

#check TopComb.degree_tracelessSquare
/-- info: 'TopComb.degree_tracelessSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_tracelessSquare

#check TopComb.FixesInvariantFaces
/-- info: 'TopComb.FixesInvariantFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixesInvariantFaces

#check TopComb.fixesInvariantFaces_barycentricSubdivision
/-- info: 'TopComb.fixesInvariantFaces_barycentricSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixesInvariantFaces_barycentricSubdivision

#check TopComb.realization_smul_coe_apply
/-- info: 'TopComb.realization_smul_coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realization_smul_coe_apply

#check TopComb.support_realization_smul
/-- info: 'TopComb.support_realization_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_realization_smul

#check TopComb.smul_mem_openStarRealization_iff
/-- info: 'TopComb.smul_mem_openStarRealization_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_openStarRealization_iff

#check TopComb.realization_smul_vertex
/-- info: 'TopComb.realization_smul_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realization_smul_vertex

#check TopComb.mem_convexHull_of_support_subset
/-- info: 'TopComb.mem_convexHull_of_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_convexHull_of_support_subset

#check TopComb.segmentPoint
/-- info: 'TopComb.segmentPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segmentPoint

#check TopComb.segmentPoint_val
/-- info: 'TopComb.segmentPoint_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segmentPoint_val

#check TopComb.support_segmentPoint_subset
/-- info: 'TopComb.support_segmentPoint_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_segmentPoint_subset

#check TopComb.exists_homotopy_of_support_subset
/-- info: 'TopComb.exists_homotopy_of_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_of_support_subset

#check TopComb.exists_equivariant_simplicial_approximation
/-- info: 'TopComb.exists_equivariant_simplicial_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_simplicial_approximation

#check TopComb.IteratedVertex
/-- info: 'TopComb.IteratedVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IteratedVertex

#check TopComb.iteratedSubdivision
/-- info: 'TopComb.iteratedSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSubdivision

#check TopComb.iteratedSubdivisionHomeomorph
/-- info: 'TopComb.iteratedSubdivisionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSubdivisionHomeomorph

#check TopComb.iteratedSubdivisionHomeomorph_zero_apply
/-- info: 'TopComb.iteratedSubdivisionHomeomorph_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSubdivisionHomeomorph_zero_apply

#check TopComb.iteratedSubdivisionHomeomorph_succ_apply
/-- info: 'TopComb.iteratedSubdivisionHomeomorph_succ_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSubdivisionHomeomorph_succ_apply

#check TopComb.iteratedVertexMulAction
/-- info: 'TopComb.iteratedVertexMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedVertexMulAction

#check TopComb.isSimplicialAction_iteratedSubdivision
/-- info: 'TopComb.isSimplicialAction_iteratedSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplicialAction_iteratedSubdivision

#check TopComb.iteratedSubdivisionHomeomorph_smul
/-- info: 'TopComb.iteratedSubdivisionHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSubdivisionHomeomorph_smul

#check TopComb.linearCombination_faceBarycenter
/-- info: 'TopComb.linearCombination_faceBarycenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearCombination_faceBarycenter

#check TopComb.linearCombination_mem_of_convex
/-- info: 'TopComb.linearCombination_mem_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearCombination_mem_of_convex

#check TopComb.barycenter_mem_of_convex
/-- info: 'TopComb.barycenter_mem_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.barycenter_mem_of_convex

#check TopComb.norm_sub_barycenter_le
/-- info: 'TopComb.norm_sub_barycenter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sub_barycenter_le

#check TopComb.exists_iteratedSubdivision_mesh
/-- info: 'TopComb.exists_iteratedSubdivision_mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iteratedSubdivision_mesh

#check TopComb.exists_iteratedSubdivision_star_subset
/-- info: 'TopComb.exists_iteratedSubdivision_star_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iteratedSubdivision_star_subset

#check TopComb.exists_equivariant_simplicial_approximation_iteratedSubdivision
/-- info: 'TopComb.exists_equivariant_simplicial_approximation_iteratedSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_simplicial_approximation_iteratedSubdivision
