module

public import TopComb.TransformationGroups.KnotManifoldPairs
public import TopComb.TransformationGroups.KnotManifoldCells
public import TopComb.TransformationGroups.KnotManifoldOrbits
public import TopComb.TransformationGroups.KnotManifoldPunctured
public import TopComb.TransformationGroups.KnotManifoldGram
public import TopComb.TransformationGroups.KnotManifoldChart
public import TopComb.TransformationGroups.KnotManifoldComplement
public import TopComb.TransformationGroups.KnotManifoldSpheres
public import TopComb.TransformationGroups.KnotManifoldTheorem
public import TopComb.TransformationGroups.KnotManifoldSuspension
public import TopComb.TransformationGroups.KnotManifoldThree
public import TopComb.TransformationGroups.KnotManifoldRoots
public import TopComb.TransformationGroups.KnotManifoldOdd
public import TopComb.TransformationGroups.KnotManifoldCoverings
public import TopComb.TransformationGroups.KnotManifoldBranched
public import TopComb.TransformationGroups.KnotManifoldKnot

/-! # Axiom audit of the library: knot manifolds

Run with `lake env lean -DwarningAsError=true Audit/KnotManifolds.lean`. -/

#check TopComb.Cech.IsAcyclicPair
/-- info: 'TopComb.Cech.IsAcyclicPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair

#check TopComb.Cech.isAcyclicPair_univ
/-- info: 'TopComb.Cech.isAcyclicPair_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_univ

#check TopComb.Cech.IsAcyclicPair.subsingleton_cohomologyIn
/-- info: 'TopComb.Cech.IsAcyclicPair.subsingleton_cohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.subsingleton_cohomologyIn

#check TopComb.Cech.IsAcyclicPair.trans
/-- info: 'TopComb.Cech.IsAcyclicPair.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.trans

#check TopComb.Cech.bijective_restrictMap
/-- info: 'TopComb.Cech.bijective_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap

#check TopComb.Cech.isAcyclicPair_of_bijective
/-- info: 'TopComb.Cech.isAcyclicPair_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_of_bijective

#check TopComb.Cech.isAcyclicPair_of_subset
/-- info: 'TopComb.Cech.isAcyclicPair_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_of_subset

#check TopComb.Cech.restrictEquivOfSubsingleton
/-- info: 'TopComb.Cech.restrictEquivOfSubsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictEquivOfSubsingleton

#check TopComb.Cech.IsAcyclicPair.of_relHomeomorph
/-- info: 'TopComb.Cech.IsAcyclicPair.of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.of_relHomeomorph

#check TopComb.Cech.IsAcyclicPair.comp_relHomeomorph
/-- info: 'TopComb.Cech.IsAcyclicPair.comp_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.comp_relHomeomorph

#check TopComb.Cech.IsAcyclicPair.of_homeomorph
/-- info: 'TopComb.Cech.IsAcyclicPair.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.of_homeomorph

#check TopComb.Cech.IsAcyclicPair.prod
/-- info: 'TopComb.Cech.IsAcyclicPair.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.prod

#check TopComb.Cech.IsAcyclicPair.prodPair
/-- info: 'TopComb.Cech.IsAcyclicPair.prodPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.prodPair

#check TopComb.ParallelPairs
/-- info: 'TopComb.ParallelPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs

#check TopComb.ParallelPairs.isClosedEmbedding_val
/-- info: 'TopComb.ParallelPairs.isClosedEmbedding_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isClosedEmbedding_val

#check TopComb.ParallelPairs.base
/-- info: 'TopComb.ParallelPairs.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.base

#check TopComb.ParallelPairs.continuous_base
/-- info: 'TopComb.ParallelPairs.continuous_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.continuous_base

#check TopComb.ParallelPairs.zeros
/-- info: 'TopComb.ParallelPairs.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.zeros

#check TopComb.ParallelPairs.isClosed_zeros
/-- info: 'TopComb.ParallelPairs.isClosed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isClosed_zeros

#check TopComb.ParallelPairs.eq_zero_of_mem_zeros
/-- info: 'TopComb.ParallelPairs.eq_zero_of_mem_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.eq_zero_of_mem_zeros

#check TopComb.ParallelPairs.map
/-- info: 'TopComb.ParallelPairs.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.map

#check TopComb.ParallelPairs.continuous_map
/-- info: 'TopComb.ParallelPairs.continuous_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.continuous_map

#check TopComb.ParallelPairs.homeomorph
/-- info: 'TopComb.ParallelPairs.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.homeomorph

#check TopComb.ParallelPairs.exists_unit
/-- info: 'TopComb.ParallelPairs.exists_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.exists_unit

#check TopComb.ParallelPairs.height
/-- info: 'TopComb.ParallelPairs.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.height

#check TopComb.ParallelPairs.height_sq
/-- info: 'TopComb.ParallelPairs.height_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.height_sq

#check TopComb.ParallelPairs.height_nonneg
/-- info: 'TopComb.ParallelPairs.height_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.height_nonneg

#check TopComb.ParallelPairs.cellVec
/-- info: 'TopComb.ParallelPairs.cellVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.cellVec

#check TopComb.ParallelPairs.cellVec_add
/-- info: 'TopComb.ParallelPairs.cellVec_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.cellVec_add

#check TopComb.ParallelPairs.norm_cellVec
/-- info: 'TopComb.ParallelPairs.norm_cellVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.norm_cellVec

#check TopComb.ParallelPairs.cellMap
/-- info: 'TopComb.ParallelPairs.cellMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.cellMap

#check TopComb.ParallelPairs.continuous_cellMap
/-- info: 'TopComb.ParallelPairs.continuous_cellMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.continuous_cellMap

#check TopComb.ParallelPairs.face
/-- info: 'TopComb.ParallelPairs.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.face

#check TopComb.ParallelPairs.isClosed_face
/-- info: 'TopComb.ParallelPairs.isClosed_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isClosed_face

#check TopComb.ParallelPairs.zeros_subset_face
/-- info: 'TopComb.ParallelPairs.zeros_subset_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.zeros_subset_face

#check TopComb.ParallelPairs.cellMap_preimage_face
/-- info: 'TopComb.ParallelPairs.cellMap_preimage_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.cellMap_preimage_face

#check TopComb.ParallelPairs.injOn_cellMap
/-- info: 'TopComb.ParallelPairs.injOn_cellMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.injOn_cellMap

#check TopComb.ParallelPairs.surjective_cellMap
/-- info: 'TopComb.ParallelPairs.surjective_cellMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.surjective_cellMap

#check TopComb.ParallelPairs.faceHomeomorph
/-- info: 'TopComb.ParallelPairs.faceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.faceHomeomorph

#check TopComb.ParallelPairs.isAcyclicPair_prod
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_prod

#check TopComb.ParallelPairs.exists_isAcyclicPair
/-- info: 'TopComb.ParallelPairs.exists_isAcyclicPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.exists_isAcyclicPair

#check TopComb.ParallelPairs.isAcyclicPair_of_finrank
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_of_finrank

#check TopComb.Cech.isAcyclicPair_fixedPoints
/-- info: 'TopComb.Cech.isAcyclicPair_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_fixedPoints

#check TopComb.Cech.isAcyclicPair_of_involution
/-- info: 'TopComb.Cech.isAcyclicPair_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_of_involution

#check TopComb.Cech.isAcyclicPair_of_circle
/-- info: 'TopComb.Cech.isAcyclicPair_of_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_of_circle

#check TopComb.ParallelPairs.add_mul_I_sq
/-- info: 'TopComb.ParallelPairs.add_mul_I_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.add_mul_I_sq

#check TopComb.ParallelPairs.surjective_base
/-- info: 'TopComb.ParallelPairs.surjective_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.surjective_base

#check TopComb.ParallelPairs.exists_norm_eq_one_mul
/-- info: 'TopComb.ParallelPairs.exists_norm_eq_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.exists_norm_eq_one_mul

#check TopComb.ParallelPairs.rotate
/-- info: 'TopComb.ParallelPairs.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.rotate

#check TopComb.ParallelPairs.orbitHomeomorph
/-- info: 'TopComb.ParallelPairs.orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.orbitHomeomorph

#check TopComb.ParallelPairs.isAcyclicPair_orbit
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_orbit

#check TopComb.ParallelPairs.fixedPoints_real
/-- info: 'TopComb.ParallelPairs.fixedPoints_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.fixedPoints_real

#check TopComb.ParallelPairs.isAcyclicPair_real
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_real

#check TopComb.ParallelPairs.isAcyclicPair_complex
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_complex

#check TopComb.Cech.compactCohomologyEquiv
/-- info: 'TopComb.Cech.compactCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compactCohomologyEquiv

#check TopComb.Cech.cellCohomologyEquiv
/-- info: 'TopComb.Cech.cellCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellCohomologyEquiv

#check TopComb.Cech.subsingleton_cohomology_cell
/-- info: 'TopComb.Cech.subsingleton_cohomology_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_cell

#check TopComb.Cech.bijective_restrictMap_nestedCells
/-- info: 'TopComb.Cech.bijective_restrictMap_nestedCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_nestedCells

#check TopComb.Cech.isAcyclicPair_nestedCells
/-- info: 'TopComb.Cech.isAcyclicPair_nestedCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_nestedCells

#check TopComb.Cech.pointedCohomologyEquiv
/-- info: 'TopComb.Cech.pointedCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointedCohomologyEquiv

#check TopComb.Cech.isAcyclicPair_compl_cell
/-- info: 'TopComb.Cech.isAcyclicPair_compl_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_compl_cell

#check TopComb.Cech.subsingleton_pointedCohomology_of_compl_cell
/-- info: 'TopComb.Cech.subsingleton_pointedCohomology_of_compl_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_pointedCohomology_of_compl_cell

#check TopComb.Cech.subsingleton_cohomology_of_compl_cell
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_compl_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_compl_cell

#check TopComb.Cech.cohomologyEquivOfComplCell
/-- info: 'TopComb.Cech.cohomologyEquivOfComplCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyEquivOfComplCell

#check TopComb.Cech.cohomologyZeroEquiv
/-- info: 'TopComb.Cech.cohomologyZeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyZeroEquiv

#check TopComb.Frames
/-- info: 'TopComb.Frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Frames

#check TopComb.frameOrbit
/-- info: 'TopComb.frameOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameOrbit

#check TopComb.continuous_frameOrbit
/-- info: 'TopComb.continuous_frameOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frameOrbit

#check TopComb.surjective_frameOrbit
/-- info: 'TopComb.surjective_frameOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_frameOrbit

#check TopComb.compactSpace_frames
/-- info: 'TopComb.compactSpace_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_frames

#check TopComb.GramSpace.continuous_smul_sect
/-- info: 'TopComb.GramSpace.continuous_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.continuous_smul_sect

#check TopComb.GramSpace.surjective_smul_sect
/-- info: 'TopComb.GramSpace.surjective_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.surjective_smul_sect

#check TopComb.GramSpace.frameMap
/-- info: 'TopComb.GramSpace.frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.frameMap

#check TopComb.GramSpace.frameMap_frameOrbit
/-- info: 'TopComb.GramSpace.frameMap_frameOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.frameMap_frameOrbit

#check TopComb.GramSpace.surjective_frameMap
/-- info: 'TopComb.GramSpace.surjective_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.surjective_frameMap

#check TopComb.GramSpace.continuous_frameMap
/-- info: 'TopComb.GramSpace.continuous_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.continuous_frameMap

#check TopComb.GramSpace.injOn_frameMap
/-- info: 'TopComb.GramSpace.injOn_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.injOn_frameMap

#check TopComb.GramSpace.isAcyclicPair_boundary
/-- info: 'TopComb.GramSpace.isAcyclicPair_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclicPair_boundary

#check TopComb.GramSpace.offDiag
/-- info: 'TopComb.GramSpace.offDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.offDiag

#check TopComb.GramSpace.boundaryHomeomorph
/-- info: 'TopComb.GramSpace.boundaryHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.boundaryHomeomorph

#check TopComb.GramSpace.zeros_subset
/-- info: 'TopComb.GramSpace.zeros_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.zeros_subset

#check TopComb.GramSpace.boundaryHomeomorph_preimage_zeros
/-- info: 'TopComb.GramSpace.boundaryHomeomorph_preimage_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.boundaryHomeomorph_preimage_zeros

#check TopComb.GramSpace.nonempty_zerosEquiv
/-- info: 'TopComb.GramSpace.nonempty_zerosEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.nonempty_zerosEquiv

#check TopComb.GramSpace.isAcyclicPair_zeros
/-- info: 'TopComb.GramSpace.isAcyclicPair_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclicPair_zeros

#check TopComb.GramSpace.zerosHomeomorph
/-- info: 'TopComb.GramSpace.zerosHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.zerosHomeomorph

#check TopComb.GramSpace.isAcyclicPair_zeros_singleton
/-- info: 'TopComb.GramSpace.isAcyclicPair_zeros_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclicPair_zeros_singleton

#check TopComb.GramSpace.isAcyclicPair_point
/-- info: 'TopComb.GramSpace.isAcyclicPair_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclicPair_point

#check TopComb.isOpenCell_range_of_finrank
/-- info: 'TopComb.isOpenCell_range_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenCell_range_of_finrank

#check TopComb.KnotChart
/-- info: 'TopComb.KnotChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart

#check TopComb.KnotChart.gram
/-- info: 'TopComb.KnotChart.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.gram

#check TopComb.KnotChart.isProperMap_gram
/-- info: 'TopComb.KnotChart.isProperMap_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isProperMap_gram

#check TopComb.KnotChart.total
/-- info: 'TopComb.KnotChart.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.total

#check TopComb.KnotChart.continuous_total
/-- info: 'TopComb.KnotChart.continuous_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.continuous_total

#check TopComb.KnotChart.coneStructure_eq
/-- info: 'TopComb.KnotChart.coneStructure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.coneStructure_eq

#check TopComb.KnotChart.stabilizer_μ
/-- info: 'TopComb.KnotChart.stabilizer_μ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.stabilizer_μ

#check TopComb.KnotChart.injective_total
/-- info: 'TopComb.KnotChart.injective_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.injective_total

#check TopComb.KnotChart.range_total
/-- info: 'TopComb.KnotChart.range_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.range_total

#check TopComb.KnotChart.isOpenEmbedding_total
/-- info: 'TopComb.KnotChart.isOpenEmbedding_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenEmbedding_total

#check TopComb.KnotChart.isOpenCell_total
/-- info: 'TopComb.KnotChart.isOpenCell_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_total

#check TopComb.KnotChart.coneInterior
/-- info: 'TopComb.KnotChart.coneInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.coneInterior

#check TopComb.KnotChart.range_coneInterior
/-- info: 'TopComb.KnotChart.range_coneInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.range_coneInterior

#check TopComb.KnotChart.isOpenEmbedding_coneInterior
/-- info: 'TopComb.KnotChart.isOpenEmbedding_coneInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenEmbedding_coneInterior

#check TopComb.KnotChart.isOpenCell_interior
/-- info: 'TopComb.KnotChart.isOpenCell_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_interior

#check TopComb.KnotChart.isOpenCell_boundary
/-- info: 'TopComb.KnotChart.isOpenCell_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_boundary

#check TopComb.KnotChart.isOpenCell_knot
/-- info: 'TopComb.KnotChart.isOpenCell_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_knot

#check TopComb.KnotChart.center_mem
/-- info: 'TopComb.KnotChart.center_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.center_mem

#check TopComb.BoundaryCollar.exists_knotChart
/-- info: 'TopComb.BoundaryCollar.exists_knotChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_knotChart

#check TopComb.homeomorphOfRangeEq
/-- info: 'TopComb.homeomorphOfRangeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOfRangeEq

#check TopComb.apply_homeomorphOfRangeEq
/-- info: 'TopComb.apply_homeomorphOfRangeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_homeomorphOfRangeEq

#check TopComb.homeomorphOfRangeEq_preimage
/-- info: 'TopComb.homeomorphOfRangeEq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOfRangeEq_preimage

#check TopComb.Cech.IsAcyclicPair.of_isEmbedding
/-- info: 'TopComb.Cech.IsAcyclicPair.of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.of_isEmbedding

#check TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_mod_two
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_mod_two

#check TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_of_even
/-- info: 'TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_of_even

#check TopComb.KnotChart.Compl
/-- info: 'TopComb.KnotChart.Compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.Compl

#check TopComb.KnotChart.complFamily
/-- info: 'TopComb.KnotChart.complFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.complFamily

#check TopComb.KnotChart.family_eq_zero_iff
/-- info: 'TopComb.KnotChart.family_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.family_eq_zero_iff

#check TopComb.KnotChart.isAcyclicPair_base
/-- info: 'TopComb.KnotChart.isAcyclicPair_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isAcyclicPair_base

#check TopComb.KnotChart.isAcyclicPair_zeros_point
/-- info: 'TopComb.KnotChart.isAcyclicPair_zeros_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isAcyclicPair_zeros_point

#check TopComb.KnotChart.isAcyclicPair_boundary_zeros
/-- info: 'TopComb.KnotChart.isAcyclicPair_boundary_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isAcyclicPair_boundary_zeros

#check TopComb.KnotChart.isEmbedding_compl
/-- info: 'TopComb.KnotChart.isEmbedding_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_compl

#check TopComb.KnotChart.isEmbedding_compl'
/-- info: 'TopComb.KnotChart.isEmbedding_compl'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_compl'

#check TopComb.KnotChart.range_compl
/-- info: 'TopComb.KnotChart.range_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.range_compl

#check TopComb.KnotChart.complHomeomorph
/-- info: 'TopComb.KnotChart.complHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.complHomeomorph

#check TopComb.KnotChart.isAcyclicPair_compl
/-- info: 'TopComb.KnotChart.isAcyclicPair_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isAcyclicPair_compl

#check TopComb.Cech.HasSphereCohomology
/-- info: 'TopComb.Cech.HasSphereCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasSphereCohomology

#check TopComb.Cech.hasSphereCohomology_of_compl_cell
/-- info: 'TopComb.Cech.hasSphereCohomology_of_compl_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereCohomology_of_compl_cell

#check TopComb.Cech.isOpenCell_compl_singleton_sphere
/-- info: 'TopComb.Cech.isOpenCell_compl_singleton_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpenCell_compl_singleton_sphere

#check TopComb.Cech.hasSphereCohomology_unitSphere
/-- info: 'TopComb.Cech.hasSphereCohomology_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereCohomology_unitSphere

#check TopComb.Cech.hasSphereCohomology_of_homeomorph
/-- info: 'TopComb.Cech.hasSphereCohomology_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereCohomology_of_homeomorph

#check TopComb.Cech.IsModCohomologySphere.preconnectedSpace
/-- info: 'TopComb.Cech.IsModCohomologySphere.preconnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.preconnectedSpace

#check TopComb.Cech.IsModCohomologySphere.hasSphereCohomology
/-- info: 'TopComb.Cech.IsModCohomologySphere.hasSphereCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.hasSphereCohomology

#check TopComb.Cech.isModCohomologySphere_of_hasSphereCohomology
/-- info: 'TopComb.Cech.isModCohomologySphere_of_hasSphereCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologySphere_of_hasSphereCohomology

#check TopComb.Cech.IsIntCohomologySphere.hasSphereCohomology
/-- info: 'TopComb.Cech.IsIntCohomologySphere.hasSphereCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.hasSphereCohomology

#check TopComb.Cech.isIntCohomologySphere_of_hasSphereCohomology
/-- info: 'TopComb.Cech.isIntCohomologySphere_of_hasSphereCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_of_hasSphereCohomology

#check TopComb.BoundaryCollar.isLocallyEuclidean_range_bottom
/-- info: 'TopComb.BoundaryCollar.isLocallyEuclidean_range_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isLocallyEuclidean_range_bottom

#check TopComb.BoundaryCollar.exists_notMem_range
/-- info: 'TopComb.BoundaryCollar.exists_notMem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_notMem_range

#check TopComb.BoundaryCollar.isAcyclicPair_compl_boundary
/-- info: 'TopComb.BoundaryCollar.isAcyclicPair_compl_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isAcyclicPair_compl_boundary

#check TopComb.BoundaryCollar.isAcyclicPair_compl_knot
/-- info: 'TopComb.BoundaryCollar.isAcyclicPair_compl_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isAcyclicPair_compl_knot

#check TopComb.BoundaryCollar.exists_compl_cell
/-- info: 'TopComb.BoundaryCollar.exists_compl_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_compl_cell

#check TopComb.isOpenCell_interior_closedBallCollar
/-- info: 'TopComb.isOpenCell_interior_closedBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenCell_interior_closedBallCollar

#check TopComb.exists_compl_cell_knotSpace
/-- info: 'TopComb.exists_compl_cell_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compl_cell_knotSpace

#check TopComb.isModCohomologySphere_knotSpace
/-- info: 'TopComb.isModCohomologySphere_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologySphere_knotSpace

#check TopComb.isIntCohomologySphere_knotSpace
/-- info: 'TopComb.isIntCohomologySphere_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_knotSpace

#check TopComb.Cech.IsShift
/-- info: 'TopComb.Cech.IsShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsShift

#check TopComb.Cech.IsShift.congr
/-- info: 'TopComb.Cech.IsShift.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsShift.congr

#check TopComb.Cech.IsShift.of_homeomorph
/-- info: 'TopComb.Cech.IsShift.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsShift.of_homeomorph

#check TopComb.Cech.IsShift.of_relHomeomorph
/-- info: 'TopComb.Cech.IsShift.of_relHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsShift.of_relHomeomorph

#check TopComb.Cech.IsShift.seg
/-- info: 'TopComb.Cech.IsShift.seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsShift.seg

#check TopComb.ballRel
/-- info: 'TopComb.ballRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballRel

#check TopComb.prodEuclideanIsometry
/-- info: 'TopComb.prodEuclideanIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodEuclideanIsometry

#check TopComb.continuous_height
/-- info: 'TopComb.continuous_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_height

#check TopComb.isClosed_ballRel
/-- info: 'TopComb.isClosed_ballRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_ballRel

#check TopComb.norm_segVec_sq
/-- info: 'TopComb.norm_segVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_segVec_sq

#check TopComb.segBall
/-- info: 'TopComb.segBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segBall

#check TopComb.continuous_segBall
/-- info: 'TopComb.continuous_segBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_segBall

#check TopComb.height_segBall_eq_zero_iff
/-- info: 'TopComb.height_segBall_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_segBall_eq_zero_iff

#check TopComb.segBallProd
/-- info: 'TopComb.segBallProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segBallProd

#check TopComb.continuous_segBallProd
/-- info: 'TopComb.continuous_segBallProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_segBallProd

#check TopComb.segBallProd_preimage
/-- info: 'TopComb.segBallProd_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segBallProd_preimage

#check TopComb.surjective_segBallProd
/-- info: 'TopComb.surjective_segBallProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_segBallProd

#check TopComb.injOn_segBallProd
/-- info: 'TopComb.injOn_segBallProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_segBallProd

#check TopComb.isShift_ball_of_isometry
/-- info: 'TopComb.isShift_ball_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShift_ball_of_isometry

#check TopComb.isShift_ball
/-- info: 'TopComb.isShift_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShift_ball

#check TopComb.ParallelPairs.isShift_zeros
/-- info: 'TopComb.ParallelPairs.isShift_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParallelPairs.isShift_zeros

#check TopComb.Cech.eq_zero_of_two_divisible
/-- info: 'TopComb.Cech.eq_zero_of_two_divisible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_two_divisible

#check TopComb.Cech.subsingleton_of_two_divisible
/-- info: 'TopComb.Cech.subsingleton_of_two_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_two_divisible

#check TopComb.Cech.preconnectedSpace_of_subsingleton_pointed
/-- info: 'TopComb.Cech.preconnectedSpace_of_subsingleton_pointed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preconnectedSpace_of_subsingleton_pointed

#check TopComb.Cech.exists_nsmul_eq_of_subsingleton_mod
/-- info: 'TopComb.Cech.exists_nsmul_eq_of_subsingleton_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_nsmul_eq_of_subsingleton_mod

#check TopComb.Cech.eq_zero_of_subsingleton_mod
/-- info: 'TopComb.Cech.eq_zero_of_subsingleton_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_subsingleton_mod

#check TopComb.Cech.isAcyclicPair_compl_mod_two
/-- info: 'TopComb.Cech.isAcyclicPair_compl_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_compl_mod_two

#check TopComb.Cech.preconnectedSpace_compl
/-- info: 'TopComb.Cech.preconnectedSpace_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preconnectedSpace_compl

#check TopComb.Cech.preconnectedSpace_three
/-- info: 'TopComb.Cech.preconnectedSpace_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preconnectedSpace_three

#check TopComb.Cech.nonempty_relEquiv
/-- info: 'TopComb.Cech.nonempty_relEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_relEquiv

#check TopComb.Cech.exists_two_nsmul_eq
/-- info: 'TopComb.Cech.exists_two_nsmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_two_nsmul_eq

#check TopComb.Cech.subsingleton_cohomology_of_mod_two
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_mod_two

#check TopComb.Cech.nonempty_cohomology_two_equiv
/-- info: 'TopComb.Cech.nonempty_cohomology_two_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_cohomology_two_equiv

#check TopComb.SquareRoot
/-- info: 'TopComb.SquareRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot

#check TopComb.SquareRoot.proj
/-- info: 'TopComb.SquareRoot.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.proj

#check TopComb.SquareRoot.root
/-- info: 'TopComb.SquareRoot.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.root

#check TopComb.SquareRoot.root_sq
/-- info: 'TopComb.SquareRoot.root_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.root_sq

#check TopComb.SquareRoot.continuous_proj
/-- info: 'TopComb.SquareRoot.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.continuous_proj

#check TopComb.SquareRoot.continuous_root
/-- info: 'TopComb.SquareRoot.continuous_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.continuous_root

#check TopComb.SquareRoot.ext
/-- info: 'TopComb.SquareRoot.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.ext

#check TopComb.SquareRoot.homeomorph
/-- info: 'TopComb.SquareRoot.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.homeomorph

#check TopComb.SquareRoot.re_sqrt_pos
/-- info: 'TopComb.SquareRoot.re_sqrt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.re_sqrt_pos

#check TopComb.SquareRoot.sq_mem_slitPlane
/-- info: 'TopComb.SquareRoot.sq_mem_slitPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.sq_mem_slitPlane

#check TopComb.SquareRoot.isLocallyEuclideanAt
/-- info: 'TopComb.SquareRoot.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.isLocallyEuclideanAt

#check TopComb.KnotChart.axis
/-- info: 'TopComb.KnotChart.axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.axis

#check TopComb.KnotChart.coord
/-- info: 'TopComb.KnotChart.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.coord

#check TopComb.KnotChart.coord_axis
/-- info: 'TopComb.KnotChart.coord_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.coord_axis

#check TopComb.KnotChart.continuous_coord
/-- info: 'TopComb.KnotChart.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.continuous_coord

#check TopComb.KnotChart.norm_axis
/-- info: 'TopComb.KnotChart.norm_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.norm_axis

#check TopComb.KnotChart.continuous_axis
/-- info: 'TopComb.KnotChart.continuous_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.continuous_axis

#check TopComb.KnotChart.forall_smul_eq_iff_axis
/-- info: 'TopComb.KnotChart.forall_smul_eq_iff_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.forall_smul_eq_iff_axis

#check TopComb.KnotChart.axisPair
/-- info: 'TopComb.KnotChart.axisPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.axisPair

#check TopComb.KnotChart.isEmbedding_axisPair
/-- info: 'TopComb.KnotChart.isEmbedding_axisPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_axisPair

#check TopComb.KnotChart.norm_pairGram_axisPair
/-- info: 'TopComb.KnotChart.norm_pairGram_axisPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.norm_pairGram_axisPair

#check TopComb.KnotChart.mem_range_axisPair_iff
/-- info: 'TopComb.KnotChart.mem_range_axisPair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.mem_range_axisPair_iff

#check TopComb.KnotChart.axisMap
/-- info: 'TopComb.KnotChart.axisMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.axisMap

#check TopComb.KnotChart.isEmbedding_axisMap
/-- info: 'TopComb.KnotChart.isEmbedding_axisMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_axisMap

#check TopComb.KnotChart.range_axisMap
/-- info: 'TopComb.KnotChart.range_axisMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.range_axisMap

#check TopComb.KnotChart.isOpenCell_preimage_range
/-- info: 'TopComb.KnotChart.isOpenCell_preimage_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_preimage_range

#check TopComb.KnotChart.isOpenCell_roots
/-- info: 'TopComb.KnotChart.isOpenCell_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isOpenCell_roots

#check TopComb.isLocallyEuclidean_roots
/-- info: 'TopComb.isLocallyEuclidean_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_roots

#check TopComb.KnotChart.rootsCell
/-- info: 'TopComb.KnotChart.rootsCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.rootsCell

#check TopComb.KnotChart.complOffDiag
/-- info: 'TopComb.KnotChart.complOffDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.complOffDiag

#check TopComb.KnotChart.isEmbedding_roots
/-- info: 'TopComb.KnotChart.isEmbedding_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_roots

#check TopComb.KnotChart.isEmbedding_roots'
/-- info: 'TopComb.KnotChart.isEmbedding_roots'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isEmbedding_roots'

#check TopComb.KnotChart.range_roots
/-- info: 'TopComb.KnotChart.range_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.range_roots

#check TopComb.KnotChart.rootsHomeomorph
/-- info: 'TopComb.KnotChart.rootsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.rootsHomeomorph

#check TopComb.KnotChart.rootsHomeomorph_preimage
/-- info: 'TopComb.KnotChart.rootsHomeomorph_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.rootsHomeomorph_preimage

#check TopComb.KnotChart.exists_equiv_pairs
/-- info: 'TopComb.KnotChart.exists_equiv_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.exists_equiv_pairs

#check TopComb.KnotChart.rootsPoint
/-- info: 'TopComb.KnotChart.rootsPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.rootsPoint

#check TopComb.KnotChart.rootsPoint_mem
/-- info: 'TopComb.KnotChart.rootsPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.rootsPoint_mem

#check TopComb.KnotChart.isAcyclicPair_rootsPoint
/-- info: 'TopComb.KnotChart.isAcyclicPair_rootsPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotChart.isAcyclicPair_rootsPoint

#check TopComb.gramSpace_cohomology_of_odd
/-- info: 'TopComb.gramSpace_cohomology_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramSpace_cohomology_of_odd

#check TopComb.subgroup_eq_of_index_two
/-- info: 'TopComb.subgroup_eq_of_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroup_eq_of_index_two

#check TopComb.exists_abelianization_generator
/-- info: 'TopComb.exists_abelianization_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_abelianization_generator

#check TopComb.exists_lift_of_covering_two
/-- info: 'TopComb.exists_lift_of_covering_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_of_covering_two

#check TopComb.exists_homeomorph_of_covering_two
/-- info: 'TopComb.exists_homeomorph_of_covering_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_covering_two

#check TopComb.pathConnectedSpace_of_sq
/-- info: 'TopComb.pathConnectedSpace_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathConnectedSpace_of_sq

#check TopComb.IsBranchedDoubleCover
/-- info: 'TopComb.IsBranchedDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover

#check TopComb.IsBranchedDoubleCover.ncard_fiber
/-- info: 'TopComb.IsBranchedDoubleCover.ncard_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover.ncard_fiber

#check TopComb.IsBranchedDoubleCover.ncard_fiber_restrictPreimage
/-- info: 'TopComb.IsBranchedDoubleCover.ncard_fiber_restrictPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover.ncard_fiber_restrictPreimage

#check TopComb.IsBranchedDoubleCover.pathConnectedSpace
/-- info: 'TopComb.IsBranchedDoubleCover.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover.pathConnectedSpace

#check TopComb.IsBranchedDoubleCover.exists_extension
/-- info: 'TopComb.IsBranchedDoubleCover.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover.exists_extension

#check TopComb.IsBranchedDoubleCover.exists_homeomorph
/-- info: 'TopComb.IsBranchedDoubleCover.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBranchedDoubleCover.exists_homeomorph

#check TopComb.SquareRoot.isCoveringMapOn_proj
/-- info: 'TopComb.SquareRoot.isCoveringMapOn_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.isCoveringMapOn_proj

#check TopComb.SquareRoot.ncard_fiber
/-- info: 'TopComb.SquareRoot.ncard_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.ncard_fiber

#check TopComb.SquareRoot.isBranchedDoubleCover
/-- info: 'TopComb.SquareRoot.isBranchedDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.isBranchedDoubleCover

#check TopComb.SquareRoot.baseCongr
/-- info: 'TopComb.SquareRoot.baseCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareRoot.baseCongr

#check TopComb.BoundaryCollar.exists_meridian_generator
/-- info: 'TopComb.BoundaryCollar.exists_meridian_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_meridian_generator

#check TopComb.BoundaryCollar.bottomOffDiag
/-- info: 'TopComb.BoundaryCollar.bottomOffDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottomOffDiag

#check TopComb.BoundaryCollar.isBranchedDoubleCover_proj
/-- info: 'TopComb.BoundaryCollar.isBranchedDoubleCover_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isBranchedDoubleCover_proj

#check TopComb.BoundaryCollar.rootsHomeomorph
/-- info: 'TopComb.BoundaryCollar.rootsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.rootsHomeomorph

#check TopComb.nonempty_chartedSpace_interior_closedBallCollar
/-- info: 'TopComb.nonempty_chartedSpace_interior_closedBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_chartedSpace_interior_closedBallCollar

#check TopComb.isLocallyEuclidean_roots_of_flat
/-- info: 'TopComb.isLocallyEuclidean_roots_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_roots_of_flat

#check TopComb.cohomology_gramSpace_of_odd
/-- info: 'TopComb.cohomology_gramSpace_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_gramSpace_of_odd

#check TopComb.exists_isBranchedDoubleCover
/-- info: 'TopComb.exists_isBranchedDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBranchedDoubleCover

#check TopComb.homeomorph_of_isBranchedDoubleCover
/-- info: 'TopComb.homeomorph_of_isBranchedDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorph_of_isBranchedDoubleCover

#check TopComb.cohomology_knotSpace_of_odd
/-- info: 'TopComb.cohomology_knotSpace_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomology_knotSpace_of_odd
