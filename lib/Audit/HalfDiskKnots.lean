module

import TopComb.TransformationGroups.HalfDiskKnots.Theorems

/-!
# Axiom audit: `O(n)`-manifolds with boundary over the half disk

The public declarations of `TopComb/TransformationGroups/HalfDiskKnots/`, on the manifolds `M(W)` of
Bredon, *Introduction to Compact Transformation Groups*, Section VI.7 (pp. 336–337). Run with
`lake env lean -DwarningAsError=true Audit/HalfDiskKnots.lean`.
-/

#check TopComb.BoundaryCollar.exists_unit_knotDegree_eq
/-- info: 'TopComb.BoundaryCollar.exists_unit_knotDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_unit_knotDegree_eq

#check TopComb.BoundaryCollar.exists_unit_knotDegree_symm
/-- info: 'TopComb.BoundaryCollar.exists_unit_knotDegree_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_unit_knotDegree_symm

#check TopComb.OrientationCover.lift_mk_comap
/-- info: 'TopComb.OrientationCover.lift_mk_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_mk_comap

#check TopComb.OrientationCover.nonempty_homologicalOrientation_of_dense
/-- info: 'TopComb.OrientationCover.nonempty_homologicalOrientation_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.nonempty_homologicalOrientation_of_dense

#check TopComb.OrientationCover.nonempty_homologicalOrientation_of_reflection
/-- info: 'TopComb.OrientationCover.nonempty_homologicalOrientation_of_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.nonempty_homologicalOrientation_of_reflection

#check TopComb.Cech.IsAcyclicPair.of_triple
/-- info: 'TopComb.Cech.IsAcyclicPair.of_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.of_triple

#check TopComb.Cech.IsAcyclicPair.restrictEquiv
/-- info: 'TopComb.Cech.IsAcyclicPair.restrictEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.restrictEquiv

#check TopComb.Cech.isAcyclicPair_of_points
/-- info: 'TopComb.Cech.isAcyclicPair_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclicPair_of_points

#check TopComb.Cech.IsModCohomologyDisk.isAcyclicPair
/-- info: 'TopComb.Cech.IsModCohomologyDisk.isAcyclicPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.isAcyclicPair

#check TopComb.Cech.IsAcyclic.isAcyclicPair
/-- info: 'TopComb.Cech.IsAcyclic.isAcyclicPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.isAcyclicPair

#check TopComb.Cech.IsAcyclicPair.isModCohomologyDisk
/-- info: 'TopComb.Cech.IsAcyclicPair.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.isModCohomologyDisk

#check TopComb.Cech.IsAcyclicPair.isAcyclic
/-- info: 'TopComb.Cech.IsAcyclicPair.isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclicPair.isAcyclic

#check TopComb.GramSpace.isAcyclicPair_strata
/-- info: 'TopComb.GramSpace.isAcyclicPair_strata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclicPair_strata

#check TopComb.GramSpace.nonempty_zeros_homeomorph
/-- info: 'TopComb.GramSpace.nonempty_zeros_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.nonempty_zeros_homeomorph

#check TopComb.GramSpace.isModCohomologyDisk
/-- info: 'TopComb.GramSpace.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isModCohomologyDisk

#check TopComb.GramSpace.isAcyclic
/-- info: 'TopComb.GramSpace.isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GramSpace.isAcyclic

#check TopComb.snocPt
/-- info: 'TopComb.snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snocPt

#check TopComb.initPt
/-- info: 'TopComb.initPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.initPt

#check TopComb.snocPt_last
/-- info: 'TopComb.snocPt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snocPt_last

#check TopComb.initPt_snocPt
/-- info: 'TopComb.initPt_snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.initPt_snocPt

#check TopComb.snocPt_initPt
/-- info: 'TopComb.snocPt_initPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snocPt_initPt

#check TopComb.ext_snocPt
/-- info: 'TopComb.ext_snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ext_snocPt

#check TopComb.norm_snocPt_sq
/-- info: 'TopComb.norm_snocPt_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_snocPt_sq

#check TopComb.norm_eq_iff_snocPt
/-- info: 'TopComb.norm_eq_iff_snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_eq_iff_snocPt

#check TopComb.continuous_snocPt
/-- info: 'TopComb.continuous_snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_snocPt

#check TopComb.continuous_initPt
/-- info: 'TopComb.continuous_initPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_initPt

#check TopComb.smul_snocPt
/-- info: 'TopComb.smul_snocPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_snocPt

#check TopComb.mirrorPt
/-- info: 'TopComb.mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorPt

#check TopComb.mirrorPt_last
/-- info: 'TopComb.mirrorPt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorPt_last

#check TopComb.mirrorPt_mirrorPt
/-- info: 'TopComb.mirrorPt_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorPt_mirrorPt

#check TopComb.mirrorPt_eq_self
/-- info: 'TopComb.mirrorPt_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorPt_eq_self

#check TopComb.norm_mirrorPt
/-- info: 'TopComb.norm_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_mirrorPt

#check TopComb.continuous_mirrorPt
/-- info: 'TopComb.continuous_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_mirrorPt

#check TopComb.foldPt
/-- info: 'TopComb.foldPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPt

#check TopComb.foldPt_last
/-- info: 'TopComb.foldPt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPt_last

#check TopComb.foldPt_of_nonneg
/-- info: 'TopComb.foldPt_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPt_of_nonneg

#check TopComb.foldPt_of_nonpos
/-- info: 'TopComb.foldPt_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPt_of_nonpos

#check TopComb.foldPt_mirrorPt
/-- info: 'TopComb.foldPt_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPt_mirrorPt

#check TopComb.norm_foldPt
/-- info: 'TopComb.norm_foldPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_foldPt

#check TopComb.continuous_foldPt
/-- info: 'TopComb.continuous_foldPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_foldPt

#check TopComb.mem_range_closedBallCollar
/-- info: 'TopComb.mem_range_closedBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_closedBallCollar

#check TopComb.UpperBall
/-- info: 'TopComb.UpperBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall

#check TopComb.UpperBall.cap
/-- info: 'TopComb.UpperBall.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.cap

#check TopComb.UpperBall.flat
/-- info: 'TopComb.UpperBall.flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flat

#check TopComb.UpperBall.mem_cap
/-- info: 'TopComb.UpperBall.mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.mem_cap

#check TopComb.UpperBall.isClosed_cap
/-- info: 'TopComb.UpperBall.isClosed_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.isClosed_cap

#check TopComb.UpperBall.isClosed_flat
/-- info: 'TopComb.UpperBall.isClosed_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.isClosed_flat

#check TopComb.UpperBall.convex_upperBall
/-- info: 'TopComb.UpperBall.convex_upperBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.convex_upperBall

#check TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNat
/-- info: 'TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNat

#check TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap
/-- info: 'TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.instCompactSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap

#check TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNat
/-- info: 'TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNat

#check TopComb.UpperBall.north
/-- info: 'TopComb.UpperBall.north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.north

#check TopComb.UpperBall.segment_ne_zero
/-- info: 'TopComb.UpperBall.segment_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.segment_ne_zero

#check TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap
/-- info: 'TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.instContractibleSpaceElemEuclideanSpaceRealFinHAddNatOfNatCap

#check TopComb.UpperBall.capCollar
/-- info: 'TopComb.UpperBall.capCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.capCollar

#check TopComb.UpperBall.capCollar_bottom
/-- info: 'TopComb.UpperBall.capCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.capCollar_bottom

#check TopComb.UpperBall.range_capCollar_bottom
/-- info: 'TopComb.UpperBall.range_capCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.range_capCollar_bottom

#check TopComb.UpperBall.flatIncl
/-- info: 'TopComb.UpperBall.flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatIncl

#check TopComb.UpperBall.coe_flatIncl
/-- info: 'TopComb.UpperBall.coe_flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.coe_flatIncl

#check TopComb.UpperBall.flatIncl_mem_flat
/-- info: 'TopComb.UpperBall.flatIncl_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatIncl_mem_flat

#check TopComb.UpperBall.isEmbedding_flatIncl
/-- info: 'TopComb.UpperBall.isEmbedding_flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.isEmbedding_flatIncl

#check TopComb.UpperBall.range_flatIncl
/-- info: 'TopComb.UpperBall.range_flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.range_flatIncl

#check TopComb.UpperBall.flatHomeomorph
/-- info: 'TopComb.UpperBall.flatHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatHomeomorph

#check TopComb.UpperBall.flatIncl_flatHomeomorph
/-- info: 'TopComb.UpperBall.flatIncl_flatHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatIncl_flatHomeomorph

#check TopComb.UpperBall.flatIncl_mem_cap
/-- info: 'TopComb.UpperBall.flatIncl_mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatIncl_mem_cap

#check TopComb.DoubleSphere
/-- info: 'TopComb.DoubleSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleSphere

#check TopComb.UpperBall.foldBall
/-- info: 'TopComb.UpperBall.foldBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.foldBall

#check TopComb.UpperBall.inclBall
/-- info: 'TopComb.UpperBall.inclBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.inclBall

#check TopComb.UpperBall.coe_foldBall
/-- info: 'TopComb.UpperBall.coe_foldBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.coe_foldBall

#check TopComb.UpperBall.coe_inclBall
/-- info: 'TopComb.UpperBall.coe_inclBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.coe_inclBall

#check TopComb.UpperBall.foldBall_inclBall
/-- info: 'TopComb.UpperBall.foldBall_inclBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.foldBall_inclBall

#check TopComb.UpperBall.foldSphere
/-- info: 'TopComb.UpperBall.foldSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.foldSphere

#check TopComb.UpperBall.inclSphere
/-- info: 'TopComb.UpperBall.inclSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.inclSphere

#check TopComb.UpperBall.foldSphere_inclSphere
/-- info: 'TopComb.UpperBall.foldSphere_inclSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.foldSphere_inclSphere

#check TopComb.UpperBall.mirrorSphere
/-- info: 'TopComb.UpperBall.mirrorSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.mirrorSphere

#check TopComb.UpperBall.foldSphere_mirrorSphere
/-- info: 'TopComb.UpperBall.foldSphere_mirrorSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.foldSphere_mirrorSphere

#check TopComb.UpperBall.coe_mirrorSphere
/-- info: 'TopComb.UpperBall.coe_mirrorSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.coe_mirrorSphere

#check TopComb.UpperBall.coe_foldSphere
/-- info: 'TopComb.UpperBall.coe_foldSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.coe_foldSphere

#check TopComb.mirrorSign
/-- info: 'TopComb.mirrorSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorSign

#check TopComb.mirrorPt_apply
/-- info: 'TopComb.mirrorPt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorPt_apply

#check TopComb.mirrorLinear
/-- info: 'TopComb.mirrorLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorLinear

#check TopComb.mirrorEquiv
/-- info: 'TopComb.mirrorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorEquiv

#check TopComb.mirrorEquiv_apply
/-- info: 'TopComb.mirrorEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mirrorEquiv_apply

#check TopComb.det_mirrorEquiv
/-- info: 'TopComb.det_mirrorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_mirrorEquiv

#check TopComb.IsProperlyFlat
/-- info: 'TopComb.IsProperlyFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat

#check TopComb.IsProperlyFlat.double
/-- info: 'TopComb.IsProperlyFlat.double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.double

#check TopComb.IsProperlyFlat.mem_double
/-- info: 'TopComb.IsProperlyFlat.mem_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.mem_double

#check TopComb.IsProperlyFlat.mirrorSphere_mem_double
/-- info: 'TopComb.IsProperlyFlat.mirrorSphere_mem_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.mirrorSphere_mem_double

#check TopComb.IsProperlyFlat.halfPt
/-- info: 'TopComb.IsProperlyFlat.halfPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.halfPt

#check TopComb.IsProperlyFlat.coe_halfPt_snd
/-- info: 'TopComb.IsProperlyFlat.coe_halfPt_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.coe_halfPt_snd

#check TopComb.IsProperlyFlat.doubledChart
/-- info: 'TopComb.IsProperlyFlat.doubledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubledChart

#check TopComb.IsProperlyFlat.foldSphere_doubledChart
/-- info: 'TopComb.IsProperlyFlat.foldSphere_doubledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.foldSphere_doubledChart

#check TopComb.IsProperlyFlat.doubledChart_mirrorPt
/-- info: 'TopComb.IsProperlyFlat.doubledChart_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubledChart_mirrorPt

#check TopComb.IsProperlyFlat.doubledChart_pos_iff
/-- info: 'TopComb.IsProperlyFlat.doubledChart_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubledChart_pos_iff

#check TopComb.IsProperlyFlat.injective_doubledChart
/-- info: 'TopComb.IsProperlyFlat.injective_doubledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.injective_doubledChart

#check TopComb.IsProperlyFlat.doubledChart_mem_double
/-- info: 'TopComb.IsProperlyFlat.doubledChart_mem_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubledChart_mem_double

#check TopComb.IsProperlyFlat.doubledChart_zero
/-- info: 'TopComb.IsProperlyFlat.doubledChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubledChart_zero

#check TopComb.IsProperlyFlat.isOpenEmbedding_zeroSection
/-- info: 'TopComb.IsProperlyFlat.isOpenEmbedding_zeroSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isOpenEmbedding_zeroSection

#check TopComb.IsProperlyFlat.isOpenEmbedding_of_injective
/-- info: 'TopComb.IsProperlyFlat.isOpenEmbedding_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isOpenEmbedding_of_injective

#check TopComb.IsProperlyFlat.isClosed_double
/-- info: 'TopComb.IsProperlyFlat.isClosed_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isClosed_double

#check TopComb.IsProperlyFlat.isLocallyFlatAt_double
/-- info: 'TopComb.IsProperlyFlat.isLocallyFlatAt_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isLocallyFlatAt_double

#check TopComb.IsProperlyFlat.exists_orientation_double
/-- info: 'TopComb.IsProperlyFlat.exists_orientation_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_orientation_double

#check TopComb.ballDoubleCollar
/-- info: 'TopComb.ballDoubleCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballDoubleCollar

#check TopComb.chartedSpaceInteriorBall
/-- info: 'TopComb.chartedSpaceInteriorBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartedSpaceInteriorBall

#check TopComb.mem_range_ballDoubleCollar
/-- info: 'TopComb.mem_range_ballDoubleCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_ballDoubleCollar

#check TopComb.nonempty_orientation_sphere
/-- info: 'TopComb.nonempty_orientation_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_sphere

#check TopComb.IsProperlyFlat.foldBall_bottom
/-- info: 'TopComb.IsProperlyFlat.foldBall_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.foldBall_bottom

#check TopComb.IsProperlyFlat.mem_image_ballDoubleCollar
/-- info: 'TopComb.IsProperlyFlat.mem_image_ballDoubleCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.mem_image_ballDoubleCollar

#check TopComb.IsProperlyFlat.isGramFamily_double
/-- info: 'TopComb.IsProperlyFlat.isGramFamily_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isGramFamily_double

#check TopComb.IsProperlyFlat.isGramFamily_restrict
/-- info: 'TopComb.IsProperlyFlat.isGramFamily_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isGramFamily_restrict

#check TopComb.IsProperlyFlat.isOpenEmbedding_inclBall_compl
/-- info: 'TopComb.IsProperlyFlat.isOpenEmbedding_inclBall_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isOpenEmbedding_inclBall_compl

#check TopComb.IsProperlyFlat.exists_isLinearSlice_iff
/-- info: 'TopComb.IsProperlyFlat.exists_isLinearSlice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_isLinearSlice_iff

#check TopComb.IsProperlyFlat.liftPt
/-- info: 'TopComb.IsProperlyFlat.liftPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.liftPt

#check TopComb.IsProperlyFlat.continuous_liftPt
/-- info: 'TopComb.IsProperlyFlat.continuous_liftPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.continuous_liftPt

#check TopComb.IsProperlyFlat.exists_liftPt
/-- info: 'TopComb.IsProperlyFlat.exists_liftPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_liftPt

#check TopComb.IsProperlyFlat.exists_notMem_flat
/-- info: 'TopComb.IsProperlyFlat.exists_notMem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_notMem_flat

#check TopComb.IsProperlyFlat.doubleDegree
/-- info: 'TopComb.IsProperlyFlat.doubleDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubleDegree

#check TopComb.IsProperlyFlat.exists_unit_doubleDegree
/-- info: 'TopComb.IsProperlyFlat.exists_unit_doubleDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_unit_doubleDegree

#check TopComb.IsProperlyFlat.doubleDegree_liftPt_eq
/-- info: 'TopComb.IsProperlyFlat.doubleDegree_liftPt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.doubleDegree_liftPt_eq

#check TopComb.IsProperlyFlat.isUnit_doubleDegree_of_isUnit
/-- info: 'TopComb.IsProperlyFlat.isUnit_doubleDegree_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isUnit_doubleDegree_of_isUnit

#check TopComb.IsProperlyFlat.isUnit_doubleDegree
/-- info: 'TopComb.IsProperlyFlat.isUnit_doubleDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isUnit_doubleDegree

#check TopComb.IsProperlyFlat.exists_isLinearSlice_of_isUnit
/-- info: 'TopComb.IsProperlyFlat.exists_isLinearSlice_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_isLinearSlice_of_isUnit

#check TopComb.IsProperlyFlat.exists_isGramFamily_isUnit
/-- info: 'TopComb.IsProperlyFlat.exists_isGramFamily_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_isGramFamily_isUnit

#check TopComb.IsProperlyFlat.gramAngle_double_comp
/-- info: 'TopComb.IsProperlyFlat.gramAngle_double_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.gramAngle_double_comp

#check TopComb.IsProperlyFlat.gramSpaceOver_equivalent
/-- info: 'TopComb.IsProperlyFlat.gramSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.gramSpaceOver_equivalent

#check TopComb.IsProperlyFlat.connectedSpace_compl
/-- info: 'TopComb.IsProperlyFlat.connectedSpace_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.connectedSpace_compl

#check TopComb.IsProperlyFlat.exists_family
/-- info: 'TopComb.IsProperlyFlat.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_family

#check TopComb.UpperBall.zeroPt
/-- info: 'TopComb.UpperBall.zeroPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.zeroPt

#check TopComb.UpperBall.exists_base_chart
/-- info: 'TopComb.UpperBall.exists_base_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.exists_base_chart

#check TopComb.UpperBall.exists_isLinearBoundarySlice_of_chart
/-- info: 'TopComb.UpperBall.exists_isLinearBoundarySlice_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.exists_isLinearBoundarySlice_of_chart

#check TopComb.UpperBall.norm_flatCollar_sq
/-- info: 'TopComb.UpperBall.norm_flatCollar_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.norm_flatCollar_sq

#check TopComb.UpperBall.continuous_height_snd
/-- info: 'TopComb.UpperBall.continuous_height_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.continuous_height_snd

#check TopComb.UpperBall.flatCollar
/-- info: 'TopComb.UpperBall.flatCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatCollar

#check TopComb.UpperBall.flatCollar_mem_cap
/-- info: 'TopComb.UpperBall.flatCollar_mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatCollar_mem_cap

#check TopComb.UpperBall.flatCollar_last
/-- info: 'TopComb.UpperBall.flatCollar_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatCollar_last

#check TopComb.UpperBall.flatCollar_mem_flat
/-- info: 'TopComb.UpperBall.flatCollar_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatCollar_mem_flat

#check TopComb.UpperBall.isOpenEmbedding_flatCollar
/-- info: 'TopComb.UpperBall.isOpenEmbedding_flatCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.isOpenEmbedding_flatCollar

#check TopComb.UpperBall.exists_flatCollar_notMem
/-- info: 'TopComb.UpperBall.exists_flatCollar_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.exists_flatCollar_notMem

#check TopComb.UpperBall.flatCollar_zeroPt
/-- info: 'TopComb.UpperBall.flatCollar_zeroPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.flatCollar_zeroPt

#check TopComb.UpperBall.exists_isLinearBoundarySlice_of_notMem
/-- info: 'TopComb.UpperBall.exists_isLinearBoundarySlice_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UpperBall.exists_isLinearBoundarySlice_of_notMem

#check TopComb.snocPt_initPt_of_eq_zero
/-- info: 'TopComb.snocPt_initPt_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snocPt_initPt_of_eq_zero

#check TopComb.IsProperlyFlat.flatBallCollar
/-- info: 'TopComb.IsProperlyFlat.flatBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.flatBallCollar

#check TopComb.IsProperlyFlat.rim
/-- info: 'TopComb.IsProperlyFlat.rim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rim

#check TopComb.IsProperlyFlat.isClosed_rim
/-- info: 'TopComb.IsProperlyFlat.isClosed_rim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isClosed_rim

#check TopComb.IsProperlyFlat.mem_image_flatBallCollar
/-- info: 'TopComb.IsProperlyFlat.mem_image_flatBallCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.mem_image_flatBallCollar

#check TopComb.IsProperlyFlat.isGramFamily_flatIncl
/-- info: 'TopComb.IsProperlyFlat.isGramFamily_flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isGramFamily_flatIncl

#check TopComb.IsProperlyFlat.rimChart
/-- info: 'TopComb.IsProperlyFlat.rimChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimChart

#check TopComb.IsProperlyFlat.flatIncl_rimChart
/-- info: 'TopComb.IsProperlyFlat.flatIncl_rimChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.flatIncl_rimChart

#check TopComb.IsProperlyFlat.isOpenEmbedding_rimChart
/-- info: 'TopComb.IsProperlyFlat.isOpenEmbedding_rimChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isOpenEmbedding_rimChart

#check TopComb.IsProperlyFlat.rimChart_mem_rim
/-- info: 'TopComb.IsProperlyFlat.rimChart_mem_rim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimChart_mem_rim

#check TopComb.IsProperlyFlat.rimProductChart
/-- info: 'TopComb.IsProperlyFlat.rimProductChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimProductChart

#check TopComb.IsProperlyFlat.isOpenEmbedding_rimProductChart
/-- info: 'TopComb.IsProperlyFlat.isOpenEmbedding_rimProductChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isOpenEmbedding_rimProductChart

#check TopComb.IsProperlyFlat.rimProductChart_mem_flat
/-- info: 'TopComb.IsProperlyFlat.rimProductChart_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimProductChart_mem_flat

#check TopComb.IsProperlyFlat.rimProductChart_mem_cap
/-- info: 'TopComb.IsProperlyFlat.rimProductChart_mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimProductChart_mem_cap

#check TopComb.IsProperlyFlat.rimProductChart_eq
/-- info: 'TopComb.IsProperlyFlat.rimProductChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimProductChart_eq

#check TopComb.IsProperlyFlat.rimProductChart_mem
/-- info: 'TopComb.IsProperlyFlat.rimProductChart_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.rimProductChart_mem

#check TopComb.IsProperlyFlat.isUnit_circleDegree_rimChart
/-- info: 'TopComb.IsProperlyFlat.isUnit_circleDegree_rimChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isUnit_circleDegree_rimChart

#check TopComb.IsProperlyFlat.exists_isLinearSlice_flatIncl
/-- info: 'TopComb.IsProperlyFlat.exists_isLinearSlice_flatIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_isLinearSlice_flatIncl

#check TopComb.IsProperlyFlat.exists_isLinearBoundarySlice
/-- info: 'TopComb.IsProperlyFlat.exists_isLinearBoundarySlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_isLinearBoundarySlice

#check TopComb.IsLinearBoundarySlice.restrict
/-- info: 'TopComb.IsLinearBoundarySlice.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearBoundarySlice.restrict

#check TopComb.IsLocallySmoothWithBoundary.isLocallySmooth_boundary
/-- info: 'TopComb.IsLocallySmoothWithBoundary.isLocallySmooth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmoothWithBoundary.isLocallySmooth_boundary

#check TopComb.IsLinearBoundarySlice.map
/-- info: 'TopComb.IsLinearBoundarySlice.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearBoundarySlice.map

#check TopComb.IsProperlyFlat.locallySmooth_iff
/-- info: 'TopComb.IsProperlyFlat.locallySmooth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.locallySmooth_iff

#check TopComb.IsProperlyFlat.exists_locallySmooth
/-- info: 'TopComb.IsProperlyFlat.exists_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_locallySmooth

#check TopComb.IsProperlyFlat.equivalent_of_locallySmooth
/-- info: 'TopComb.IsProperlyFlat.equivalent_of_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.equivalent_of_locallySmooth

#check TopComb.IsProperlyFlat.exists_equivariantHomeomorph
/-- info: 'TopComb.IsProperlyFlat.exists_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_equivariantHomeomorph

#check TopComb.IsProperlyFlat.isModCohomologyDisk
/-- info: 'TopComb.IsProperlyFlat.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isModCohomologyDisk

#check TopComb.IsProperlyFlat.isAcyclic
/-- info: 'TopComb.IsProperlyFlat.isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isAcyclic

#check TopComb.IsProperlyFlat.boundarySpace
/-- info: 'TopComb.IsProperlyFlat.boundarySpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.boundarySpace

#check TopComb.IsProperlyFlat.flatIncl_boundarySpace_proj
/-- info: 'TopComb.IsProperlyFlat.flatIncl_boundarySpace_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.flatIncl_boundarySpace_proj

#check TopComb.IsProperlyFlat.isLocallySmooth_boundary
/-- info: 'TopComb.IsProperlyFlat.isLocallySmooth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.isLocallySmooth_boundary

#check TopComb.IsProperlyFlat.chartedSpaceInteriorFlat
/-- info: 'TopComb.IsProperlyFlat.chartedSpaceInteriorFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.chartedSpaceInteriorFlat

#check TopComb.IsProperlyFlat.nonempty_orientation_rimSphere
/-- info: 'TopComb.IsProperlyFlat.nonempty_orientation_rimSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.nonempty_orientation_rimSphere

#check TopComb.IsProperlyFlat.boundary_equivalent
/-- info: 'TopComb.IsProperlyFlat.boundary_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.boundary_equivalent

#check TopComb.IsProperlyFlat.exists_boundary_equivariantHomeomorph
/-- info: 'TopComb.IsProperlyFlat.exists_boundary_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperlyFlat.exists_boundary_equivariantHomeomorph
