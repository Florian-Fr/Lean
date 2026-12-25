module

import TopComb.FramedManifolds.AcyclicFibre
import TopComb.FramedManifolds.CapInjective
import TopComb.FramedManifolds.Detection
import TopComb.FramedManifolds.EndDuality
import TopComb.FramedManifolds.EndForm
import TopComb.FramedManifolds.EndIndex
import TopComb.FramedManifolds.FibreComparison
import TopComb.FramedManifolds.FramedTube
import TopComb.FramedManifolds.Index
import TopComb.FramedManifolds.IntegralModel
import TopComb.FramedManifolds.Isotropy
import TopComb.FramedManifolds.LoopCopies
import TopComb.FramedManifolds.LoopFibre
import TopComb.FramedManifolds.NormalCharts
import TopComb.FramedManifolds.NullBordism
import TopComb.FramedManifolds.PairMaps
import TopComb.FramedManifolds.Parallelizable
import TopComb.FramedManifolds.PathPairs
import TopComb.FramedManifolds.PointSets
import TopComb.FramedManifolds.ProductPowers
import TopComb.FramedManifolds.Retraction
import TopComb.FramedManifolds.Signature
import TopComb.FramedManifolds.SphereLoops
import TopComb.FramedManifolds.StableStems
import TopComb.FramedManifolds.TopClass
import TopComb.FramedManifolds.Transfer
import TopComb.FramedManifolds.TubeIndex

/-! # Axiom audit of the library: framed manifolds

Prints the statements on framed manifolds, null-bordisms, the index and the homotopy groups of odd
spheres used for Section VI.9 of Bredon's *Introduction to Compact Transformation Groups* and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FramedManifolds.lean`. -/

#check TopComb.FramedManifolds.subsingleton_absH_of_toAbs
/-- info: 'TopComb.FramedManifolds.subsingleton_absH_of_toAbs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.subsingleton_absH_of_toAbs

#check TopComb.FramedManifolds.fiberClass_ne_zero
/-- info: 'TopComb.FramedManifolds.fiberClass_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.fiberClass_ne_zero

#check TopComb.FramedManifolds.bijective_pairLerayHirsch_endFiber
/-- info: 'TopComb.FramedManifolds.bijective_pairLerayHirsch_endFiber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairLerayHirsch_endFiber

#check TopComb.FramedManifolds.subsingleton_absH_endFiber
/-- info: 'TopComb.FramedManifolds.subsingleton_absH_endFiber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.subsingleton_absH_endFiber

#check TopComb.FramedManifolds.injective_capFundamentalClassOn
/-- info: 'TopComb.FramedManifolds.injective_capFundamentalClassOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_capFundamentalClassOn

#check TopComb.FramedManifolds.exists_restriction_of_cap_eq_zero
/-- info: 'TopComb.FramedManifolds.exists_restriction_of_cap_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_restriction_of_cap_eq_zero

#check TopComb.FramedManifolds.exists_kronecker_ne_zero
/-- info: 'TopComb.FramedManifolds.exists_kronecker_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_kronecker_ne_zero

#check TopComb.FramedManifolds.exists_evalExtend_ne_zero
/-- info: 'TopComb.FramedManifolds.exists_evalExtend_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_evalExtend_ne_zero

#check TopComb.FramedManifolds.cap_evalExtend
/-- info: 'TopComb.FramedManifolds.cap_evalExtend'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cap_evalExtend

#check TopComb.FramedManifolds.evalExtend_pullback
/-- info: 'TopComb.FramedManifolds.evalExtend_pullback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.evalExtend_pullback

#check TopComb.FramedManifolds.chainMap_comp_alexanderWhitneyDiagonal
/-- info: 'TopComb.FramedManifolds.chainMap_comp_alexanderWhitneyDiagonal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.chainMap_comp_alexanderWhitneyDiagonal

#check TopComb.FramedManifolds.exists_endClass
/-- info: 'TopComb.FramedManifolds.exists_endClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_endClass

#check TopComb.FramedManifolds.bijective_copiesPull_sigma
/-- info: 'TopComb.FramedManifolds.bijective_copiesPull_sigma'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_copiesPull_sigma

#check TopComb.FramedManifolds.bijective_copiesPull
/-- info: 'TopComb.FramedManifolds.bijective_copiesPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_copiesPull

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_end
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_end'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_end

#check TopComb.FramedManifolds.Bordism.mem_fibre_congr
/-- info: 'TopComb.FramedManifolds.Bordism.mem_fibre_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.Bordism.mem_fibre_congr

#check TopComb.FramedManifolds.Bordism.exists_push
/-- info: 'TopComb.FramedManifolds.Bordism.exists_push'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.Bordism.exists_push

#check TopComb.FramedManifolds.Bordism.bijective_copiesPull
/-- info: 'TopComb.FramedManifolds.Bordism.bijective_copiesPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.Bordism.bijective_copiesPull

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_bordism
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_bordism'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_bordism

#check TopComb.FramedManifolds.subsingleton_absH_of_loopSpace
/-- info: 'TopComb.FramedManifolds.subsingleton_absH_of_loopSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.subsingleton_absH_of_loopSpace

#check TopComb.FramedManifolds.bijective_absPull_of_fibre
/-- info: 'TopComb.FramedManifolds.bijective_absPull_of_fibre'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_absPull_of_fibre

#check TopComb.FramedManifolds.exists_smooth_injOn_family
/-- info: 'TopComb.FramedManifolds.exists_smooth_injOn_family'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_smooth_injOn_family

#check TopComb.FramedManifolds.exists_isLocalDiffeomorphAt
/-- info: 'TopComb.FramedManifolds.exists_isLocalDiffeomorphAt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_isLocalDiffeomorphAt

#check TopComb.FramedManifolds.exists_framedTube
/-- info: 'TopComb.FramedManifolds.exists_framedTube'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_framedTube

#check TopComb.FramedManifolds.bijective_absPull_homeomorph
/-- info: 'TopComb.FramedManifolds.bijective_absPull_homeomorph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_absPull_homeomorph

#check TopComb.FramedManifolds.absPull_val_eq_zero_iff
/-- info: 'TopComb.FramedManifolds.absPull_val_eq_zero_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.absPull_val_eq_zero_iff

#check TopComb.FramedManifolds.injective_toAbs
/-- info: 'TopComb.FramedManifolds.injective_toAbs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_toAbs

#check TopComb.FramedManifolds.cohomologyCup_toAbs_eq_zero
/-- info: 'TopComb.FramedManifolds.cohomologyCup_toAbs_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cohomologyCup_toAbs_eq_zero

#check TopComb.FramedManifolds.bijective_toAbs_coprod
/-- info: 'TopComb.FramedManifolds.bijective_toAbs_coprod'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_toAbs_coprod

#check TopComb.FramedManifolds.cupIndex_neg
/-- info: 'TopComb.FramedManifolds.cupIndex_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_neg

#check TopComb.FramedManifolds.cupIndex_smul_of_pos
/-- info: 'TopComb.FramedManifolds.cupIndex_smul_of_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_smul_of_pos

#check TopComb.FramedManifolds.cupIndex_smul_eq_zero
/-- info: 'TopComb.FramedManifolds.cupIndex_smul_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_smul_eq_zero

#check TopComb.FramedManifolds.pairIndex_neg
/-- info: 'TopComb.FramedManifolds.pairIndex_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairIndex_neg

#check TopComb.FramedManifolds.pairIndex_smul_of_pos
/-- info: 'TopComb.FramedManifolds.pairIndex_smul_of_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairIndex_smul_of_pos

#check TopComb.FramedManifolds.cupIndex_comp_absPull
/-- info: 'TopComb.FramedManifolds.cupIndex_comp_absPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_comp_absPull

#check TopComb.FramedManifolds.pairIndex_comp_pairPull
/-- info: 'TopComb.FramedManifolds.pairIndex_comp_pairPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairIndex_comp_pairPull

#check TopComb.FramedManifolds.pairIndex_comp_toAbs
/-- info: 'TopComb.FramedManifolds.pairIndex_comp_toAbs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairIndex_comp_toAbs

#check TopComb.FramedManifolds.cupIndex_eq_add
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_add'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_add

#check TopComb.SimplexCochains.Represents.cup_pairing
/-- info: 'TopComb.SimplexCochains.Represents.cup_pairing'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCochains.Represents.cup_pairing

#check TopComb.FramedManifolds.pairPull_slice_eq_zero
/-- info: 'TopComb.FramedManifolds.pairPull_slice_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_slice_eq_zero

#check TopComb.FramedManifolds.IsCollapseEnd.mem_fibre_iff
/-- info: 'TopComb.FramedManifolds.IsCollapseEnd.mem_fibre_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCollapseEnd.mem_fibre_iff

#check TopComb.FramedManifolds.pairPull_end_eq
/-- info: 'TopComb.FramedManifolds.pairPull_end_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_end_eq

#check TopComb.FramedManifolds.sum_transfer_eq_zero
/-- info: 'TopComb.FramedManifolds.sum_transfer_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.sum_transfer_eq_zero

#check TopComb.FramedManifolds.IsCopies.transAt
/-- info: 'TopComb.FramedManifolds.IsCopies.transAt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCopies.transAt

#check TopComb.FramedManifolds.exists_copies
/-- info: 'TopComb.FramedManifolds.exists_copies'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_copies

#check TopComb.FramedManifolds.subsingleton_absH_loopFibre
/-- info: 'TopComb.FramedManifolds.subsingleton_absH_loopFibre'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.subsingleton_absH_loopFibre

#check TopComb.FramedManifolds.subsingleton_absH_cover
/-- info: 'TopComb.FramedManifolds.subsingleton_absH_cover'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.subsingleton_absH_cover

#check TopComb.FramedManifolds.EilenbergMacLaneIsSphere.add_two
/-- info: 'TopComb.FramedManifolds.EilenbergMacLaneIsSphere.add_two'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.EilenbergMacLaneIsSphere.add_two

#check TopComb.FramedManifolds.exists_normalChart
/-- info: 'TopComb.FramedManifolds.exists_normalChart'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_normalChart

#check TopComb.FramedManifolds.exists_orientation_fibre
/-- info: 'TopComb.FramedManifolds.exists_orientation_fibre'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_orientation_fibre

#check TopComb.FramedManifolds.exists_bordism
/-- info: 'TopComb.FramedManifolds.exists_bordism'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_bordism

#check TopComb.FramedManifolds.Bordism.mem_fibre_iff_of_le
/-- info: 'TopComb.FramedManifolds.Bordism.mem_fibre_iff_of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.Bordism.mem_fibre_iff_of_le

#check TopComb.FramedManifolds.Bordism.isCompact_fibre_inter
/-- info: 'TopComb.FramedManifolds.Bordism.isCompact_fibre_inter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.Bordism.isCompact_fibre_inter

#check TopComb.FramedManifolds.pairPull_eq_of_homotopy
/-- info: 'TopComb.FramedManifolds.pairPull_eq_of_homotopy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_eq_of_homotopy

#check TopComb.FramedManifolds.pairPull_eq_zero
/-- info: 'TopComb.FramedManifolds.pairPull_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_eq_zero

#check TopComb.FramedManifolds.bijective_pairPull_of_isOpenEmbedding
/-- info: 'TopComb.FramedManifolds.bijective_pairPull_of_isOpenEmbedding'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairPull_of_isOpenEmbedding

#check TopComb.FramedManifolds.pairPull_family_ext
/-- info: 'TopComb.FramedManifolds.pairPull_family_ext'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_family_ext

#check TopComb.FramedManifolds.bijective_pairPull_starConvex
/-- info: 'TopComb.FramedManifolds.bijective_pairPull_starConvex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairPull_starConvex

#check TopComb.FramedManifolds.bijective_familyPull_sigma
/-- info: 'TopComb.FramedManifolds.bijective_familyPull_sigma'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_familyPull_sigma

#check TopComb.FramedManifolds.bijective_familyPull
/-- info: 'TopComb.FramedManifolds.bijective_familyPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_familyPull

#check TopComb.FramedManifolds.cupIndex_eq_sum
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_sum

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming_of_connected
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming_of_connected'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming_of_connected

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_hasFraming

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_isStablyTrivial
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_isStablyTrivial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_isStablyTrivial

#check TopComb.FramedManifolds.cupIndex_topEval_eq_zero
/-- info: 'TopComb.FramedManifolds.cupIndex_topEval_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_topEval_eq_zero

#check TopComb.FramedManifolds.bijective_absPull_iff
/-- info: 'TopComb.FramedManifolds.bijective_absPull_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_absPull_iff

#check TopComb.FramedManifolds.bijective_pairPull_of_bijective
/-- info: 'TopComb.FramedManifolds.bijective_pairPull_of_bijective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairPull_of_bijective

#check TopComb.FramedManifolds.bijective_pairLerayHirsch_oneClass_iff
/-- info: 'TopComb.FramedManifolds.bijective_pairLerayHirsch_oneClass_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairLerayHirsch_oneClass_iff

#check TopComb.FramedManifolds.bijective_pairLerayHirsch_prod
/-- info: 'TopComb.FramedManifolds.bijective_pairLerayHirsch_prod'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairLerayHirsch_prod

#check TopComb.FramedManifolds.contractibleSpace_pathsFrom
/-- info: 'TopComb.FramedManifolds.contractibleSpace_pathsFrom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.contractibleSpace_pathsFrom

#check TopComb.FramedManifolds.bijective_lerayHirschRestrict_endClass
/-- info: 'TopComb.FramedManifolds.bijective_lerayHirschRestrict_endClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_lerayHirschRestrict_endClass

#check TopComb.FramedManifolds.bijective_pairLerayHirsch_endClass
/-- info: 'TopComb.FramedManifolds.bijective_pairLerayHirsch_endClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_pairLerayHirsch_endClass

#check TopComb.FramedManifolds.surjective_fderiv_of_rightInverse
/-- info: 'TopComb.FramedManifolds.surjective_fderiv_of_rightInverse'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.surjective_fderiv_of_rightInverse

#check TopComb.FramedManifolds.pairPull_linear
/-- info: 'TopComb.FramedManifolds.pairPull_linear'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_linear

#check TopComb.FramedManifolds.FramedEmbedding.transfer_reframe
/-- info: 'TopComb.FramedManifolds.FramedEmbedding.transfer_reframe'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.FramedEmbedding.transfer_reframe

#check TopComb.FramedManifolds.crossClass_one
/-- info: 'TopComb.FramedManifolds.crossClass_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.crossClass_one

#check TopComb.FramedManifolds.transfer_framedPoint_refl
/-- info: 'TopComb.FramedManifolds.transfer_framedPoint_refl'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.transfer_framedPoint_refl

#check TopComb.FramedManifolds.sum_sign_det_eq_zero
/-- info: 'TopComb.FramedManifolds.sum_sign_det_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.sum_sign_det_eq_zero

#check TopComb.FramedManifolds.isEmpty_of_forall_det_pos
/-- info: 'TopComb.FramedManifolds.isEmpty_of_forall_det_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.isEmpty_of_forall_det_pos

#check TopComb.FramedManifolds.injective_toAbs_of_surjective
/-- info: 'TopComb.FramedManifolds.injective_toAbs_of_surjective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_toAbs_of_surjective

#check TopComb.FramedManifolds.injective_toAbs_sliceClass
/-- info: 'TopComb.FramedManifolds.injective_toAbs_sliceClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_toAbs_sliceClass

#check TopComb.FramedManifolds.absPull_cupPow_eq
/-- info: 'TopComb.FramedManifolds.absPull_cupPow_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.absPull_cupPow_eq

#check TopComb.FramedManifolds.exists_absPull_product_eq
/-- info: 'TopComb.FramedManifolds.exists_absPull_product_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_absPull_product_eq

#check TopComb.FramedManifolds.cupPow_ne_zero
/-- info: 'TopComb.FramedManifolds.cupPow_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupPow_ne_zero

#check TopComb.FramedManifolds.bijective_cohomologyCup_right
/-- info: 'TopComb.FramedManifolds.bijective_cohomologyCup_right'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_cohomologyCup_right

#check TopComb.FramedManifolds.exists_retraction
/-- info: 'TopComb.FramedManifolds.exists_retraction'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_retraction

#check TopComb.FramedManifolds.quadIndex_eq_of_linearEquiv
/-- info: 'TopComb.FramedManifolds.quadIndex_eq_of_linearEquiv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_eq_of_linearEquiv

#check TopComb.FramedManifolds.quadIndex_smul_of_pos
/-- info: 'TopComb.FramedManifolds.quadIndex_smul_of_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_smul_of_pos

#check TopComb.FramedManifolds.quadIndex_smul_eq_zero
/-- info: 'TopComb.FramedManifolds.quadIndex_smul_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_smul_eq_zero

#check TopComb.FramedManifolds.quadIndex_weightedSumSquares
/-- info: 'TopComb.FramedManifolds.quadIndex_weightedSumSquares'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_weightedSumSquares

#check TopComb.FramedManifolds.quadIndex_pi
/-- info: 'TopComb.FramedManifolds.quadIndex_pi'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_pi

#check TopComb.FramedManifolds.quadIndex_prod
/-- info: 'TopComb.FramedManifolds.quadIndex_prod'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_prod

#check TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic'
/-- info: 'TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic''
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic'

#check TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic
/-- info: 'TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic

#check TopComb.FramedManifolds.quadIndex_eq_zero_of_orthogonal
/-- info: 'TopComb.FramedManifolds.quadIndex_eq_zero_of_orthogonal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.quadIndex_eq_zero_of_orthogonal

#check TopComb.FramedManifolds.exists_isNConnected_toSphere
/-- info: 'TopComb.FramedManifolds.exists_isNConnected_toSphere'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_isNConnected_toSphere

#check TopComb.FramedManifolds.injective_absPull_of_isNConnected
/-- info: 'TopComb.FramedManifolds.injective_absPull_of_isNConnected'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_absPull_of_isNConnected

#check TopComb.FramedManifolds.injective_cube
/-- info: 'TopComb.FramedManifolds.injective_cube'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.injective_cube

#check TopComb.FramedManifolds.bijective_toAbs_point
/-- info: 'TopComb.FramedManifolds.bijective_toAbs_point'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_toAbs_point

#check TopComb.FramedManifolds.exists_isNConnected_loopSph
/-- info: 'TopComb.FramedManifolds.exists_isNConnected_loopSph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_isNConnected_loopSph

#check TopComb.FramedManifolds.bijective_cohomologyCup_loopSph
/-- info: 'TopComb.FramedManifolds.bijective_cohomologyCup_loopSph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_cohomologyCup_loopSph

#check TopComb.FramedManifolds.eilenbergMacLaneIsSphere_one
/-- info: 'TopComb.FramedManifolds.eilenbergMacLaneIsSphere_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.eilenbergMacLaneIsSphere_one

#check TopComb.FramedManifolds.eilenbergMacLaneIsSphere_odd
/-- info: 'TopComb.FramedManifolds.eilenbergMacLaneIsSphere_odd'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.eilenbergMacLaneIsSphere_odd

#check TopComb.FramedManifolds.isAddTorsion_homotopyGroup_sph
/-- info: 'TopComb.FramedManifolds.isAddTorsion_homotopyGroup_sph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.isAddTorsion_homotopyGroup_sph

#check TopComb.FramedManifolds.exists_pow_eq_one_homotopyGroup_onePoint
/-- info: 'TopComb.FramedManifolds.exists_pow_eq_one_homotopyGroup_onePoint'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_pow_eq_one_homotopyGroup_onePoint

#check TopComb.FramedManifolds.finiteDimensional_absH
/-- info: 'TopComb.FramedManifolds.finiteDimensional_absH'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.finiteDimensional_absH

#check TopComb.FramedManifolds.exists_liftChain_eq
/-- info: 'TopComb.FramedManifolds.exists_liftChain_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_liftChain_eq

#check TopComb.FramedManifolds.topEval_apply
/-- info: 'TopComb.FramedManifolds.topEval_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.topEval_apply

#check TopComb.FramedManifolds.bijective_topEval
/-- info: 'TopComb.FramedManifolds.bijective_topEval'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_topEval

#check TopComb.FramedManifolds.exists_eq_smul
/-- info: 'TopComb.FramedManifolds.exists_eq_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.exists_eq_smul

#check TopComb.FramedManifolds.pairPull_cupPull
/-- info: 'TopComb.FramedManifolds.pairPull_cupPull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.pairPull_cupPull

#check TopComb.FramedManifolds.cupPull_comp
/-- info: 'TopComb.FramedManifolds.cupPull_comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupPull_comp

#check TopComb.FramedManifolds.FramedEmbedding.transfer_eq_of_pairPull_eq
/-- info: 'TopComb.FramedManifolds.FramedEmbedding.transfer_eq_of_pairPull_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.FramedEmbedding.transfer_eq_of_pairPull_eq

#check TopComb.FramedManifolds.FramedEmbedding.transfer_comp_eq
/-- info: 'TopComb.FramedManifolds.FramedEmbedding.transfer_comp_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.FramedEmbedding.transfer_comp_eq

#check TopComb.FramedManifolds.sum_transfer_eq
/-- info: 'TopComb.FramedManifolds.sum_transfer_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.sum_transfer_eq

#check TopComb.FramedManifolds.bijective_crossClass
/-- info: 'TopComb.FramedManifolds.bijective_crossClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.bijective_crossClass

#check TopComb.FramedManifolds.FramedEmbedding.surjective_transfer
/-- info: 'TopComb.FramedManifolds.FramedEmbedding.surjective_transfer'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.FramedEmbedding.surjective_transfer

#check TopComb.FramedManifolds.cupIndex_eq_zero_of_tube
/-- info: 'TopComb.FramedManifolds.cupIndex_eq_zero_of_tube'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.cupIndex_eq_zero_of_tube
