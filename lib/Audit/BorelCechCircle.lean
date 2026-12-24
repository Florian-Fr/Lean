module

import TopComb.Cech.OpenUnionGluing
import TopComb.BorelCech.GysinCover
import TopComb.BorelCech.GysinFree
import TopComb.BorelCech.GysinProducts
import TopComb.BorelCech.GysinThom
import TopComb.BorelCech.GysinOver
import TopComb.BorelCech.GysinSequence
import TopComb.BorelCech.GysinModule
import TopComb.BorelCech.CircleGysin
import TopComb.Cech.ClosedMapTaut
import TopComb.Cech.ClosedMapLocal
import TopComb.BorelCech.GysinOrbitMaps
import TopComb.BorelCech.CircleOrbits
import TopComb.Cech.ClosedUnionPair
import TopComb.BorelCech.SubspaceSequence
import TopComb.BorelCech.TrivialActions
import TopComb.BorelCech.CircleSequence
import TopComb.BorelCech.CircleVanishing
import TopComb.BorelCech.CircleLocalization
import TopComb.BorelCech.CircleComponents
import TopComb.BorelCech.CircleDuality
import TopComb.BorelCech.CircleFixedDuality

/-! # Axiom audit of the library: the Gysin sequence of equivariant Čech cohomology and circle actions

Prints the statements of the modules `TopComb.BorelCech.Gysin*`, `TopComb.BorelCech.Circle*`,
`TopComb.BorelCech.SubspaceSequence`, `TopComb.BorelCech.TrivialActions`,
`TopComb.Cech.ClosedMapTaut`, `TopComb.Cech.ClosedMapLocal`, `TopComb.Cech.ClosedUnionPair` and
`TopComb.Cech.OpenUnionGluing` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BorelCechCircle.lean`. -/

#check TopComb.Smith.exists_forall_restrict_family_eq
/-- info: 'TopComb.Smith.exists_forall_restrict_family_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_forall_restrict_family_eq

#check TopComb.Smith.cohomologyMap_eq_of_restrict
/-- info: 'TopComb.Smith.cohomologyMap_eq_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_eq_of_restrict

#check TopComb.Cech.nonempty_iInter_trace
/-- info: 'TopComb.Cech.nonempty_iInter_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_iInter_trace

#check TopComb.Cech.sigmaTrace
/-- info: 'TopComb.Cech.sigmaTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaTrace

#check TopComb.Cech.sigmaTrace_mapsTo
/-- info: 'TopComb.Cech.sigmaTrace_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaTrace_mapsTo

#check TopComb.Cech.sigmaVertex
/-- info: 'TopComb.Cech.sigmaVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaVertex

#check TopComb.Cech.isProjectionAlong_sigmaVertex
/-- info: 'TopComb.Cech.isProjectionAlong_sigmaVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isProjectionAlong_sigmaVertex

#check TopComb.Cech.nonempty_iInter_sigmaVertex
/-- info: 'TopComb.Cech.nonempty_iInter_sigmaVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_iInter_sigmaVertex

#check TopComb.Cech.sigmaIncl
/-- info: 'TopComb.Cech.sigmaIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaIncl

#check TopComb.Cech.sigmaIncl_mapsTo
/-- info: 'TopComb.Cech.sigmaIncl_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaIncl_mapsTo

#check TopComb.Cech.sigmaTrace_sigmaIncl
/-- info: 'TopComb.Cech.sigmaTrace_sigmaIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sigmaTrace_sigmaIncl

#check TopComb.Cech.cohomologyMap_sigmaVertex
/-- info: 'TopComb.Cech.cohomologyMap_sigmaVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_sigmaVertex

#check TopComb.Cech.exists_forall_restrict_open_eq
/-- info: 'TopComb.Cech.exists_forall_restrict_open_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_forall_restrict_open_eq

#check TopComb.BorelCech.HasSliceCover
/-- info: 'TopComb.BorelCech.HasSliceCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover

#check TopComb.BorelCech.HasSliceCover.free
/-- info: 'TopComb.BorelCech.HasSliceCover.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.free

#check TopComb.BorelCech.HasSliceCover.comap
/-- info: 'TopComb.BorelCech.HasSliceCover.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.comap

#check TopComb.BorelCech.HasSliceCover.exists_sections
/-- info: 'TopComb.BorelCech.HasSliceCover.exists_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.exists_sections

#check TopComb.BorelCech.HasSliceCover.exists_label
/-- info: 'TopComb.BorelCech.HasSliceCover.exists_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.exists_label

#check TopComb.BorelCech.HasSliceCover.of_finitistic
/-- info: 'TopComb.BorelCech.HasSliceCover.of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.of_finitistic

#check TopComb.BorelCech.HasSliceCover.exists_trivializations
/-- info: 'TopComb.BorelCech.HasSliceCover.exists_trivializations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.exists_trivializations

#check TopComb.BorelCech.hasSliceCover_stage
/-- info: 'TopComb.BorelCech.hasSliceCover_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.hasSliceCover_stage

#check TopComb.BorelCech.hasSliceCover_stage_prod
/-- info: 'TopComb.BorelCech.hasSliceCover_stage_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.hasSliceCover_stage_prod

#check TopComb.BorelCech.FreeGysin.cylinderOver
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderOver

#check TopComb.BorelCech.FreeGysin.cylinderOver_subset
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderOver_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderOver_subset

#check TopComb.BorelCech.FreeGysin.orbitPullback
/-- info: 'TopComb.BorelCech.FreeGysin.orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.orbitPullback

#check TopComb.BorelCech.FreeGysin.cylinderPullback
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderPullback

#check TopComb.BorelCech.FreeGysin.preimage_incl_cylinderOver
/-- info: 'TopComb.BorelCech.FreeGysin.preimage_incl_cylinderOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.preimage_incl_cylinderOver

#check TopComb.BorelCech.FreeGysin.univ_subset_incl_preimage
/-- info: 'TopComb.BorelCech.FreeGysin.univ_subset_incl_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.univ_subset_incl_preimage

#check TopComb.BorelCech.FreeGysin.bottomRestrict
/-- info: 'TopComb.BorelCech.FreeGysin.bottomRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomRestrict

#check TopComb.BorelCech.FreeGysin.euler
/-- info: 'TopComb.BorelCech.FreeGysin.euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.euler

#check TopComb.BorelCech.FreeGysin.eulerCup
/-- info: 'TopComb.BorelCech.FreeGysin.eulerCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.eulerCup

#check TopComb.BorelCech.FreeGysin.thomCup
/-- info: 'TopComb.BorelCech.FreeGysin.thomCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.thomCup

#check TopComb.BorelCech.FreeGysin.thomCup_apply
/-- info: 'TopComb.BorelCech.FreeGysin.thomCup_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.thomCup_apply

#check TopComb.BorelCech.FreeGysin.bijective_bottomRestrict
/-- info: 'TopComb.BorelCech.FreeGysin.bijective_bottomRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bijective_bottomRestrict

#check TopComb.BorelCech.FreeGysin.bottomEquiv
/-- info: 'TopComb.BorelCech.FreeGysin.bottomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomEquiv

#check TopComb.BorelCech.FreeGysin.bottomRestrict_bottomEquiv
/-- info: 'TopComb.BorelCech.FreeGysin.bottomRestrict_bottomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomRestrict_bottomEquiv

#check TopComb.BorelCech.FreeGysin.bottomEquiv_orbitPullback
/-- info: 'TopComb.BorelCech.FreeGysin.bottomEquiv_orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomEquiv_orbitPullback

#check TopComb.BorelCech.FreeGysin.bijective_cylinderPullback
/-- info: 'TopComb.BorelCech.FreeGysin.bijective_cylinderPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bijective_cylinderPullback

#check TopComb.BorelCech.FreeGysin.cylinderPullback_euler
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderPullback_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderPullback_euler

#check TopComb.BorelCech.FreeGysin.cylinderPullback_eulerCup
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderPullback_eulerCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderPullback_eulerCup

#check TopComb.BorelCech.FreeGysin.thomEquiv
/-- info: 'TopComb.BorelCech.FreeGysin.thomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.thomEquiv

#check TopComb.BorelCech.FreeGysin.thomEquiv_apply
/-- info: 'TopComb.BorelCech.FreeGysin.thomEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.thomEquiv_apply

#check TopComb.BorelCech.FreeGysin.boundary
/-- info: 'TopComb.BorelCech.FreeGysin.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.boundary

#check TopComb.BorelCech.FreeGysin.thomCup_boundary
/-- info: 'TopComb.BorelCech.FreeGysin.thomCup_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.thomCup_boundary

#check TopComb.BorelCech.FreeGysin.exact_eulerCup_pullback
/-- info: 'TopComb.BorelCech.FreeGysin.exact_eulerCup_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.exact_eulerCup_pullback

#check TopComb.BorelCech.FreeGysin.exact_pullback_boundary
/-- info: 'TopComb.BorelCech.FreeGysin.exact_pullback_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.exact_pullback_boundary

#check TopComb.BorelCech.FreeGysin.exact_boundary_eulerCup
/-- info: 'TopComb.BorelCech.FreeGysin.exact_boundary_eulerCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.exact_boundary_eulerCup

#check TopComb.BorelCech.FreeGysin.injective_orbitPullback
/-- info: 'TopComb.BorelCech.FreeGysin.injective_orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.injective_orbitPullback

#check TopComb.BorelCech.FreeGysin.bijective_orbitPullback
/-- info: 'TopComb.BorelCech.FreeGysin.bijective_orbitPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bijective_orbitPullback

#check TopComb.BorelCech.cechCup_comm
/-- info: 'TopComb.BorelCech.cechCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cechCup_comm

#check TopComb.BorelCech.cup_comm
/-- info: 'TopComb.BorelCech.cup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_comm

#check TopComb.BorelCech.FreeGysin.bottomEquiv_cup
/-- info: 'TopComb.BorelCech.FreeGysin.bottomEquiv_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomEquiv_cup

#check TopComb.BorelCech.FreeGysin.boundary_cup
/-- info: 'TopComb.BorelCech.FreeGysin.boundary_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.boundary_cup

#check TopComb.BorelCech.FreeGysin.neg_one_pow_eq
/-- info: 'TopComb.BorelCech.FreeGysin.neg_one_pow_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.neg_one_pow_eq

#check TopComb.BorelCech.FreeGysin.boundary_pullback_cup
/-- info: 'TopComb.BorelCech.FreeGysin.boundary_pullback_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.boundary_pullback_cup

#check TopComb.BorelCech.FreeGysin.orbitMk_preimage_subset
/-- info: 'TopComb.BorelCech.FreeGysin.orbitMk_preimage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.orbitMk_preimage_subset

#check TopComb.BorelCech.FreeGysin.cylinderOver_subset_preimage
/-- info: 'TopComb.BorelCech.FreeGysin.cylinderOver_subset_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cylinderOver_subset_preimage

#check TopComb.BorelCech.FreeGysin.bottom_union_subset_preimage
/-- info: 'TopComb.BorelCech.FreeGysin.bottom_union_subset_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottom_union_subset_preimage

#check TopComb.BorelCech.FreeGysin.cohomologyMap_euler
/-- info: 'TopComb.BorelCech.FreeGysin.cohomologyMap_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cohomologyMap_euler

#check TopComb.BorelCech.FreeGysin.cohomologyMap_thomCup
/-- info: 'TopComb.BorelCech.FreeGysin.cohomologyMap_thomCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.cohomologyMap_thomCup

#check TopComb.BorelCech.FreeGysin.bottomEquiv_naturality
/-- info: 'TopComb.BorelCech.FreeGysin.bottomEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.bottomEquiv_naturality

#check TopComb.BorelCech.FreeGysin.boundary_naturality
/-- info: 'TopComb.BorelCech.FreeGysin.boundary_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FreeGysin.boundary_naturality

#check TopComb.BorelCech.exists_sliceThomClass
/-- info: 'TopComb.BorelCech.exists_sliceThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_sliceThomClass

#check TopComb.BorelCech.sliceThomClass
/-- info: 'TopComb.BorelCech.sliceThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sliceThomClass

#check TopComb.BorelCech.isBundleClass_sliceThomClass
/-- info: 'TopComb.BorelCech.isBundleClass_sliceThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isBundleClass_sliceThomClass

#check TopComb.BorelCech.isThom_sliceThomClass
/-- info: 'TopComb.BorelCech.isThom_sliceThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isThom_sliceThomClass

#check TopComb.BorelCech.cohomologyMap_sliceThomClass
/-- info: 'TopComb.BorelCech.cohomologyMap_sliceThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyMap_sliceThomClass

#check TopComb.BorelCech.sliceEuler
/-- info: 'TopComb.BorelCech.sliceEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sliceEuler

#check TopComb.BorelCech.cohomologyMap_sliceEuler
/-- info: 'TopComb.BorelCech.cohomologyMap_sliceEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyMap_sliceEuler

#check TopComb.BorelCech.preimage_orbitSet_subset
/-- info: 'TopComb.BorelCech.preimage_orbitSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.preimage_orbitSet_subset

#check TopComb.BorelCech.totalPull
/-- info: 'TopComb.BorelCech.totalPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totalPull

#check TopComb.BorelCech.sliceIncl
/-- info: 'TopComb.BorelCech.sliceIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sliceIncl

#check TopComb.BorelCech.subset_preimage_sliceIncl
/-- info: 'TopComb.BorelCech.subset_preimage_sliceIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subset_preimage_sliceIncl

#check TopComb.BorelCech.cohomologyMap_totalPull
/-- info: 'TopComb.BorelCech.cohomologyMap_totalPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyMap_totalPull

#check TopComb.BorelCech.totalPull_fibreMapOver
/-- info: 'TopComb.BorelCech.totalPull_fibreMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totalPull_fibreMapOver

#check TopComb.BorelCech.cup_restrict_empty
/-- info: 'TopComb.BorelCech.cup_restrict_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_restrict_empty

#check TopComb.BorelCech.cup_restrict_empty'
/-- info: 'TopComb.BorelCech.cup_restrict_empty'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_restrict_empty'

#check TopComb.BorelCech.bijective_cohomologyMap_id_of_eq
/-- info: 'TopComb.BorelCech.bijective_cohomologyMap_id_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_cohomologyMap_id_of_eq

#check TopComb.BorelCech.HasSliceCover.prod
/-- info: 'TopComb.BorelCech.HasSliceCover.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasSliceCover.prod

#check TopComb.BorelCech.overEuler
/-- info: 'TopComb.BorelCech.overEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overEuler

#check TopComb.BorelCech.mapOver_overEuler
/-- info: 'TopComb.BorelCech.mapOver_overEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_overEuler

#check TopComb.BorelCech.fromPoint_overEuler
/-- info: 'TopComb.BorelCech.fromPoint_overEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromPoint_overEuler

#check TopComb.BorelCech.act_overEuler
/-- info: 'TopComb.BorelCech.act_overEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_overEuler

#check TopComb.BorelCech.overBoundary
/-- info: 'TopComb.BorelCech.overBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overBoundary

#check TopComb.BorelCech.overBoundary_apply
/-- info: 'TopComb.BorelCech.overBoundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overBoundary_apply

#check TopComb.BorelCech.exact_act_fibreMapOver
/-- info: 'TopComb.BorelCech.exact_act_fibreMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_act_fibreMapOver

#check TopComb.BorelCech.exact_fibreMapOver_overBoundary
/-- info: 'TopComb.BorelCech.exact_fibreMapOver_overBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_fibreMapOver_overBoundary

#check TopComb.BorelCech.exact_overBoundary_act
/-- info: 'TopComb.BorelCech.exact_overBoundary_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_overBoundary_act

#check TopComb.BorelCech.injective_fibreMapOver
/-- info: 'TopComb.BorelCech.injective_fibreMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_fibreMapOver

#check TopComb.BorelCech.bijective_fibreMapOver
/-- info: 'TopComb.BorelCech.bijective_fibreMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fibreMapOver

#check TopComb.BorelCech.overBoundary_naturality
/-- info: 'TopComb.BorelCech.overBoundary_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overBoundary_naturality

#check TopComb.BorelCech.overBoundary_cup
/-- info: 'TopComb.BorelCech.overBoundary_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overBoundary_cup

#check TopComb.BorelCech.bijective_totalPull_stage
/-- info: 'TopComb.BorelCech.bijective_totalPull_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_totalPull_stage

#check TopComb.BorelCech.eulerClass
/-- info: 'TopComb.BorelCech.eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerClass

#check TopComb.BorelCech.toStage_eulerClass
/-- info: 'TopComb.BorelCech.toStage_eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_eulerClass

#check TopComb.BorelCech.boundary
/-- info: 'TopComb.BorelCech.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.boundary

#check TopComb.BorelCech.toStage_boundary
/-- info: 'TopComb.BorelCech.toStage_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_boundary

#check TopComb.BorelCech.fibreMapOver_toStage
/-- info: 'TopComb.BorelCech.fibreMapOver_toStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_toStage

#check TopComb.BorelCech.stagePoint
/-- info: 'TopComb.BorelCech.stagePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stagePoint

#check TopComb.BorelCech.exact_act_fibreMap
/-- info: 'TopComb.BorelCech.exact_act_fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_act_fibreMap

#check TopComb.BorelCech.exact_fibreMap_boundary
/-- info: 'TopComb.BorelCech.exact_fibreMap_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_fibreMap_boundary

#check TopComb.BorelCech.exact_boundary_act
/-- info: 'TopComb.BorelCech.exact_boundary_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_boundary_act

#check TopComb.BorelCech.injective_fibreMap
/-- info: 'TopComb.BorelCech.injective_fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_fibreMap

#check TopComb.BorelCech.bijective_fibreMap
/-- info: 'TopComb.BorelCech.bijective_fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fibreMap

#check TopComb.BorelCech.boundary_naturality
/-- info: 'TopComb.BorelCech.boundary_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.boundary_naturality

#check TopComb.BorelCech.boundary_cup
/-- info: 'TopComb.BorelCech.boundary_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.boundary_cup

#check TopComb.BorelCech.boundary_fibreMap_cup
/-- info: 'TopComb.BorelCech.boundary_fibreMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.boundary_fibreMap_cup

#check TopComb.BorelCech.TotallyNonhomologous
/-- info: 'TopComb.BorelCech.TotallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TotallyNonhomologous

#check TopComb.BorelCech.isGysinSequence
/-- info: 'TopComb.BorelCech.isGysinSequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isGysinSequence

#check TopComb.BorelCech.totallyNonhomologous_iff
/-- info: 'TopComb.BorelCech.totallyNonhomologous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totallyNonhomologous_iff

#check TopComb.BorelCech.bijective_act_eulerClass
/-- info: 'TopComb.BorelCech.bijective_act_eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_act_eulerClass

#check TopComb.BorelCech.rankENat_cohomology_le
/-- info: 'TopComb.BorelCech.rankENat_cohomology_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rankENat_cohomology_le

#check TopComb.BorelCech.rankENat_cohomology_eq_iff
/-- info: 'TopComb.BorelCech.rankENat_cohomology_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rankENat_cohomology_eq_iff

#check TopComb.BorelCech.free_cohomology
/-- info: 'TopComb.BorelCech.free_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.free_cohomology

#check TopComb.BorelCech.classifyingCup
/-- info: 'TopComb.BorelCech.classifyingCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.classifyingCup

#check TopComb.BorelCech.eulerPow
/-- info: 'TopComb.BorelCech.eulerPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerPow

#check TopComb.BorelCech.fibreMapOver_one
/-- info: 'TopComb.BorelCech.fibreMapOver_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_one

#check TopComb.BorelCech.act_eulerPow
/-- info: 'TopComb.BorelCech.act_eulerPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_eulerPow

#check TopComb.BorelCech.act_classifyingCohomology
/-- info: 'TopComb.BorelCech.act_classifyingCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_classifyingCohomology

#check TopComb.BorelCech.eulerPow_cup
/-- info: 'TopComb.BorelCech.eulerPow_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerPow_cup

#check TopComb.BorelCech.isGysinSequence_point
/-- info: 'TopComb.BorelCech.isGysinSequence_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isGysinSequence_point

#check TopComb.BorelCech.bijective_act_eulerClass_point
/-- info: 'TopComb.BorelCech.bijective_act_eulerClass_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_act_eulerClass_point

#check TopComb.BorelCech.bijective_smul_eulerPow
/-- info: 'TopComb.BorelCech.bijective_smul_eulerPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_smul_eulerPow

#check TopComb.BorelCech.subsingleton_classifyingCohomology
/-- info: 'TopComb.BorelCech.subsingleton_classifyingCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_classifyingCohomology

#check TopComb.BorelCech.baseEquiv
/-- info: 'TopComb.BorelCech.baseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.baseEquiv

#check TopComb.BorelCech.baseEquiv_cup
/-- info: 'TopComb.BorelCech.baseEquiv_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.baseEquiv_cup

#check TopComb.BorelCech.baseEquiv_one
/-- info: 'TopComb.BorelCech.baseEquiv_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.baseEquiv_one

#check TopComb.BorelCech.eulerElement
/-- info: 'TopComb.BorelCech.eulerElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerElement

#check TopComb.BorelCech.eulerElement_pow
/-- info: 'TopComb.BorelCech.eulerElement_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerElement_pow

#check TopComb.BorelCech.aeval_eulerElement_apply
/-- info: 'TopComb.BorelCech.aeval_eulerElement_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.aeval_eulerElement_apply

#check TopComb.BorelCech.bijective_aeval_eulerElement
/-- info: 'TopComb.BorelCech.bijective_aeval_eulerElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_aeval_eulerElement

#check TopComb.BorelCech.classifyingRingEquiv
/-- info: 'TopComb.BorelCech.classifyingRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.classifyingRingEquiv

#check TopComb.BorelCech.classifyingRingEquiv_X
/-- info: 'TopComb.BorelCech.classifyingRingEquiv_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.classifyingRingEquiv_X

#check TopComb.BorelCech.isFiniteDimRealLieGroup_circle
/-- info: 'TopComb.BorelCech.isFiniteDimRealLieGroup_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isFiniteDimRealLieGroup_circle

#check TopComb.BorelCech.circleHomeomorphSphere
/-- info: 'TopComb.BorelCech.circleHomeomorphSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleHomeomorphSphere

#check TopComb.BorelCech.exists_isThomFibre_circle
/-- info: 'TopComb.BorelCech.exists_isThomFibre_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isThomFibre_circle

#check TopComb.BorelCech.circleFibreClass
/-- info: 'TopComb.BorelCech.circleFibreClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleFibreClass

#check TopComb.BorelCech.isThomGroup_circle
/-- info: 'TopComb.BorelCech.isThomGroup_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isThomGroup_circle

#check TopComb.BorelCech.circleClass
/-- info: 'TopComb.BorelCech.circleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleClass

#check TopComb.BorelCech.circlePow
/-- info: 'TopComb.BorelCech.circlePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circlePow

#check TopComb.BorelCech.bijective_smul_circlePow
/-- info: 'TopComb.BorelCech.bijective_smul_circlePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_smul_circlePow

#check TopComb.BorelCech.subsingleton_classifyingCohomology_circle
/-- info: 'TopComb.BorelCech.subsingleton_classifyingCohomology_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_classifyingCohomology_circle

#check TopComb.BorelCech.circleRingEquiv
/-- info: 'TopComb.BorelCech.circleRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleRingEquiv

#check TopComb.BorelCech.circleRingEquiv_X
/-- info: 'TopComb.BorelCech.circleRingEquiv_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleRingEquiv_X

#check TopComb.BorelCech.circleBoundary
/-- info: 'TopComb.BorelCech.circleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleBoundary

#check TopComb.BorelCech.isGysinSequence_circle
/-- info: 'TopComb.BorelCech.isGysinSequence_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isGysinSequence_circle

#check TopComb.BorelCech.rankENat_circle_le
/-- info: 'TopComb.BorelCech.rankENat_circle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rankENat_circle_le

#check TopComb.BorelCech.rankENat_circle_eq_iff
/-- info: 'TopComb.BorelCech.rankENat_circle_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rankENat_circle_eq_iff

#check TopComb.BorelCech.bijective_mapOver_homeomorph
/-- info: 'TopComb.BorelCech.bijective_mapOver_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_mapOver_homeomorph

#check TopComb.BorelCech.sphereStageHomeomorph
/-- info: 'TopComb.BorelCech.sphereStageHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sphereStageHomeomorph

#check TopComb.BorelCech.coe_sphereStageHomeomorph
/-- info: 'TopComb.BorelCech.coe_sphereStageHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_sphereStageHomeomorph

#check TopComb.BorelCech.sphereStageHomeomorph_smul
/-- info: 'TopComb.BorelCech.sphereStageHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sphereStageHomeomorph_smul

#check TopComb.BorelCech.toSphereStage
/-- info: 'TopComb.BorelCech.toSphereStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toSphereStage

#check TopComb.BorelCech.bijective_toSphereStage
/-- info: 'TopComb.BorelCech.bijective_toSphereStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toSphereStage

#check TopComb.BorelCech.sphereStageEquiv
/-- info: 'TopComb.BorelCech.sphereStageEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sphereStageEquiv

#check TopComb.BorelCech.sphereStageEquiv_apply
/-- info: 'TopComb.BorelCech.sphereStageEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sphereStageEquiv_apply

#check TopComb.BorelCech.toSphereStage_cup
/-- info: 'TopComb.BorelCech.toSphereStage_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toSphereStage_cup

#check TopComb.BorelCech.toSphereStage_connecting
/-- info: 'TopComb.BorelCech.toSphereStage_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toSphereStage_connecting

#check TopComb.Cech.exists_closed_nhdsSet_preimage_subset
/-- info: 'TopComb.Cech.exists_closed_nhdsSet_preimage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_closed_nhdsSet_preimage_subset

#check TopComb.Cech.bijective_cohomologyMap_of_closedNbhds
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_closedNbhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_closedNbhds

#check TopComb.Cech.bijective_cohomologyMap_of_restrict
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_restrict

#check TopComb.Cech.bijective_cohomologyMap_of_closedMap
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_closedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_closedMap

#check TopComb.Cech.bijective_cohomologyMap_of_homeomorph
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_homeomorph

#check TopComb.Cech.imageValHomeomorph
/-- info: 'TopComb.Cech.imageValHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.imageValHomeomorph

#check TopComb.Cech.bijective_cohomologyMap_of_disjoint_open
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_disjoint_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_disjoint_open

#check TopComb.Cech.IsBijectiveOver
/-- info: 'TopComb.Cech.IsBijectiveOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsBijectiveOver

#check TopComb.Cech.isBijectiveOver_of_disjoint_open
/-- info: 'TopComb.Cech.isBijectiveOver_of_disjoint_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_of_disjoint_open

#check TopComb.Cech.isBijectiveOver_empty
/-- info: 'TopComb.Cech.isBijectiveOver_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_empty

#check TopComb.Cech.cohomologyMap_unionConnecting
/-- info: 'TopComb.Cech.cohomologyMap_unionConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_unionConnecting

#check TopComb.Cech.IsBijectiveOver.union
/-- info: 'TopComb.Cech.IsBijectiveOver.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsBijectiveOver.union

#check TopComb.Cech.isBijectiveOver_of_finite_closed_cover
/-- info: 'TopComb.Cech.isBijectiveOver_of_finite_closed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_of_finite_closed_cover

#check TopComb.Cech.isBijectiveOver_of_local
/-- info: 'TopComb.Cech.isBijectiveOver_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_of_local

#check TopComb.BorelCech.bijective_orbitQuotientMap
/-- info: 'TopComb.BorelCech.bijective_orbitQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_orbitQuotientMap

#check TopComb.BorelCech.rootsQuotMap
/-- info: 'TopComb.BorelCech.rootsQuotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsQuotMap

#check TopComb.BorelCech.rootsQuotMap_rootsMk
/-- info: 'TopComb.BorelCech.rootsQuotMap_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsQuotMap_rootsMk

#check TopComb.BorelCech.rootsQuotMap_smul
/-- info: 'TopComb.BorelCech.rootsQuotMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsQuotMap_smul

#check TopComb.BorelCech.rootsQuot_free
/-- info: 'TopComb.BorelCech.rootsQuot_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsQuot_free

#check TopComb.BorelCech.bijective_rootsMk
/-- info: 'TopComb.BorelCech.bijective_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_rootsMk

#check TopComb.BorelCech.bijective_orbitQuotientMap_rational
/-- info: 'TopComb.BorelCech.bijective_orbitQuotientMap_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_orbitQuotientMap_rational

#check TopComb.BorelCech.toOrbitsOver
/-- info: 'TopComb.BorelCech.toOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toOrbitsOver

#check TopComb.BorelCech.toOrbitsOver_mk
/-- info: 'TopComb.BorelCech.toOrbitsOver_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toOrbitsOver_mk

#check TopComb.BorelCech.orbitSet_subset_preimage_toOrbitsOver
/-- info: 'TopComb.BorelCech.orbitSet_subset_preimage_toOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_subset_preimage_toOrbitsOver

#check TopComb.BorelCech.fromOrbitsOver
/-- info: 'TopComb.BorelCech.fromOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromOrbitsOver

#check TopComb.BorelCech.fromOrbits
/-- info: 'TopComb.BorelCech.fromOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromOrbits

#check TopComb.BorelCech.mapOver_fromOrbitsOver
/-- info: 'TopComb.BorelCech.mapOver_fromOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_fromOrbitsOver

#check TopComb.BorelCech.mapOfSubsetOver_fromOrbitsOver
/-- info: 'TopComb.BorelCech.mapOfSubsetOver_fromOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOfSubsetOver_fromOrbitsOver

#check TopComb.BorelCech.isClosedMap_toOrbitsOver
/-- info: 'TopComb.BorelCech.isClosedMap_toOrbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosedMap_toOrbitsOver

#check TopComb.BorelCech.overHomeomorph
/-- info: 'TopComb.BorelCech.overHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.overHomeomorph

#check TopComb.BorelCech.exists_isOpen_stabilizer_le_circleRoots
/-- info: 'TopComb.BorelCech.exists_isOpen_stabilizer_le_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_isOpen_stabilizer_le_circleRoots

#check TopComb.BorelCech.isBijectiveOver_toOrbitsOver_stage
/-- info: 'TopComb.BorelCech.isBijectiveOver_toOrbitsOver_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isBijectiveOver_toOrbitsOver_stage

#check TopComb.BorelCech.bijective_toOrbitsOver_stage
/-- info: 'TopComb.BorelCech.bijective_toOrbitsOver_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toOrbitsOver_stage

#check TopComb.BorelCech.bijective_fromOrbits_circle
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_circle

#check TopComb.Cech.subset_of_union_eq
/-- info: 'TopComb.Cech.subset_of_union_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_of_union_eq

#check TopComb.Cech.mapsTo_of_union_eq
/-- info: 'TopComb.Cech.mapsTo_of_union_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_of_union_eq

#check TopComb.Cech.closedUnionEquiv
/-- info: 'TopComb.Cech.closedUnionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionEquiv

#check TopComb.Cech.cohomologyToIn_closedUnionEquiv
/-- info: 'TopComb.Cech.cohomologyToIn_closedUnionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_closedUnionEquiv

#check TopComb.Cech.closedUnionEquiv_cohomologyToIn
/-- info: 'TopComb.Cech.closedUnionEquiv_cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionEquiv_cohomologyToIn

#check TopComb.Cech.closedUnionConnecting
/-- info: 'TopComb.Cech.closedUnionConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionConnecting

#check TopComb.Cech.closedUnionConnecting_closedUnionEquiv
/-- info: 'TopComb.Cech.closedUnionConnecting_closedUnionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionConnecting_closedUnionEquiv

#check TopComb.Cech.exact_closedUnion₁
/-- info: 'TopComb.Cech.exact_closedUnion₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedUnion₁

#check TopComb.Cech.exact_closedUnion₂
/-- info: 'TopComb.Cech.exact_closedUnion₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedUnion₂

#check TopComb.Cech.exact_closedUnion₃
/-- info: 'TopComb.Cech.exact_closedUnion₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedUnion₃

#check TopComb.Cech.closedUnionConnecting_cup
/-- info: 'TopComb.Cech.closedUnionConnecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionConnecting_cup

#check TopComb.Cech.closedUnionConnecting_cup'
/-- info: 'TopComb.Cech.closedUnionConnecting_cup'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedUnionConnecting_cup'

#check TopComb.BorelCech.mapOver_id_act
/-- info: 'TopComb.BorelCech.mapOver_id_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_id_act

#check TopComb.BorelCech.mapOfSubsetOver_act
/-- info: 'TopComb.BorelCech.mapOfSubsetOver_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOfSubsetOver_act

#check TopComb.BorelCech.subspaceMapOver
/-- info: 'TopComb.BorelCech.subspaceMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subspaceMapOver

#check TopComb.BorelCech.subspaceMapOver_act
/-- info: 'TopComb.BorelCech.subspaceMapOver_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subspaceMapOver_act

#check TopComb.BorelCech.preimage_assocIncl_orbitSet
/-- info: 'TopComb.BorelCech.preimage_assocIncl_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.preimage_assocIncl_orbitSet

#check TopComb.BorelCech.subset_of_coe_union_eq
/-- info: 'TopComb.BorelCech.subset_of_coe_union_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subset_of_coe_union_eq

#check TopComb.BorelCech.orbitSet_union_range
/-- info: 'TopComb.BorelCech.orbitSet_union_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_union_range

#check TopComb.BorelCech.subspaceConnectingOver
/-- info: 'TopComb.BorelCech.subspaceConnectingOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subspaceConnectingOver

#check TopComb.BorelCech.exact_subspace₁
/-- info: 'TopComb.BorelCech.exact_subspace₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_subspace₁

#check TopComb.BorelCech.exact_subspace₂
/-- info: 'TopComb.BorelCech.exact_subspace₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_subspace₂

#check TopComb.BorelCech.exact_subspace₃
/-- info: 'TopComb.BorelCech.exact_subspace₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_subspace₃

#check TopComb.BorelCech.subspaceConnectingOver_act
/-- info: 'TopComb.BorelCech.subspaceConnectingOver_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subspaceConnectingOver_act

#check TopComb.BorelCech.subspaceConnectingOver_cup
/-- info: 'TopComb.BorelCech.subspaceConnectingOver_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subspaceConnectingOver_cup

#check TopComb.BorelCech.traceSub
/-- info: 'TopComb.BorelCech.traceSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.traceSub

#check TopComb.BorelCech.trivialProj
/-- info: 'TopComb.BorelCech.trivialProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.trivialProj

#check TopComb.BorelCech.orbitSet_subset_preimage_trivialProj
/-- info: 'TopComb.BorelCech.orbitSet_subset_preimage_trivialProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_subset_preimage_trivialProj

#check TopComb.BorelCech.fromFibre
/-- info: 'TopComb.BorelCech.fromFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromFibre

#check TopComb.BorelCech.fibreMapOver_fromFibre
/-- info: 'TopComb.BorelCech.fibreMapOver_fromFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_fromFibre

#check TopComb.BorelCech.fromFibre_cup
/-- info: 'TopComb.BorelCech.fromFibre_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromFibre_cup

#check TopComb.BorelCech.totallyNonhomologous_of_trivial
/-- info: 'TopComb.BorelCech.totallyNonhomologous_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totallyNonhomologous_of_trivial

#check TopComb.BorelCech.orbitProjection
/-- info: 'TopComb.BorelCech.orbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitProjection

#check TopComb.BorelCech.fixedRestriction
/-- info: 'TopComb.BorelCech.fixedRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRestriction

#check TopComb.BorelCech.fixedRestriction_act
/-- info: 'TopComb.BorelCech.fixedRestriction_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRestriction_act

#check TopComb.BorelCech.unionFixed
/-- info: 'TopComb.BorelCech.unionFixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.unionFixed

#check TopComb.BorelCech.circleOrbitsEquiv
/-- info: 'TopComb.BorelCech.circleOrbitsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleOrbitsEquiv

#check TopComb.BorelCech.circleFixedConnecting
/-- info: 'TopComb.BorelCech.circleFixedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleFixedConnecting

#check TopComb.BorelCech.circleOrbitAct
/-- info: 'TopComb.BorelCech.circleOrbitAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleOrbitAct

#check TopComb.BorelCech.orbitProjection_symm
/-- info: 'TopComb.BorelCech.orbitProjection_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitProjection_symm

#check TopComb.BorelCech.orbitProjection_circleOrbitAct
/-- info: 'TopComb.BorelCech.orbitProjection_circleOrbitAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitProjection_circleOrbitAct

#check TopComb.BorelCech.circleFixedConnecting_act
/-- info: 'TopComb.BorelCech.circleFixedConnecting_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleFixedConnecting_act

#check TopComb.BorelCech.injective_orbitProjection_zero
/-- info: 'TopComb.BorelCech.injective_orbitProjection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_orbitProjection_zero

#check TopComb.BorelCech.exact_circleFixed₁
/-- info: 'TopComb.BorelCech.exact_circleFixed₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_circleFixed₁

#check TopComb.BorelCech.exact_circleFixed₂
/-- info: 'TopComb.BorelCech.exact_circleFixed₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_circleFixed₂

#check TopComb.BorelCech.exact_circleFixed₃
/-- info: 'TopComb.BorelCech.exact_circleFixed₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_circleFixed₃

#check TopComb.GysinModules.injective_tPow_of_le
/-- info: 'TopComb.GysinModules.injective_tPow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.injective_tPow_of_le

#check TopComb.GysinModules.surjective_tPow_of_le
/-- info: 'TopComb.GysinModules.surjective_tPow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.surjective_tPow_of_le

#check TopComb.BorelCech.circleTPow
/-- info: 'TopComb.BorelCech.circleTPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleTPow

#check TopComb.BorelCech.map_circleTPow
/-- info: 'TopComb.BorelCech.map_circleTPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_circleTPow

#check TopComb.BorelCech.exists_tPow_eq_zero_of_fixedPoints_eq_empty
/-- info: 'TopComb.BorelCech.exists_tPow_eq_zero_of_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_tPow_eq_zero_of_fixedPoints_eq_empty

#check TopComb.BorelCech.exists_tPow_eq_zero
/-- info: 'TopComb.BorelCech.exists_tPow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_tPow_eq_zero

#check TopComb.BorelCech.subsingleton_unionFixed_of_vanishing
/-- info: 'TopComb.BorelCech.subsingleton_unionFixed_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_unionFixed_of_vanishing

#check TopComb.BorelCech.subsingleton_orbit_of_vanishing
/-- info: 'TopComb.BorelCech.subsingleton_orbit_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_orbit_of_vanishing

#check TopComb.BorelCech.bijective_fixedRestriction_circle
/-- info: 'TopComb.BorelCech.bijective_fixedRestriction_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fixedRestriction_circle

#check TopComb.BorelCech.subsingleton_fixed_of_vanishing
/-- info: 'TopComb.BorelCech.subsingleton_fixed_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_fixed_of_vanishing

#check TopComb.BorelCech.injective_fixedRestriction_circle
/-- info: 'TopComb.BorelCech.injective_fixedRestriction_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_fixedRestriction_circle

#check TopComb.BorelCech.tsum_rankENat_fixed_circle_eq_iff
/-- info: 'TopComb.BorelCech.tsum_rankENat_fixed_circle_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.tsum_rankENat_fixed_circle_eq_iff

#check TopComb.Cech.supportedClasses
/-- info: 'TopComb.Cech.supportedClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.supportedClasses

#check TopComb.Cech.supportedClasses_mono
/-- info: 'TopComb.Cech.supportedClasses_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.supportedClasses_mono

#check TopComb.Cech.isClopen_connectedComponent_of_finiteDimensional
/-- info: 'TopComb.Cech.isClopen_connectedComponent_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClopen_connectedComponent_of_finiteDimensional

#check TopComb.BorelCech.cup_act
/-- info: 'TopComb.BorelCech.cup_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_act

#check TopComb.BorelCech.circlePairing
/-- info: 'TopComb.BorelCech.circlePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circlePairing

#check TopComb.BorelCech.isDuality_circlePairing
/-- info: 'TopComb.BorelCech.isDuality_circlePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isDuality_circlePairing

#check TopComb.BorelCech.totallyNonhomologous_circle_pair
/-- info: 'TopComb.BorelCech.totallyNonhomologous_circle_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totallyNonhomologous_circle_pair

#check TopComb.BorelCech.exists_fromPoint_restrictOver
/-- info: 'TopComb.BorelCech.exists_fromPoint_restrictOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_fromPoint_restrictOver

#check TopComb.BorelCech.exists_circle_class_of_fibreMap_ne_zero
/-- info: 'TopComb.BorelCech.exists_circle_class_of_fibreMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_circle_class_of_fibreMap_ne_zero

#check TopComb.BorelCech.circleSum
/-- info: 'TopComb.BorelCech.circleSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleSum

#check TopComb.BorelCech.fibreMap_circleSum
/-- info: 'TopComb.BorelCech.fibreMap_circleSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMap_circleSum

#check TopComb.BorelCech.exists_circle_class_vanishing_at_point
/-- info: 'TopComb.BorelCech.exists_circle_class_vanishing_at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_circle_class_vanishing_at_point

#check TopComb.Cech.IsPoincareDualityPair.connectedSpace_and_bijective
/-- info: 'TopComb.Cech.IsPoincareDualityPair.connectedSpace_and_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.connectedSpace_and_bijective

#check TopComb.BorelCech.circleSection
/-- info: 'TopComb.BorelCech.circleSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleSection

#check TopComb.BorelCech.isClosed_traceSub
/-- info: 'TopComb.BorelCech.isClosed_traceSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosed_traceSub

#check TopComb.BorelCech.circleFixedHom
/-- info: 'TopComb.BorelCech.circleFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleFixedHom

#check TopComb.BorelCech.evalConnected
/-- info: 'TopComb.BorelCech.evalConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.evalConnected

#check TopComb.BorelCech.isSocleClass_extendZero
/-- info: 'TopComb.BorelCech.isSocleClass_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isSocleClass_extendZero

#check TopComb.BorelCech.sum_finrank_fixed_circle
/-- info: 'TopComb.BorelCech.sum_finrank_fixed_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sum_finrank_fixed_circle

#check TopComb.BorelCech.isPoincareDualityPair_fixedPoints_circle
/-- info: 'TopComb.BorelCech.isPoincareDualityPair_fixedPoints_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isPoincareDualityPair_fixedPoints_circle
