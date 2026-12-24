module

import TopComb.EquivariantHomotopy.StableTransfersLie.CohomologyPairs
import TopComb.EquivariantHomotopy.StableTransfersLie.CohomologyTransfers
import TopComb.EquivariantHomotopy.StableTransfersLie.InducedActions
import TopComb.EquivariantHomotopy.StableTransfersLie.InducedAlong
import TopComb.EquivariantHomotopy.StableTransfersLie.OrbitCones
import TopComb.EquivariantHomotopy.StableTransfersLie.OrbitElement
import TopComb.EquivariantHomotopy.StableTransfersLie.PairTransfers
import TopComb.EquivariantHomotopy.StableTransfersLie.RestrictedStems
import TopComb.EquivariantHomotopy.StableTransfersLie.StemExtensions
import TopComb.EquivariantHomotopy.StableTransfersLie.TransferElement

/-! The transfers of `G/K → G/U` in stable theories for compact Lie groups, and homology and
cohomology theories with transfers; tom Dieck, *Transformation Groups*, IV.(10.1), (10.2), p. 285.
Each `#print axioms` is guarded to list only axioms among Lean's three standard axioms. -/

#check @TopComb.UnstableCohomologyTheory.ind
/--
info: 'TopComb.UnstableCohomologyTheory.ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.ind

#check @TopComb.UnstableCohomologyTheory.ind_id
/--
info: 'TopComb.UnstableCohomologyTheory.ind_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.ind_id

#check @TopComb.UnstableCohomologyTheory.ind_comp
/--
info: 'TopComb.UnstableCohomologyTheory.ind_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.ind_comp

#check @TopComb.UnstableCohomologyTheory.ind_congr
/--
info: 'TopComb.UnstableCohomologyTheory.ind_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.ind_congr

#check @TopComb.UnstableCohomologyTheory.indEquiv
/--
info: 'TopComb.UnstableCohomologyTheory.indEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.indEquiv

#check @TopComb.UnstableCohomologyTheory.ind_eq_zero
/--
info: 'TopComb.UnstableCohomologyTheory.ind_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.ind_eq_zero

#check @TopComb.UnstableCohomologyTheory.isHalfExact
/--
info: 'TopComb.UnstableCohomologyTheory.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.isHalfExact

#check @TopComb.UnstableCohomologyTheory.lineEquiv
/--
info: 'TopComb.UnstableCohomologyTheory.lineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.lineEquiv

#check @TopComb.UnstableCohomologyTheory.lineEquiv_apply
/--
info: 'TopComb.UnstableCohomologyTheory.lineEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.lineEquiv_apply

#check @TopComb.UnstableCohomologyTheory.lineEquiv_ind
/--
info: 'TopComb.UnstableCohomologyTheory.lineEquiv_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.lineEquiv_ind

#check @TopComb.UnstableCohomologyTheory.boundary
/--
info: 'TopComb.UnstableCohomologyTheory.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.boundary

#check @TopComb.UnstableCohomologyTheory.boundary_apply
/--
info: 'TopComb.UnstableCohomologyTheory.boundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.boundary_apply

#check @TopComb.UnstableCohomologyTheory.exact_incl_ind
/--
info: 'TopComb.UnstableCohomologyTheory.exact_incl_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_incl_ind

#check @TopComb.UnstableCohomologyTheory.exact_boundary_incl
/--
info: 'TopComb.UnstableCohomologyTheory.exact_boundary_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_boundary_incl

#check @TopComb.UnstableCohomologyTheory.exact_ind_boundary
/--
info: 'TopComb.UnstableCohomologyTheory.exact_ind_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_ind_boundary

#check @TopComb.UnstableCohomologyTheory.boundary_naturality
/--
info: 'TopComb.UnstableCohomologyTheory.boundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.boundary_naturality

#check @TopComb.UnstableCohomologyTheory.IsConeExcisive
/--
info: 'TopComb.UnstableCohomologyTheory.IsConeExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.IsConeExcisive

#check @TopComb.UnstableCohomologyTheory.pairSpaceEquiv
/--
info: 'TopComb.UnstableCohomologyTheory.pairSpaceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairSpaceEquiv

#check @TopComb.UnstableCohomologyTheory.pairSpaceEquiv_apply
/--
info: 'TopComb.UnstableCohomologyTheory.pairSpaceEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairSpaceEquiv_apply

#check @TopComb.UnstableCohomologyTheory.pairSpaceEquiv_naturality
/--
info: 'TopComb.UnstableCohomologyTheory.pairSpaceEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairSpaceEquiv_naturality

#check @TopComb.UnstableCohomologyTheory.pairBoundary
/--
info: 'TopComb.UnstableCohomologyTheory.pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairBoundary

#check @TopComb.UnstableCohomologyTheory.pairSpaceEquiv_toPair
/--
info: 'TopComb.UnstableCohomologyTheory.pairSpaceEquiv_toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairSpaceEquiv_toPair

#check @TopComb.UnstableCohomologyTheory.pairSpaceEquiv_fromSub
/--
info: 'TopComb.UnstableCohomologyTheory.pairSpaceEquiv_fromSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairSpaceEquiv_fromSub

#check @TopComb.UnstableCohomologyTheory.pairBoundary_naturality
/--
info: 'TopComb.UnstableCohomologyTheory.pairBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairBoundary_naturality

#check @TopComb.UnstableCohomologyTheory.pairConnecting
/--
info: 'TopComb.UnstableCohomologyTheory.pairConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairConnecting

#check @TopComb.UnstableCohomologyTheory.pairConnecting_naturality
/--
info: 'TopComb.UnstableCohomologyTheory.pairConnecting_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairConnecting_naturality

#check @TopComb.UnstableCohomologyTheory.exact_pairConnecting_toPair
/--
info: 'TopComb.UnstableCohomologyTheory.exact_pairConnecting_toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_pairConnecting_toPair

#check @TopComb.UnstableCohomologyTheory.exact_toPair_fromSub
/--
info: 'TopComb.UnstableCohomologyTheory.exact_toPair_fromSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_toPair_fromSub

#check @TopComb.UnstableCohomologyTheory.exact_fromSub_pairConnecting
/--
info: 'TopComb.UnstableCohomologyTheory.exact_fromSub_pairConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.exact_fromSub_pairConnecting

#check @TopComb.UnstableCohomologyTheory.pairTheory
/--
info: 'TopComb.UnstableCohomologyTheory.pairTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairTheory

#check @TopComb.UnstableCohomologyTheory.pairTheory_map
/--
info: 'TopComb.UnstableCohomologyTheory.pairTheory_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairTheory_map

#check @TopComb.UnstableCohomologyTheory.pairTheory_d
/--
info: 'TopComb.UnstableCohomologyTheory.pairTheory_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.pairTheory_d

#check @TopComb.UnstableCohomologyTheory.StemExtension
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension

#check @TopComb.UnstableCohomologyTheory.StemExtension.stableInd
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.stableInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.stableInd

#check @TopComb.UnstableCohomologyTheory.StemExtension.stableInd_comp
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.stableInd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.stableInd_comp

#check @TopComb.UnstableCohomologyTheory.StemExtension.stableInd_ofMap
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.stableInd_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.stableInd_ofMap

#check @TopComb.UnstableCohomologyTheory.StemExtension.ringAct
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.ringAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.ringAct

#check @TopComb.UnstableCohomologyTheory.StemExtension.ringAct_apply
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.ringAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.ringAct_apply

#check @TopComb.UnstableCohomologyTheory.StemExtension.burnsideAct
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.burnsideAct

#check @TopComb.UnstableCohomologyTheory.StemExtension.ind_burnsideAct
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.ind_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.ind_burnsideAct

#check @TopComb.UnstableCohomologyTheory.StemExtension.lineEquiv_burnsideAct
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.lineEquiv_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.lineEquiv_burnsideAct

#check @TopComb.UnstableCohomologyTheory.StemExtension.pairConnecting_burnsideAct
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.pairConnecting_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.pairConnecting_burnsideAct

#check @TopComb.UnstableCohomologyTheory.StemExtension.orbitTransfers
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.orbitTransfers

#check @TopComb.UnstableCohomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers
/--
info: 'TopComb.UnstableCohomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers

#check @TopComb.StableCohomologyTheoryOver.stemMap_eqToHom
/--
info: 'TopComb.StableCohomologyTheoryOver.stemMap_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stemMap_eqToHom

#check @TopComb.StableCohomologyTheoryOver.stemExtension
/--
info: 'TopComb.StableCohomologyTheoryOver.stemExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stemExtension

#check @TopComb.StableCohomologyTheoryOver.orbitTransfers
/--
info: 'TopComb.StableCohomologyTheoryOver.orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.orbitTransfers

#check @TopComb.StableCohomologyTheoryOver.isRestrictionCompatible_orbitTransfers
/--
info: 'TopComb.StableCohomologyTheoryOver.isRestrictionCompatible_orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.isRestrictionCompatible_orbitTransfers

#check @TopComb.SubgroupSpace.restrictInclusion
/--
info: 'TopComb.SubgroupSpace.restrictInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.restrictInclusion

#check @TopComb.SubgroupSpace.continuous_restrictInclusion
/--
info: 'TopComb.SubgroupSpace.continuous_restrictInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuous_restrictInclusion

#check @TopComb.PointedEquivariantMap.restrictIn
/--
info: 'TopComb.PointedEquivariantMap.restrictIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.restrictIn

#check @TopComb.PointedEquivariantMap.inducedIn
/--
info: 'TopComb.PointedEquivariantMap.inducedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.inducedIn

#check @TopComb.StableClassesOver.restrictAlong_ofMap
/--
info: 'TopComb.StableClassesOver.restrictAlong_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_ofMap

#check @TopComb.StableClassesOver.orbitStemAddHom
/--
info: 'TopComb.StableClassesOver.orbitStemAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemAddHom

#check @TopComb.StableClassesOver.restrictAlong_orbitStemAddHom
/--
info: 'TopComb.StableClassesOver.restrictAlong_orbitStemAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_orbitStemAddHom

#check @TopComb.StableClassesOver.orbitStemAddHom_one
/--
info: 'TopComb.StableClassesOver.orbitStemAddHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemAddHom_one

#check @TopComb.StableClassesOver.orbitStemAddHom_mul
/--
info: 'TopComb.StableClassesOver.orbitStemAddHom_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemAddHom_mul

#check @TopComb.StableClassesOver.orbitStemHom
/--
info: 'TopComb.StableClassesOver.orbitStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemHom

#check @TopComb.StableClassesOver.restrictAlong_orbitStemHom
/--
info: 'TopComb.StableClassesOver.restrictAlong_orbitStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_orbitStemHom

#check @TopComb.StableClassesOver.orbitStemHom_resSubgroup
/--
info: 'TopComb.StableClassesOver.orbitStemHom_resSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemHom_resSubgroup

#check @TopComb.StableClassesOver.ofMap_comp_orbitStemHom
/--
info: 'TopComb.StableClassesOver.ofMap_comp_orbitStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.ofMap_comp_orbitStemHom

#check @TopComb.StableClassesOver.orbitTransfer
/--
info: 'TopComb.StableClassesOver.orbitTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransfer

#check @TopComb.StableClassesOver.restrictAlong_orbitTransfer
/--
info: 'TopComb.StableClassesOver.restrictAlong_orbitTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_orbitTransfer

#check @TopComb.StableClassesOver.ofMap_comp_orbitTransfer
/--
info: 'TopComb.StableClassesOver.ofMap_comp_orbitTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.ofMap_comp_orbitTransfer

#check @TopComb.StableClassesOver.resHomSubgroup_orbitStemHom_comp
/--
info: 'TopComb.StableClassesOver.resHomSubgroup_orbitStemHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHomSubgroup_orbitStemHom_comp

#check @TopComb.StableClassesOver.orbitTransfer_comp_orbitStemHom
/--
info: 'TopComb.StableClassesOver.orbitTransfer_comp_orbitStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransfer_comp_orbitStemHom

#check @TopComb.StableClassesOver.orbitStemHom_comp_ofMap
/--
info: 'TopComb.StableClassesOver.orbitStemHom_comp_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitStemHom_comp_ofMap

#check @TopComb.StableClassesOver.comp_orbitTransfer
/--
info: 'TopComb.StableClassesOver.comp_orbitTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.comp_orbitTransfer

#check @TopComb.PointedEquivariantMap.IsInduced
/--
info: 'TopComb.PointedEquivariantMap.IsInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.IsInduced

#check @TopComb.InducedSpace.isInduced_unit
/--
info: 'TopComb.InducedSpace.isInduced_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.isInduced_unit

#check @TopComb.StableClassesOver.restrictAlong
/--
info: 'TopComb.StableClassesOver.restrictAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong

#check @TopComb.StableClassesOver.restrictAlong_apply
/--
info: 'TopComb.StableClassesOver.restrictAlong_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_apply

#check @TopComb.StableClassesOver.restrictAlong_comp
/--
info: 'TopComb.StableClassesOver.restrictAlong_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_comp

#check @TopComb.StableClassesOver.inducedEquivOfIsClosed_comp_extend
/--
info: 'TopComb.StableClassesOver.inducedEquivOfIsClosed_comp_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedEquivOfIsClosed_comp_extend

#check @TopComb.StableClassesOver.bijective_restrictAlong
/--
info: 'TopComb.StableClassesOver.bijective_restrictAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_restrictAlong

#check @TopComb.StableClassesOver.extendAlong
/--
info: 'TopComb.StableClassesOver.extendAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.extendAlong

#check @TopComb.StableClassesOver.restrictAlong_extendAlong
/--
info: 'TopComb.StableClassesOver.restrictAlong_extendAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.restrictAlong_extendAlong

#check @TopComb.StableClassesOver.eq_of_restrictAlong_eq
/--
info: 'TopComb.StableClassesOver.eq_of_restrictAlong_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.eq_of_restrictAlong_eq

#check @TopComb.PointedInduced.shear
/--
info: 'TopComb.PointedInduced.shear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.shear

#check @TopComb.PointedInduced.shear_mk
/--
info: 'TopComb.PointedInduced.shear_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.shear_mk

#check @TopComb.PointedInduced.shear_smul
/--
info: 'TopComb.PointedInduced.shear_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.shear_smul

#check @TopComb.PointedInduced.shear_basepoint
/--
info: 'TopComb.PointedInduced.shear_basepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.shear_basepoint

#check @TopComb.PointedInduced.continuous_shear
/--
info: 'TopComb.PointedInduced.continuous_shear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.continuous_shear

#check @TopComb.PointedEquivariantMap.isInduced_of_slices
/--
info: 'TopComb.PointedEquivariantMap.isInduced_of_slices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.isInduced_of_slices

#check @TopComb.GTopPair.continuousSMul_addBasepoint
/--
info: 'TopComb.GTopPair.continuousSMul_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.continuousSMul_addBasepoint

#check @TopComb.GTopPair.continuousSMul_coneSpace
/--
info: 'TopComb.GTopPair.continuousSMul_coneSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.continuousSMul_coneSpace

#check @TopComb.GTopPair.pairConeDesc
/--
info: 'TopComb.GTopPair.pairConeDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.pairConeDesc

#check @TopComb.GTopPair.plusSlice
/--
info: 'TopComb.GTopPair.plusSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusSlice

#check @TopComb.GTopPair.continuous_plusSlice
/--
info: 'TopComb.GTopPair.continuous_plusSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.continuous_plusSlice

#check @TopComb.GTopPair.coneSlice
/--
info: 'TopComb.GTopPair.coneSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSlice

#check @TopComb.GTopPair.coneSlice_conePt
/--
info: 'TopComb.GTopPair.coneSlice_conePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSlice_conePt

#check @TopComb.GTopPair.coneSlice_spacePt
/--
info: 'TopComb.GTopPair.coneSlice_spacePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSlice_spacePt

#check @TopComb.GTopPair.coneSlice_pt
/--
info: 'TopComb.GTopPair.coneSlice_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSlice_pt

#check @TopComb.GTopPair.continuous_coneSlice
/--
info: 'TopComb.GTopPair.continuous_coneSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.continuous_coneSlice

#check @TopComb.GTopPair.smul_coneSlice
/--
info: 'TopComb.GTopPair.smul_coneSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.smul_coneSlice

#check @TopComb.GTopPair.orbitConeMap
/--
info: 'TopComb.GTopPair.orbitConeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitConeMap

#check @TopComb.GTopPair.orbitConeMap_apply
/--
info: 'TopComb.GTopPair.orbitConeMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitConeMap_apply

#check @TopComb.GTopPair.orbitConeShear
/--
info: 'TopComb.GTopPair.orbitConeShear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitConeShear

#check @TopComb.GTopPair.orbitConeShear_coneSlice
/--
info: 'TopComb.GTopPair.orbitConeShear_coneSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitConeShear_coneSlice

#check @TopComb.GTopPair.exists_coneSlice_eq
/--
info: 'TopComb.GTopPair.exists_coneSlice_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.exists_coneSlice_eq

#check @TopComb.GTopPair.isInduced_orbitConeMap
/--
info: 'TopComb.GTopPair.isInduced_orbitConeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isInduced_orbitConeMap

#check @TopComb.GTopPair.coneSpaceMap_orbitConeMap
/--
info: 'TopComb.GTopPair.coneSpaceMap_orbitConeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap_orbitConeMap

#check @TopComb.GTopPair.coneSpaceMap_orbitProdMap_orbitConeMap
/--
info: 'TopComb.GTopPair.coneSpaceMap_orbitProdMap_orbitConeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap_orbitProdMap_orbitConeMap

#check @TopComb.GTopPair.res_coneSpaceMap_comp_orbitConeMap
/--
info: 'TopComb.GTopPair.res_coneSpaceMap_comp_orbitConeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.res_coneSpaceMap_comp_orbitConeMap

#check @TopComb.LieBurnsideRing.ind_one
/--
info: 'TopComb.LieBurnsideRing.ind_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ind_one

#check @TopComb.OrbitTube.assocMap_orbitMap_sphereSmashSpace
/--
info: 'TopComb.OrbitTube.assocMap_orbitMap_sphereSmashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.assocMap_orbitMap_sphereSmashSpace

#check @TopComb.StableClassesOver.orbitTransferLie_stemHom
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_stemHom

#check @TopComb.StableClassesOver.orbitTransferLie_one_eq_stemHom
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_one_eq_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_one_eq_stemHom

#check @TopComb.StableClassesOver.orbitTransferLie_one
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_one

#check @TopComb.UnstableHomologyTheory.StemExtension.burnsideAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.burnsideAct

#check @TopComb.UnstableHomologyTheory.StemExtension.burnsideAct_apply
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.burnsideAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.burnsideAct_apply

#check @TopComb.UnstableHomologyTheory.StemExtension.stableInd_burnsideAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableInd_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableInd_burnsideAct

#check @TopComb.UnstableHomologyTheory.StemExtension.ind_burnsideAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.ind_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.ind_burnsideAct

#check @TopComb.UnstableHomologyTheory.StemExtension.lineEquiv_burnsideAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.lineEquiv_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.lineEquiv_burnsideAct

#check @TopComb.UnstableHomologyTheory.StemExtension.pairBoundary_burnsideAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.pairBoundary_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.pairBoundary_burnsideAct

#check @TopComb.UnstableHomologyTheory.StemExtension.orbitTransfers
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.orbitTransfers

#check @TopComb.UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.isRestrictionCompatible_orbitTransfers

#check @TopComb.stablePairTheoryTransfers
/--
info: 'TopComb.stablePairTheoryTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stablePairTheoryTransfers

#check @TopComb.isRestrictionCompatible_stablePairTheoryTransfers
/--
info: 'TopComb.isRestrictionCompatible_stablePairTheoryTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRestrictionCompatible_stablePairTheoryTransfers

#check @TopComb.res_stablePairTheoryTransfers
/--
info: 'TopComb.res_stablePairTheoryTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.res_stablePairTheoryTransfers

#check @TopComb.act_stablePairTheoryTransfers
/--
info: 'TopComb.act_stablePairTheoryTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.act_stablePairTheoryTransfers

#check @TopComb.stableHomotopyPairsTransfers
/--
info: 'TopComb.stableHomotopyPairsTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyPairsTransfers

#check @TopComb.isRestrictionCompatible_stableHomotopyPairsTransfers
/--
info: 'TopComb.isRestrictionCompatible_stableHomotopyPairsTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRestrictionCompatible_stableHomotopyPairsTransfers

#check @TopComb.StableHomologyTheoryOver.orbitTransfers
/--
info: 'TopComb.StableHomologyTheoryOver.orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.orbitTransfers

#check @TopComb.StableHomologyTheoryOver.isRestrictionCompatible_orbitTransfers
/--
info: 'TopComb.StableHomologyTheoryOver.isRestrictionCompatible_orbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.isRestrictionCompatible_orbitTransfers

#check @TopComb.StableClassesOver.mapHom_id_left
/--
info: 'TopComb.StableClassesOver.mapHom_id_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_id_left

#check @TopComb.StableClassesOver.mapHom_id_right
/--
info: 'TopComb.StableClassesOver.mapHom_id_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_id_right

#check @TopComb.StableClassesOver.resHom_stemHom
/--
info: 'TopComb.StableClassesOver.resHom_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_stemHom

#check @TopComb.StableClassesOver.burnsideClassHom
/--
info: 'TopComb.StableClassesOver.burnsideClassHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.burnsideClassHom

#check @TopComb.StableClassesOver.burnsideClassHom_apply
/--
info: 'TopComb.StableClassesOver.burnsideClassHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.burnsideClassHom_apply

#check @TopComb.StableClassesOver.burnsideClassHom_comp
/--
info: 'TopComb.StableClassesOver.burnsideClassHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.burnsideClassHom_comp

#check @TopComb.StableClassesOver.resHomContinuous_burnsideClassHom
/--
info: 'TopComb.StableClassesOver.resHomContinuous_burnsideClassHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHomContinuous_burnsideClassHom

#check @TopComb.StableExtensionOver.ofStable
/--
info: 'TopComb.StableExtensionOver.ofStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.ofStable

#check @TopComb.StableExtensionOver.onStable_ofStable
/--
info: 'TopComb.StableExtensionOver.onStable_ofStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_ofStable

#check @TopComb.StableClassesOver.suspendHom_stemHom
/--
info: 'TopComb.StableClassesOver.suspendHom_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendHom_stemHom

#check @TopComb.UnstableHomologyTheory.StemExtension
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension

#check @TopComb.UnstableHomologyTheory.StemExtension.stableInd
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableInd

#check @TopComb.UnstableHomologyTheory.StemExtension.stableInd_comp
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableInd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableInd_comp

#check @TopComb.UnstableHomologyTheory.StemExtension.stableInd_ofMap
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableInd_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableInd_ofMap

#check @TopComb.UnstableHomologyTheory.StemExtension.stableAct
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableAct

#check @TopComb.UnstableHomologyTheory.StemExtension.stableAct_apply
/--
info: 'TopComb.UnstableHomologyTheory.StemExtension.stableAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.StemExtension.stableAct_apply

#check @TopComb.GradedStableClassesOver.stableMap
/--
info: 'TopComb.GradedStableClassesOver.stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.stableMap

#check @TopComb.GradedStableClassesOver.stableMap_ofMap
/--
info: 'TopComb.GradedStableClassesOver.stableMap_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.stableMap_ofMap

#check @TopComb.GradedStableClassesOver.stableMap_comp
/--
info: 'TopComb.GradedStableClassesOver.stableMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.stableMap_comp

#check @TopComb.GradedStableClassesOver.suspendRight_stableMap_stemHom
/--
info: 'TopComb.GradedStableClassesOver.suspendRight_stableMap_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.suspendRight_stableMap_stemHom

#check @TopComb.stableHomologyExtension
/--
info: 'TopComb.stableHomologyExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomologyExtension

#check @TopComb.onStable_stableHomologyExtension
/--
info: 'TopComb.onStable_stableHomologyExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onStable_stableHomologyExtension

#check @TopComb.stemExtensionStableHomologyOver
/--
info: 'TopComb.stemExtensionStableHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemExtensionStableHomologyOver

#check @TopComb.StableHomologyTheoryOver.stemMap_eqToHom
/--
info: 'TopComb.StableHomologyTheoryOver.stemMap_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stemMap_eqToHom

#check @TopComb.StableHomologyTheoryOver.stemExtension
/--
info: 'TopComb.StableHomologyTheoryOver.stemExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stemExtension

#check @TopComb.OrbitTangentData
/--
info: 'TopComb.OrbitTangentData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTangentData

#check @TopComb.OrbitTangentData.instNonempty
/--
info: 'TopComb.OrbitTangentData.instNonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTangentData.instNonempty

#check @TopComb.OrbitTangentData.some
/--
info: 'TopComb.OrbitTangentData.some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTangentData.some

#check @TopComb.InducedSpace.inducedMap_id
/--
info: 'TopComb.InducedSpace.inducedMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedMap_id

#check @TopComb.StableClassesOver.transferElement
/--
info: 'TopComb.StableClassesOver.transferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.transferElement

#check @TopComb.StableClassesOver.ofMap_comp_transferElement
/--
info: 'TopComb.StableClassesOver.ofMap_comp_transferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.ofMap_comp_transferElement

#check @TopComb.StableClassesOver.act_comp_transferElement
/--
info: 'TopComb.StableClassesOver.act_comp_transferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.act_comp_transferElement
