module

import TopComb.EquivariantHomotopy.TorusRepInfinite.BorelFormula
import TopComb.EquivariantHomotopy.TorusRepInfinite.CyclicFixedPoints
import TopComb.EquivariantHomotopy.TorusRepInfinite.DiscLifting
import TopComb.EquivariantHomotopy.TorusRepInfinite.GeneralizedSpheres
import TopComb.EquivariantHomotopy.TorusRepInfinite.InfiniteComplexes
import TopComb.EquivariantHomotopy.TorusRepInfinite.JoinLifting
import TopComb.EquivariantHomotopy.TorusRepInfinite.JoinTame
import TopComb.EquivariantHomotopy.TorusRepInfinite.LiftingSpaces
import TopComb.EquivariantHomotopy.TorusRepInfinite.OrbitDimension
import TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpaces
import TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpheres
import TopComb.EquivariantHomotopy.TorusRepInfinite.UnitDegree
import TopComb.EquivariantHomotopy.TorusRepInfinite.Whitehead

#check @TopComb.TorusRep.OrbitFinitistic
/--
info: 'TopComb.TorusRep.OrbitFinitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.OrbitFinitistic

#check @TopComb.TorusRep.orbitFinitistic_of_compactSpace
/--
info: 'TopComb.TorusRep.orbitFinitistic_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.orbitFinitistic_of_compactSpace

#check @TopComb.TorusRep.isRatCohomologySphere_of_paracompact
/--
info: 'TopComb.TorusRep.isRatCohomologySphere_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isRatCohomologySphere_of_paracompact

#check @TopComb.TorusRep.shiftedSphere_eq_of_paracompact
/--
info: 'TopComb.TorusRep.shiftedSphere_eq_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.shiftedSphere_eq_of_paracompact

#check @TopComb.TorusRep.torusFinitistic_coordinate
/--
info: 'TopComb.TorusRep.torusFinitistic_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.torusFinitistic_coordinate

#check @TopComb.TorusRep.exists_multiplicities_of_paracompact
/--
info: 'TopComb.TorusRep.exists_multiplicities_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_multiplicities_of_paracompact

#check @TopComb.TorusRep.exists_characters_of_paracompact
/--
info: 'TopComb.TorusRep.exists_characters_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_characters_of_paracompact

#check @TopComb.TorusRep.isFiniteSType_of_cover
/--
info: 'TopComb.TorusRep.isFiniteSType_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isFiniteSType_of_cover

#check @TopComb.TorusRep.pow_mod_smul
/--
info: 'TopComb.TorusRep.pow_mod_smul' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.pow_mod_smul

#check @TopComb.TorusRep.cyclicAction
/--
info: 'TopComb.TorusRep.cyclicAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cyclicAction

#check @TopComb.TorusRep.cyclicAction_smul
/--
info: 'TopComb.TorusRep.cyclicAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cyclicAction_smul

#check @TopComb.TorusRep.cyclicAction_fixed
/--
info: 'TopComb.TorusRep.cyclicAction_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cyclicAction_fixed

#check @TopComb.TorusRep.mem_of_pow_mem
/--
info: 'TopComb.TorusRep.mem_of_pow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_of_pow_mem

#check @TopComb.TorusRep.pow_smul_fixed
/--
info: 'TopComb.TorusRep.pow_smul_fixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.pow_smul_fixed

#check @TopComb.TorusRep.adjoinElement
/--
info: 'TopComb.TorusRep.adjoinElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.adjoinElement

#check @TopComb.TorusRep.mem_fixedPoints_adjoinElement
/--
info: 'TopComb.TorusRep.mem_fixedPoints_adjoinElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_fixedPoints_adjoinElement

#check @TopComb.TorusRep.IsTame.taut_and_finiteType
/--
info: 'TopComb.TorusRep.IsTame.taut_and_finiteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTame.taut_and_finiteType

#check @TopComb.TorusRep.dvd_coneDegree_iff_of_tame
/--
info: 'TopComb.TorusRep.dvd_coneDegree_iff_of_tame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dvd_coneDegree_iff_of_tame

#check @TopComb.TorusRep.Lifts
/--
info: 'TopComb.TorusRep.Lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Lifts

#check @TopComb.TorusRep.IsAcyclicMap
/--
info: 'TopComb.TorusRep.IsAcyclicMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsAcyclicMap

#check @TopComb.TorusRep.Lifts.congr
/--
info: 'TopComb.TorusRep.Lifts.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Lifts.congr

#check @TopComb.TorusRep.exists_lift_step_of_surjective
/--
info: 'TopComb.TorusRep.exists_lift_step_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_lift_step_of_surjective

#check @TopComb.TorusRep.exists_lift_step_of_finite
/--
info: 'TopComb.TorusRep.exists_lift_step_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_lift_step_of_finite

#check @TopComb.TorusRep.Lifts.disc
/--
info: 'TopComb.TorusRep.Lifts.disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Lifts.disc

#check @TopComb.TorusRep.Lifts.cylinder
/--
info: 'TopComb.TorusRep.Lifts.cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Lifts.cylinder

#check @TopComb.TorusRep.IsAcyclicMap.lifts_disc
/--
info: 'TopComb.TorusRep.IsAcyclicMap.lifts_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsAcyclicMap.lifts_disc

#check @TopComb.TorusRep.stationaryJoin
/--
info: 'TopComb.TorusRep.stationaryJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.stationaryJoin

#check @TopComb.TorusRep.gHomotopyEquivalent_of_join
/--
info: 'TopComb.TorusRep.gHomotopyEquivalent_of_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.gHomotopyEquivalent_of_join

#check @TopComb.TorusRep.gHomotopyEquivalent_of_generalized
/--
info: 'TopComb.TorusRep.gHomotopyEquivalent_of_generalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.gHomotopyEquivalent_of_generalized

#check @TopComb.TorusRep.exists_isTameSphere_join
/--
info: 'TopComb.TorusRep.exists_isTameSphere_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_isTameSphere_join

#check @TopComb.TorusRep.exists_stable_linear_of_generalized
/--
info: 'TopComb.TorusRep.exists_stable_linear_of_generalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_stable_linear_of_generalized

#check @TopComb.TorusRep.exists_mk_add_eq_of_dimensions
/--
info: 'TopComb.TorusRep.exists_mk_add_eq_of_dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_mk_add_eq_of_dimensions

#check @TopComb.TorusRep.map_linear_generalized_bijective
/--
info: 'TopComb.TorusRep.map_linear_generalized_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_generalized_bijective

#check @TopComb.TorusRep.map_repTypes_bijective
/--
info: 'TopComb.TorusRep.map_repTypes_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_repTypes_bijective

#check @TopComb.TorusRep.Dim_generalized_injective
/--
info: 'TopComb.TorusRep.Dim_generalized_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Dim_generalized_injective

#check @TopComb.TorusRep.exists_characters_of_generalized
/--
info: 'TopComb.TorusRep.exists_characters_of_generalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_characters_of_generalized

#check @TopComb.TorusRep.mk_charRep_mem_linearTypes
/--
info: 'TopComb.TorusRep.mk_charRep_mem_linearTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_charRep_mem_linearTypes

#check @TopComb.TorusRep.exists_stable_linear_of_geometric
/--
info: 'TopComb.TorusRep.exists_stable_linear_of_geometric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_stable_linear_of_geometric

#check @TopComb.TorusRep.map_linear_surjective_of_stable
/--
info: 'TopComb.TorusRep.map_linear_surjective_of_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_surjective_of_stable

#check @TopComb.TorusRep.map_linear_repTypes_bijective
/--
info: 'TopComb.TorusRep.map_linear_repTypes_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_repTypes_bijective

#check @TopComb.TorusRep.map_finiteRepTypes_bijective
/--
info: 'TopComb.TorusRep.map_finiteRepTypes_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_finiteRepTypes_bijective

#check @TopComb.TorusRep.IsAcyclicMap.hasDiskLifting
/--
info: 'TopComb.TorusRep.IsAcyclicMap.hasDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsAcyclicMap.hasDiskLifting

#check @TopComb.TorusRep.hasLifting_of_complex
/--
info: 'TopComb.TorusRep.hasLifting_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasLifting_of_complex

#check @TopComb.TorusRep.exists_smul_circle_eq
/--
info: 'TopComb.TorusRep.exists_smul_circle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_smul_circle_eq

#check @TopComb.TorusRep.smul_eq_iff_mem_ker
/--
info: 'TopComb.TorusRep.smul_eq_iff_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_eq_iff_mem_ker

#check @TopComb.TorusRep.exists_circle_map
/--
info: 'TopComb.TorusRep.exists_circle_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_circle_map

#check @TopComb.TorusRep.exists_lift_sphere
/--
info: 'TopComb.TorusRep.exists_lift_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_lift_sphere

#check @TopComb.TorusRep.ball_joinMap
/--
info: 'TopComb.TorusRep.ball_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ball_joinMap

#check @TopComb.TorusRep.circleIncl
/--
info: 'TopComb.TorusRep.circleIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.circleIncl

#check @TopComb.TorusRep.joinMap_circle
/--
info: 'TopComb.TorusRep.joinMap_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.joinMap_circle

#check @TopComb.TorusRep.HasLifting.join
/--
info: 'TopComb.TorusRep.HasLifting.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasLifting.join

#check @TopComb.TorusRep.scaledWeight
/--
info: 'TopComb.TorusRep.scaledWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scaledWeight

#check @TopComb.TorusRep.scaledWeight_of_pos
/--
info: 'TopComb.TorusRep.scaledWeight_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scaledWeight_of_pos

#check @TopComb.TorusRep.scaledWeight_of_eq_zero
/--
info: 'TopComb.TorusRep.scaledWeight_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scaledWeight_of_eq_zero

#check @TopComb.TorusRep.scaledWeight_nonneg
/--
info: 'TopComb.TorusRep.scaledWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scaledWeight_nonneg

#check @TopComb.TorusRep.scaledWeight_le
/--
info: 'TopComb.TorusRep.scaledWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scaledWeight_le

#check @TopComb.TorusRep.continuous_scaledWeight
/--
info: 'TopComb.TorusRep.continuous_scaledWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_scaledWeight

#check @TopComb.TorusRep.moveJoin
/--
info: 'TopComb.TorusRep.moveJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.moveJoin

#check @TopComb.TorusRep.mem_fixedPoints_join
/--
info: 'TopComb.TorusRep.mem_fixedPoints_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_fixedPoints_join

#check @TopComb.TorusRep.mem_fixedPoints_circle
/--
info: 'TopComb.TorusRep.mem_fixedPoints_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_fixedPoints_circle

#check @TopComb.TorusRep.IsNeighborhoodRetract.join_of_le
/--
info: 'TopComb.TorusRep.IsNeighborhoodRetract.join_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsNeighborhoodRetract.join_of_le

#check @TopComb.TorusRep.IsNeighborhoodRetract.join_of_not_le
/--
info: 'TopComb.TorusRep.IsNeighborhoodRetract.join_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsNeighborhoodRetract.join_of_not_le

#check @TopComb.TorusRep.IsTame.join
/--
info: 'TopComb.TorusRep.IsTame.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTame.join

#check @TopComb.TorusRep.HasLifting
/--
info: 'TopComb.TorusRep.HasLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasLifting

#check @TopComb.TorusRep.DiscMaps
/--
info: 'TopComb.TorusRep.DiscMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DiscMaps

#check @TopComb.TorusRep.DiscMaps.smul_apply
/--
info: 'TopComb.TorusRep.DiscMaps.smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DiscMaps.smul_apply

#check @TopComb.TorusRep.DiscMaps.post
/--
info: 'TopComb.TorusRep.DiscMaps.post' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DiscMaps.post

#check @TopComb.TorusRep.discHomeomorph
/--
info: 'TopComb.TorusRep.discHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.discHomeomorph

#check @TopComb.TorusRep.discHomeomorph_smul
/--
info: 'TopComb.TorusRep.discHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.discHomeomorph_smul

#check @TopComb.TorusRep.IsAcyclicMap.lifts_poly
/--
info: 'TopComb.TorusRep.IsAcyclicMap.lifts_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsAcyclicMap.lifts_poly

#check @TopComb.TorusRep.DiscMaps.isAcyclic_post
/--
info: 'TopComb.TorusRep.DiscMaps.isAcyclic_post' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DiscMaps.isAcyclic_post

#check @TopComb.TorusRep.hasCoveringDimLE_torus_ball
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_torus_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_torus_ball

#check @TopComb.TorusRep.orbitCellPart
/--
info: 'TopComb.TorusRep.orbitCellPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.orbitCellPart

#check @TopComb.TorusRep.hasCoveringDimLE_orbitCellPart
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_orbitCellPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_orbitCellPart

#check @TopComb.TorusRep.hasCoveringDimLE_of_image
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_of_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_of_image

#check @TopComb.TorusRep.hasCoveringDimLE_of_subset_skeleton
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_of_subset_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_of_subset_skeleton

#check @TopComb.TorusRep.hasCoveringDimLE_orbitQuotient
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_orbitQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_orbitQuotient

#check @TopComb.TorusRep.finitistic_orbitQuotient
/--
info: 'TopComb.TorusRep.finitistic_orbitQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finitistic_orbitQuotient

#check @TopComb.TorusRep.IsNeighborhoodRetract
/--
info: 'TopComb.TorusRep.IsNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsNeighborhoodRetract

#check @TopComb.TorusRep.HasOrbitCover
/--
info: 'TopComb.TorusRep.HasOrbitCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasOrbitCover

#check @TopComb.TorusRep.IsTame
/--
info: 'TopComb.TorusRep.IsTame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTame

#check @TopComb.TorusRep.IsNeighborhoodRetract.of_cofibration
/--
info: 'TopComb.TorusRep.IsNeighborhoodRetract.of_cofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsNeighborhoodRetract.of_cofibration

#check @TopComb.TorusRep.hasOrbitCover_of_complex
/--
info: 'TopComb.TorusRep.hasOrbitCover_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasOrbitCover_of_complex

#check @TopComb.TorusRep.fixedPoints_isSubcomplex
/--
info: 'TopComb.TorusRep.fixedPoints_isSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.fixedPoints_isSubcomplex

#check @TopComb.TorusRep.isTame_of_complex
/--
info: 'TopComb.TorusRep.isTame_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isTame_of_complex

#check @TopComb.TorusRep.IsTameSphere
/--
info: 'TopComb.TorusRep.IsTameSphere' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere

#check @TopComb.TorusRep.isTameSphere_of_generalized
/--
info: 'TopComb.TorusRep.isTameSphere_of_generalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isTameSphere_of_generalized

#check @TopComb.TorusRep.IsTameSphere.join
/--
info: 'TopComb.TorusRep.IsTameSphere.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere.join

#check @TopComb.TorusRep.exists_pow_mem
/--
info: 'TopComb.TorusRep.exists_pow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_pow_mem

#check @TopComb.TorusRep.isClosed_adjoinElement
/--
info: 'TopComb.TorusRep.isClosed_adjoinElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_adjoinElement

#check @TopComb.TorusRep.DegreeAt
/--
info: 'TopComb.TorusRep.DegreeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DegreeAt

#check @TopComb.TorusRep.DegreeAt.congr
/--
info: 'TopComb.TorusRep.DegreeAt.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DegreeAt.congr

#check @TopComb.TorusRep.IsTameSphere.not_dvd_degreeAt
/--
info: 'TopComb.TorusRep.IsTameSphere.not_dvd_degreeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere.not_dvd_degreeAt

#check @TopComb.TorusRep.IsTameSphere.isUnit_degreeAt
/--
info: 'TopComb.TorusRep.IsTameSphere.isUnit_degreeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere.isUnit_degreeAt

#check @TopComb.TorusRep.IsTameSphere.isUnit_degree
/--
info: 'TopComb.TorusRep.IsTameSphere.isUnit_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere.isUnit_degree

#check @TopComb.TorusRep.IsTameSphere.exists_inverse
/--
info: 'TopComb.TorusRep.IsTameSphere.exists_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.IsTameSphere.exists_inverse

#check @TopComb.exists_homotopyEquiv_of_isUnit
/--
info: 'TopComb.exists_homotopyEquiv_of_isUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isUnit

#check @TopComb.isWeakHomotopyEquivalence_of_isUnit
/--
info: 'TopComb.isWeakHomotopyEquivalence_of_isUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeakHomotopyEquivalence_of_isUnit

#check @TopComb.TorusRep.MapPath
/--
info: 'TopComb.TorusRep.MapPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.MapPath

#check @TopComb.TorusRep.MapPath.endpoint
/--
info: 'TopComb.TorusRep.MapPath.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.MapPath.endpoint

#check @TopComb.TorusRep.MapPath.source
/--
info: 'TopComb.TorusRep.MapPath.source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.MapPath.source

#check @TopComb.TorusRep.MapPath.isAcyclic_endpoint
/--
info: 'TopComb.TorusRep.MapPath.isAcyclic_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.MapPath.isAcyclic_endpoint

#check @TopComb.TorusRep.HasLifting.exists_right_inverse
/--
info: 'TopComb.TorusRep.HasLifting.exists_right_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasLifting.exists_right_inverse

#check @TopComb.TorusRep.HasLifting.exists_inverse
/--
info: 'TopComb.TorusRep.HasLifting.exists_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasLifting.exists_inverse

#check @TopComb.TorusRep.HasLifting.gHomotopyEquivalent
/--
info: 'TopComb.TorusRep.HasLifting.gHomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.HasLifting.gHomotopyEquivalent
