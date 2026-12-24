module

import TopComb.EquivariantRetracts.StrataExtension.ClosedFamilies
import TopComb.EquivariantRetracts.StrataExtension.Extension
import TopComb.EquivariantRetracts.StrataExtension.FiniteWeylSteps
import TopComb.EquivariantRetracts.StrataExtension.Homotopy
import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
import TopComb.EquivariantRetracts.StrataExtension.LinearSubspaces
import TopComb.EquivariantRetracts.StrataExtension.LocallySmoothPairs
import TopComb.EquivariantRetracts.StrataExtension.PolyhedralDomination
import TopComb.EquivariantRetracts.StrataExtension.PolyhedronBundles
import TopComb.EquivariantRetracts.StrataExtension.SingleStratum
import TopComb.EquivariantRetracts.StrataExtension.SphereExtension
import TopComb.EquivariantRetracts.StrataExtension.StratumDimension
import TopComb.EquivariantRetracts.StrataExtension.Unions

/-! # Axiom audit: extension of equivariant maps controlled by the dimension of the strata

Prints the main results of `EquivariantRetracts/StrataExtension/`: the extension of equivariant maps
and homotopies on compact `G`-ENRs for a compact Lie group `G`, controlled by the covering dimension
of the orbit spaces of the strata and the homotopy groups of the fixed point sets of the target, and
the cases of representation spheres, disks and spheres of characters. Checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StrataExtension.lean`.
-/

#check @TopComb.IsENR.exists_polyhedral_domination
/--
info: 'TopComb.IsENR.exists_polyhedral_domination' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_polyhedral_domination

#check @TopComb.exists_extension_orbitsOver
/--
info: 'TopComb.exists_extension_orbitsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_orbitsOver

#check @TopComb.IsGENR.exists_map_homotopic_over
/--
info: 'TopComb.IsGENR.exists_map_homotopic_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_map_homotopic_over

#check @TopComb.IsGENR.exists_extension_of_oneType
/--
info: 'TopComb.IsGENR.exists_extension_of_oneType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_extension_of_oneType

#check @TopComb.IsGENR.exists_map_near
/--
info: 'TopComb.IsGENR.exists_map_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_map_near

#check @TopComb.IsGENR.union
/--
info: 'TopComb.IsGENR.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.union

#check @TopComb.IsGENR.withTypesIn
/--
info: 'TopComb.IsGENR.withTypesIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.withTypesIn

#check @TopComb.IsGENR.orbitType_induction
/--
info: 'TopComb.IsGENR.orbitType_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.orbitType_induction

#check @TopComb.IsGENR.exists_extension_of_isConnBelow
/--
info: 'TopComb.IsGENR.exists_extension_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_extension_of_isConnBelow

#check @TopComb.IsGENR.exists_extension_of_isConnBelow_of_isClosed
/--
info: 'TopComb.IsGENR.exists_extension_of_isConnBelow_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_extension_of_isConnBelow_of_isClosed

#check @TopComb.IsGENR.cylinder
/--
info: 'TopComb.IsGENR.cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.cylinder

#check @TopComb.IsGENR.cylinderBoundary
/--
info: 'TopComb.IsGENR.cylinderBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.cylinderBoundary

#check @TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow
/--
info: 'TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow

#check @TopComb.IsGENR.exists_homotopy_of_isConnBelow
/--
info: 'TopComb.IsGENR.exists_homotopy_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_homotopy_of_isConnBelow

#check @TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow_of_isClosed
/--
info: 'TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow_of_isClosed

#check @TopComb.exists_coveringDim_normalizerQuotient
/--
info: 'TopComb.exists_coveringDim_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_normalizerQuotient

#check @TopComb.coveringDim_quotientPointsOfType_add_weyl_le
/--
info: 'TopComb.coveringDim_quotientPointsOfType_add_weyl_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_add_weyl_le

#check @TopComb.IsLocallySmooth.coveringDim_quotientPointsOfType_add_weyl_le
/--
info: 'TopComb.IsLocallySmooth.coveringDim_quotientPointsOfType_add_weyl_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.coveringDim_quotientPointsOfType_add_weyl_le

#check @TopComb.weylDim_pos
/--
info: 'TopComb.weylDim_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylDim_pos

#check @TopComb.hasCoveringDimLE_stratum
/--
info: 'TopComb.hasCoveringDimLE_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_stratum

#check @TopComb.IsGENR.exists_extension_of_weylDim
/--
info: 'TopComb.IsGENR.exists_extension_of_weylDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_extension_of_weylDim

#check @TopComb.IsGENR.exists_homotopy_extension_of_weylDim
/--
info: 'TopComb.IsGENR.exists_homotopy_extension_of_weylDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_homotopy_extension_of_weylDim

#check @TopComb.IsGENR.exists_homotopy_extension_of_infinite
/--
info: 'TopComb.IsGENR.exists_homotopy_extension_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_homotopy_extension_of_infinite

#check @TopComb.IsGENR.homotopyExtends_of_finite_steps
/--
info: 'TopComb.IsGENR.homotopyExtends_of_finite_steps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homotopyExtends_of_finite_steps

#check @TopComb.isLocallySmooth_unitSphere
/--
info: 'TopComb.isLocallySmooth_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_unitSphere

#check @TopComb.hasCoveringDimLE_fixedPoints_unitSphere
/--
info: 'TopComb.hasCoveringDimLE_fixedPoints_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_fixedPoints_unitSphere

#check @TopComb.isGENR_representation
/--
info: 'TopComb.isGENR_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_representation

#check @TopComb.isLocallySmooth_representation
/--
info: 'TopComb.isLocallySmooth_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_representation

#check @TopComb.isGENR_onePoint
/--
info: 'TopComb.isGENR_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_onePoint

#check @TopComb.isLocallySmooth_onePoint
/--
info: 'TopComb.isLocallySmooth_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_onePoint

#check @TopComb.hasCoveringDimLE_fixedPoints_onePoint
/--
info: 'TopComb.hasCoveringDimLE_fixedPoints_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_fixedPoints_onePoint

#check @TopComb.exists_extension_onePoint
/--
info: 'TopComb.exists_extension_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_onePoint

#check @TopComb.exists_homotopy_extension_onePoint
/--
info: 'TopComb.exists_homotopy_extension_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_extension_onePoint

#check @TopComb.exists_homotopy_extension_onePoint_of_infinite
/--
info: 'TopComb.exists_homotopy_extension_onePoint_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_extension_onePoint_of_infinite

#check @TopComb.homotopyExtends_onePoint_of_finite_steps
/--
info: 'TopComb.homotopyExtends_onePoint_of_finite_steps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyExtends_onePoint_of_finite_steps

#check @TopComb.exists_pointed_homotopy_onePoint
/--
info: 'TopComb.exists_pointed_homotopy_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pointed_homotopy_onePoint

#check @TopComb.exists_extension_unitSphere
/--
info: 'TopComb.exists_extension_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_unitSphere

#check @TopComb.exists_homotopy_extension_unitSphere
/--
info: 'TopComb.exists_homotopy_extension_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_extension_unitSphere

#check @TopComb.exists_homotopy_unitSphere_of_infinite
/--
info: 'TopComb.exists_homotopy_unitSphere_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_unitSphere_of_infinite

#check @TopComb.isGENR_closedBall
/--
info: 'TopComb.isGENR_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_closedBall

#check @TopComb.exists_extension_closedBall
/--
info: 'TopComb.exists_extension_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_closedBall

#check @TopComb.exists_homotopy_extension_closedBall
/--
info: 'TopComb.exists_homotopy_extension_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_extension_closedBall

#check @TopComb.isGENR_onePointSubspace
/--
info: 'TopComb.isGENR_onePointSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_onePointSubspace

#check @TopComb.isGENR_sphereSubspace
/--
info: 'TopComb.isGENR_sphereSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_sphereSubspace

#check @TopComb.isGENR_closedBallBoundary
/--
info: 'TopComb.isGENR_closedBallBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_closedBallBoundary

#check @TopComb.exists_extension_onePointSubspace
/--
info: 'TopComb.exists_extension_onePointSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_onePointSubspace

#check @TopComb.exists_extension_sphereSubspace
/--
info: 'TopComb.exists_extension_sphereSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_sphereSubspace

#check @TopComb.exists_extension_closedBallBoundary
/--
info: 'TopComb.exists_extension_closedBallBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_closedBallBoundary
