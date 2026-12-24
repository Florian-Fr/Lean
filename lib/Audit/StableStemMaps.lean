module

import TopComb.EquivariantHomotopy.StableStemInduction.StemInvariants
import TopComb.EquivariantHomotopy.StableStemInduction.InductionIndex
import TopComb.EquivariantHomotopy.StableStemInduction.HomomorphismRestriction
import TopComb.EquivariantHomotopy.StableStemInduction.StemFixedPoints
import TopComb.EquivariantHomotopy.StableStemInduction.SmashInduction
import TopComb.EquivariantHomotopy.StableStemInduction.InducedSpheres
import TopComb.EquivariantHomotopy.StableStemInduction.SmashDegree
import TopComb.EquivariantHomotopy.StableStemInduction.StemMulInduction

/-! # Axiom audit of the maps between the rings of stable self-maps of `S⁰`

Prints the definitions and results of the modules of `EquivariantHomotopy/StableStemInduction/` on
functions on `ω₀ᴳ`, the extension homomorphism and the index, restriction along homomorphisms, fixed
points and multiplicative induction (after T. tom Dieck, *Transformation Groups*, Section IV.2) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/StableStemMaps.lean`.
-/

#check @TopComb.stemClass_eq_of_linearEquiv
/--
info: 'TopComb.stemClass_eq_of_linearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_eq_of_linearEquiv

#check @TopComb.StemInvariant
/--
info: 'TopComb.StemInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StemInvariant

#check @TopComb.StemInvariant.eq_of_stemClass_eq
/--
info: 'TopComb.StemInvariant.eq_of_stemClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StemInvariant.eq_of_stemClass_eq

#check @TopComb.StemInvariant.lift
/--
info: 'TopComb.StemInvariant.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StemInvariant.lift

#check @TopComb.StemInvariant.lift_stemClass
/--
info: 'TopComb.StemInvariant.lift_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StemInvariant.lift_stemClass

#check @TopComb.sphereFixedDegree_eq_of_homeomorph
/--
info: 'TopComb.sphereFixedDegree_eq_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_homeomorph

#check @TopComb.orbitTransferMap_of_mem
/--
info: 'TopComb.orbitTransferMap_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTransferMap_of_mem

#check @TopComb.orbitTransferMap_of_forall_notMem
/--
info: 'TopComb.orbitTransferMap_of_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTransferMap_of_forall_notMem

#check @TopComb.stabMap_mk_sphereAdd
/--
info: 'TopComb.stabMap_mk_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabMap_mk_sphereAdd

#check @TopComb.adjointSmashMap
/--
info: 'TopComb.adjointSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.adjointSmashMap

#check @TopComb.adjointSmashMap_mk
/--
info: 'TopComb.adjointSmashMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.adjointSmashMap_mk

#check @TopComb.inducedEquiv_stableClass
/--
info: 'TopComb.inducedEquiv_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedEquiv_stableClass

#check @TopComb.stemInduction_inducedEquiv
/--
info: 'TopComb.stemInduction_inducedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_inducedEquiv

#check @TopComb.SeparatedPoints.restrict
/--
info: 'TopComb.SeparatedPoints.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.restrict

#check @TopComb.SeparatedPoints.collapse_smul
/--
info: 'TopComb.SeparatedPoints.collapse_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.collapse_smul

#check @TopComb.finrank_repFixed_subgroup_pos
/--
info: 'TopComb.finrank_repFixed_subgroup_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixed_subgroup_pos

#check @TopComb.inducedSetPoints
/--
info: 'TopComb.inducedSetPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSetPoints

#check @TopComb.stemClass_inducedSetPoints
/--
info: 'TopComb.stemClass_inducedSetPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_inducedSetPoints

#check @TopComb.stemInduction_stemIndex
/--
info: 'TopComb.stemInduction_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_stemIndex

#check @TopComb.stemInduction_burnsideStemHom
/--
info: 'TopComb.stemInduction_burnsideStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_burnsideStemHom

#check @TopComb.stemDegree_stemInduction
/--
info: 'TopComb.stemDegree_stemInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemInduction

#check @TopComb.stemRingHomOfDegrees
/--
info: 'TopComb.stemRingHomOfDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemRingHomOfDegrees

#check @TopComb.SphereSelfMap.pullback
/--
info: 'TopComb.SphereSelfMap.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSelfMap.pullback

#check @TopComb.SphereSelfMap.pullback_apply
/--
info: 'TopComb.SphereSelfMap.pullback_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSelfMap.pullback_apply

#check @TopComb.SphereSelfMap.pullback_homotopic
/--
info: 'TopComb.SphereSelfMap.pullback_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSelfMap.pullback_homotopic

#check @TopComb.SphereSelfMap.pullback_smash
/--
info: 'TopComb.SphereSelfMap.pullback_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSelfMap.pullback_smash

#check @TopComb.pullbackInvariant
/--
info: 'TopComb.pullbackInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackInvariant

#check @TopComb.sphereFixedDegree_pullback
/--
info: 'TopComb.sphereFixedDegree_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_pullback

#check @TopComb.stemDegree_lift_pullbackInvariant
/--
info: 'TopComb.stemDegree_lift_pullbackInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_lift_pullbackInvariant

#check @TopComb.stemPullback
/--
info: 'TopComb.stemPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback

#check @TopComb.stemPullback_stemClass
/--
info: 'TopComb.stemPullback_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_stemClass

#check @TopComb.stemDegree_stemPullback
/--
info: 'TopComb.stemDegree_stemPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemPullback

#check @TopComb.stemPullback_burnsideStemEquiv
/--
info: 'TopComb.stemPullback_burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_burnsideStemEquiv

#check @TopComb.stemPullback_stemIndex
/--
info: 'TopComb.stemPullback_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_stemIndex

#check @TopComb.stemPullback_subtype
/--
info: 'TopComb.stemPullback_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_subtype

#check @TopComb.stemPullback_comp
/--
info: 'TopComb.stemPullback_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_comp

#check @TopComb.stemPullback_id
/--
info: 'TopComb.stemPullback_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_id

#check @TopComb.IsFixedRep.sphereMap
/--
info: 'TopComb.IsFixedRep.sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sphereMap

#check @TopComb.IsFixedRep.map_sphereMap
/--
info: 'TopComb.IsFixedRep.map_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.map_sphereMap

#check @TopComb.IsFixedRep.sphereMap_eq
/--
info: 'TopComb.IsFixedRep.sphereMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sphereMap_eq

#check @TopComb.IsFixedRep.sphereMap_homotopic
/--
info: 'TopComb.IsFixedRep.sphereMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sphereMap_homotopic

#check @TopComb.IsFixedRep.sphereMap_smash
/--
info: 'TopComb.IsFixedRep.sphereMap_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sphereMap_smash

#check @TopComb.IsFixedRep.stemClass_sphereMap_eq
/--
info: 'TopComb.IsFixedRep.stemClass_sphereMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.stemClass_sphereMap_eq

#check @TopComb.IsFixedRep.stemClass_sphereMap_id_smash
/--
info: 'TopComb.IsFixedRep.stemClass_sphereMap_id_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.stemClass_sphereMap_id_smash

#check @TopComb.kernelFixedInvariant
/--
info: 'TopComb.kernelFixedInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelFixedInvariant

#check @TopComb.lift_kernelFixedInvariant
/--
info: 'TopComb.lift_kernelFixedInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lift_kernelFixedInvariant

#check @TopComb.forall_mem_smul_eq_iff_comap
/--
info: 'TopComb.forall_mem_smul_eq_iff_comap' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_mem_smul_eq_iff_comap

#check @TopComb.IsFixedRep.sphereFixedDegree_sphereMap
/--
info: 'TopComb.IsFixedRep.sphereFixedDegree_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sphereFixedDegree_sphereMap

#check @TopComb.stemDegree_lift_kernelFixedInvariant
/--
info: 'TopComb.stemDegree_lift_kernelFixedInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_lift_kernelFixedInvariant

#check @TopComb.stemKernelFixed
/--
info: 'TopComb.stemKernelFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemKernelFixed

#check @TopComb.stemKernelFixed_stemClass
/--
info: 'TopComb.stemKernelFixed_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemKernelFixed_stemClass

#check @TopComb.stemDegree_stemKernelFixed
/--
info: 'TopComb.stemDegree_stemKernelFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemKernelFixed

#check @TopComb.stemKernelFixed_stemPullback
/--
info: 'TopComb.stemKernelFixed_stemPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemKernelFixed_stemPullback

#check @TopComb.stemFixedPoints
/--
info: 'TopComb.stemFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPoints

#check @TopComb.stemFixedPoints_stemClass
/--
info: 'TopComb.stemFixedPoints_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPoints_stemClass

#check @TopComb.stemDegree_stemFixedPoints
/--
info: 'TopComb.stemDegree_stemFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemFixedPoints

#check @TopComb.stemFixedPoints_burnsideStemEquiv
/--
info: 'TopComb.stemFixedPoints_burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPoints_burnsideStemEquiv

#check @TopComb.stemFixedPoints_stemIndex
/--
info: 'TopComb.stemFixedPoints_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPoints_stemIndex

#check @TopComb.smashInducedWedge
/--
info: 'TopComb.smashInducedWedge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashInducedWedge

#check @TopComb.SmashInduced
/--
info: 'TopComb.SmashInduced' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced

#check @TopComb.SmashInduced.mk
/--
info: 'TopComb.SmashInduced.mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.mk

#check @TopComb.SmashInduced.base
/--
info: 'TopComb.SmashInduced.base' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.base

#check @TopComb.SmashInduced.smul_mk
/--
info: 'TopComb.SmashInduced.smul_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.smul_mk

#check @TopComb.SmashInduced.smul_base
/--
info: 'TopComb.SmashInduced.smul_base' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.smul_base

#check @TopComb.SmashInduced.mk_eq_base_iff
/--
info: 'TopComb.SmashInduced.mk_eq_base_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.mk_eq_base_iff

#check @TopComb.SmashInduced.isCollapse_mk
/--
info: 'TopComb.SmashInduced.isCollapse_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.isCollapse_mk

#check @TopComb.SmashInduced.continuous_mk
/--
info: 'TopComb.SmashInduced.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.continuous_mk

#check @TopComb.SmashInduced.induction
/--
info: 'TopComb.SmashInduced.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.induction

#check @TopComb.SmashInduced.post
/--
info: 'TopComb.SmashInduced.post' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.post

#check @TopComb.SmashInduced.post_apply
/--
info: 'TopComb.SmashInduced.post_apply' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.post_apply

#check @TopComb.SmashInduced.post_mem_wedge
/--
info: 'TopComb.SmashInduced.post_mem_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.post_mem_wedge

#check @TopComb.SmashInduced.map
/--
info: 'TopComb.SmashInduced.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.map

#check @TopComb.SmashInduced.map_mk
/--
info: 'TopComb.SmashInduced.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.map_mk

#check @TopComb.SmashInduced.map_id
/--
info: 'TopComb.SmashInduced.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.map_id

#check @TopComb.SmashInduced.map_comp
/--
info: 'TopComb.SmashInduced.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.map_comp

#check @TopComb.SmashInduced.map_homotopic
/--
info: 'TopComb.SmashInduced.map_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.map_homotopic

#check @TopComb.SmashInduced.classesMap
/--
info: 'TopComb.SmashInduced.classesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.classesMap

#check @TopComb.SmashInduced.classesMap_mk
/--
info: 'TopComb.SmashInduced.classesMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.classesMap_mk

#check @TopComb.SmashInduced.isCollapse_mk_coords
/--
info: 'TopComb.SmashInduced.isCollapse_mk_coords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashInduced.isCollapse_mk_coords

#check @TopComb.isCollapse_of_isOpenEmbedding
/--
info: 'TopComb.isCollapse_of_isOpenEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_of_isOpenEmbedding

#check @TopComb.coindToOnePoint
/--
info: 'TopComb.coindToOnePoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindToOnePoint

#check @TopComb.coindToOnePoint_apply
/--
info: 'TopComb.coindToOnePoint_apply' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindToOnePoint_apply

#check @TopComb.range_coindToOnePoint
/--
info: 'TopComb.range_coindToOnePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_coindToOnePoint

#check @TopComb.isOpenEmbedding_coindToOnePoint
/--
info: 'TopComb.isOpenEmbedding_coindToOnePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_coindToOnePoint

#check @TopComb.compactSpace_coinduced
/--
info: 'TopComb.compactSpace_coinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_coinduced

#check @TopComb.t2Space_coinduced
/--
info: 'TopComb.t2Space_coinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_coinduced

#check @TopComb.coindOnePointProj
/--
info: 'TopComb.coindOnePointProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindOnePointProj

#check @TopComb.coindOnePointProj_coe
/--
info: 'TopComb.coindOnePointProj_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindOnePointProj_coe

#check @TopComb.coindOnePointProj_infty
/--
info: 'TopComb.coindOnePointProj_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindOnePointProj_infty

#check @TopComb.isCollapse_coindOnePointProj
/--
info: 'TopComb.isCollapse_coindOnePointProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_coindOnePointProj

#check @TopComb.onePointCoinducedHomeomorph
/--
info: 'TopComb.onePointCoinducedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointCoinducedHomeomorph

#check @TopComb.onePointCoinducedHomeomorph_proj
/--
info: 'TopComb.onePointCoinducedHomeomorph_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointCoinducedHomeomorph_proj

#check @TopComb.onePointCoinducedHomeomorph_coe
/--
info: 'TopComb.onePointCoinducedHomeomorph_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointCoinducedHomeomorph_coe

#check @TopComb.onePointCoinducedHomeomorph_infty
/--
info: 'TopComb.onePointCoinducedHomeomorph_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointCoinducedHomeomorph_infty

#check @TopComb.onePointCoinducedHomeomorph_smul
/--
info: 'TopComb.onePointCoinducedHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointCoinducedHomeomorph_smul

#check @TopComb.mulIndSubmodule
/--
info: 'TopComb.mulIndSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSubmodule

#check @TopComb.MulIndRep
/--
info: 'TopComb.MulIndRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep

#check @TopComb.MulIndRep.eval
/--
info: 'TopComb.MulIndRep.eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.eval

#check @TopComb.MulIndRep.ofFun
/--
info: 'TopComb.MulIndRep.ofFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.ofFun

#check @TopComb.MulIndRep.eval_ofFun
/--
info: 'TopComb.MulIndRep.eval_ofFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.eval_ofFun

#check @TopComb.MulIndRep.eval_mul
/--
info: 'TopComb.MulIndRep.eval_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.eval_mul

#check @TopComb.MulIndRep.ext
/--
info: 'TopComb.MulIndRep.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.ext

#check @TopComb.MulIndRep.smul_apply
/--
info: 'TopComb.MulIndRep.smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.smul_apply

#check @TopComb.MulIndRep.homeomorphCoinduced
/--
info: 'TopComb.MulIndRep.homeomorphCoinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.homeomorphCoinduced

#check @TopComb.mulIndSphereHomeomorph
/--
info: 'TopComb.mulIndSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereHomeomorph

#check @TopComb.mulIndSphereHomeomorph_coe
/--
info: 'TopComb.mulIndSphereHomeomorph_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereHomeomorph_coe

#check @TopComb.mulIndSphereHomeomorph_infty
/--
info: 'TopComb.mulIndSphereHomeomorph_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereHomeomorph_infty

#check @TopComb.mulIndSphereHomeomorph_smul
/--
info: 'TopComb.mulIndSphereHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereHomeomorph_smul

#check @TopComb.mulIndProj
/--
info: 'TopComb.mulIndProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndProj

#check @TopComb.mulIndProj_coe
/--
info: 'TopComb.mulIndProj_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndProj_coe

#check @TopComb.mulIndProj_infty
/--
info: 'TopComb.mulIndProj_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndProj_infty

#check @TopComb.exists_infty_or_exists_mulIndRep
/--
info: 'TopComb.exists_infty_or_exists_mulIndRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_infty_or_exists_mulIndRep

#check @TopComb.mulIndProj_surjective
/--
info: 'TopComb.mulIndProj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndProj_surjective

#check @TopComb.mulIndSphereHomeomorph_proj
/--
info: 'TopComb.mulIndSphereHomeomorph_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereHomeomorph_proj

#check @TopComb.mulIndSphereToSmash
/--
info: 'TopComb.mulIndSphereToSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereToSmash

#check @TopComb.mulIndSphereOfSmash
/--
info: 'TopComb.mulIndSphereOfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereOfSmash

#check @TopComb.mulIndSphereMap
/--
info: 'TopComb.mulIndSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap

#check @TopComb.mulIndSphereMap_proj
/--
info: 'TopComb.mulIndSphereMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap_proj

#check @TopComb.mulIndSphere_ext
/--
info: 'TopComb.mulIndSphere_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphere_ext

#check @TopComb.mulIndSphereMap_id
/--
info: 'TopComb.mulIndSphereMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap_id

#check @TopComb.mulIndSphereMap_comp
/--
info: 'TopComb.mulIndSphereMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap_comp

#check @TopComb.mulIndSphereMap_homotopic
/--
info: 'TopComb.mulIndSphereMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap_homotopic

#check @TopComb.mulIndIso
/--
info: 'TopComb.mulIndIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndIso

#check @TopComb.mulIndIso_apply
/--
info: 'TopComb.mulIndIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndIso_apply

#check @TopComb.mulIndIso_smul
/--
info: 'TopComb.mulIndIso_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndIso_smul

#check @TopComb.coindSphereAdd
/--
info: 'TopComb.coindSphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindSphereAdd

#check @TopComb.sphereAdd_mulIndProj
/--
info: 'TopComb.sphereAdd_mulIndProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereAdd_mulIndProj

#check @TopComb.mulIndSphereMap_smash
/--
info: 'TopComb.mulIndSphereMap_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndSphereMap_smash

#check @TopComb.mulIndInvariant
/--
info: 'TopComb.mulIndInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulIndInvariant

#check @TopComb.stemMulInd
/--
info: 'TopComb.stemMulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulInd

#check @TopComb.stemMulInd_stemClass
/--
info: 'TopComb.stemMulInd_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulInd_stemClass

#check @TopComb.spherePiProj
/--
info: 'TopComb.spherePiProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj

#check @TopComb.spherePiProj_coe
/--
info: 'TopComb.spherePiProj_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj_coe

#check @TopComb.spherePiProj_infty
/--
info: 'TopComb.spherePiProj_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj_infty

#check @TopComb.exists_infty_or_exists_pi
/--
info: 'TopComb.exists_infty_or_exists_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_infty_or_exists_pi

#check @TopComb.spherePiProj_smul
/--
info: 'TopComb.spherePiProj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj_smul

#check @TopComb.isCollapse_spherePiProj
/--
info: 'TopComb.isCollapse_spherePiProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_spherePiProj

#check @TopComb.spherePiProj_map_of_mem
/--
info: 'TopComb.spherePiProj_map_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj_map_of_mem

#check @TopComb.isCollapse_spherePiProj_complex
/--
info: 'TopComb.isCollapse_spherePiProj_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_spherePiProj_complex

#check @TopComb.spherePiMap
/--
info: 'TopComb.spherePiMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiMap

#check @TopComb.spherePiMap_proj
/--
info: 'TopComb.spherePiMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiMap_proj

#check @TopComb.spherePi_ext
/--
info: 'TopComb.spherePi_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePi_ext

#check @TopComb.spherePiMap_id
/--
info: 'TopComb.spherePiMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiMap_id

#check @TopComb.spherePiMap_comp
/--
info: 'TopComb.spherePiMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiMap_comp

#check @TopComb.piSplitIso
/--
info: 'TopComb.piSplitIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piSplitIso

#check @TopComb.piSplitIso_smul
/--
info: 'TopComb.piSplitIso_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piSplitIso_smul

#check @TopComb.spherePiProj_eq_sphereAdd
/--
info: 'TopComb.spherePiProj_eq_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiProj_eq_sphereAdd

#check @TopComb.spherePiMap_update
/--
info: 'TopComb.spherePiMap_update' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePiMap_update

#check @TopComb.sphereFixedDegree_spherePiMap
/--
info: 'TopComb.sphereFixedDegree_spherePiMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_spherePiMap

#check @TopComb.CosetOrbits
/--
info: 'TopComb.CosetOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetOrbits

#check @TopComb.exists_eq_mul_out_mul
/--
info: 'TopComb.exists_eq_mul_out_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_out_mul

#check @TopComb.Coinduced.apply_mul_of_fixed
/--
info: 'TopComb.Coinduced.apply_mul_of_fixed' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.apply_mul_of_fixed

#check @TopComb.Coinduced.smul_apply_out
/--
info: 'TopComb.Coinduced.smul_apply_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.smul_apply_out

#check @TopComb.Coinduced.ext_out
/--
info: 'TopComb.Coinduced.ext_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.ext_out

#check @TopComb.MulIndRep.toSphere
/--
info: 'TopComb.MulIndRep.toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.toSphere

#check @TopComb.MulIndRep.toSphere_apply
/--
info: 'TopComb.MulIndRep.toSphere_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.toSphere_apply

#check @TopComb.MulIndRep.smul_toSphere
/--
info: 'TopComb.MulIndRep.smul_toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.smul_toSphere

#check @TopComb.MulIndRep.fixedEval
/--
info: 'TopComb.MulIndRep.fixedEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.fixedEval

#check @TopComb.MulIndRep.bijective_fixedEval
/--
info: 'TopComb.MulIndRep.bijective_fixedEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.bijective_fixedEval

#check @TopComb.MulIndRep.fixedEquiv
/--
info: 'TopComb.MulIndRep.fixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.fixedEquiv

#check @TopComb.MulIndRep.fixedEquiv_apply
/--
info: 'TopComb.MulIndRep.fixedEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulIndRep.fixedEquiv_apply

#check @TopComb.sphereFixedDegree_mulIndSphereMap
/--
info: 'TopComb.sphereFixedDegree_mulIndSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_mulIndSphereMap

#check @TopComb.stemDegree_stemClass_mulIndSphereMap
/--
info: 'TopComb.stemDegree_stemClass_mulIndSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemClass_mulIndSphereMap

#check @TopComb.stemDegree_stemMulInd
/--
info: 'TopComb.stemDegree_stemMulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemMulInd

#check @TopComb.stemMulInd_burnsideStemEquiv
/--
info: 'TopComb.stemMulInd_burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulInd_burnsideStemEquiv

#check @TopComb.stemMulInd_stemIndex
/--
info: 'TopComb.stemMulInd_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulInd_stemIndex

#check @TopComb.stemMulIndHom
/--
info: 'TopComb.stemMulIndHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndHom

#check @TopComb.stemMulIndHom_apply
/--
info: 'TopComb.stemMulIndHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndHom_apply
