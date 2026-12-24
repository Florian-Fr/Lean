module

import TopComb.EquivariantHomotopy.PicardRealization.BurnsideMatrix
import TopComb.EquivariantHomotopy.PicardRealization.ConeBoundary
import TopComb.EquivariantHomotopy.PicardRealization.DegreeCone
import TopComb.EquivariantHomotopy.PicardRealization.FixedHomology
import TopComb.EquivariantHomotopy.PicardRealization.HomologySpheres
import TopComb.EquivariantHomotopy.PicardRealization.OrdinarySpheres
import TopComb.EquivariantHomotopy.PicardRealization.SphereDegrees
import TopComb.EquivariantHomotopy.PicardRealization.Surjectivity
import TopComb.EquivariantHomotopy.PicardRealization.WedgeComplex
import TopComb.EquivariantHomotopy.PicardRealization.WedgeHomology

/-! # Axiom audit: realization of the elements of the Picard group

The declarations of `EquivariantHomotopy/PicardRealization/`: each function on the conjugacy classes
of subgroups of a finite group `G` with values prime to `o(G)` is the degree function of a `G`-map
between homotopy representations, after T. tom Dieck, *Transformation Groups*, Theorem II(10.27).
Each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/PicardRealization.lean`.
-/

#check @TopComb.idemCoeff
/--
info: 'TopComb.idemCoeff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.idemCoeff

#check @TopComb.coidemCoeff
/--
info: 'TopComb.coidemCoeff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coidemCoeff

#check @TopComb.SumSystem
/--
info: 'TopComb.SumSystem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem

#check @TopComb.SumSystem.hom_ext
/--
info: 'TopComb.SumSystem.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.hom_ext

#check @TopComb.SumSystem.eq_zero_of_proj
/--
info: 'TopComb.SumSystem.eq_zero_of_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.eq_zero_of_proj

#check @TopComb.SumSystem.IsShift
/--
info: 'TopComb.SumSystem.IsShift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.IsShift

#check @TopComb.SumSystem.IsShift.surjective
/--
info: 'TopComb.SumSystem.IsShift.surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.IsShift.surjective

#check @TopComb.SumSystem.IsShift.proj_map
/--
info: 'TopComb.SumSystem.IsShift.proj_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.IsShift.proj_map

#check @TopComb.SumSystem.IsShift.map_kernel
/--
info: 'TopComb.SumSystem.IsShift.map_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.IsShift.map_kernel

#check @TopComb.SumSystem.IsShift.exists_of_map_eq_zero
/--
info: 'TopComb.SumSystem.IsShift.exists_of_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumSystem.IsShift.exists_of_map_eq_zero

#check @TopComb.HomotopyRep.exists_burnside_matrix
/--
info: 'TopComb.HomotopyRep.exists_burnside_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_burnside_matrix

#check @TopComb.PointedGSpace.red
/--
info: 'TopComb.PointedGSpace.red' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.red

#check @TopComb.PointedGSpace.redMap
/--
info: 'TopComb.PointedGSpace.redMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap

#check @TopComb.PointedGSpace.redMap_comp
/--
info: 'TopComb.PointedGSpace.redMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_comp

#check @TopComb.PointedGSpace.redMap_id
/--
info: 'TopComb.PointedGSpace.redMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_id

#check @TopComb.PointedGSpace.redMap_homotopic
/--
info: 'TopComb.PointedGSpace.redMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_homotopic

#check @TopComb.PointedGSpace.subsingleton_red_point
/--
info: 'TopComb.PointedGSpace.subsingleton_red_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_red_point

#check @TopComb.PointedGSpace.redMap_constHom
/--
info: 'TopComb.PointedGSpace.redMap_constHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_constHom

#check @TopComb.PointedGSpace.baseEquiv
/--
info: 'TopComb.PointedGSpace.baseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.baseEquiv

#check @TopComb.PointedGSpace.idBoundary
/--
info: 'TopComb.PointedGSpace.idBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.idBoundary

#check @TopComb.PointedGSpace.bijective_idBoundary
/--
info: 'TopComb.PointedGSpace.bijective_idBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.bijective_idBoundary

#check @TopComb.PointedGSpace.pairEquiv
/--
info: 'TopComb.PointedGSpace.pairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.pairEquiv

#check @TopComb.PointedGSpace.coneBoundary
/--
info: 'TopComb.PointedGSpace.coneBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneBoundary

#check @TopComb.PointedGSpace.coneBoundary_apply
/--
info: 'TopComb.PointedGSpace.coneBoundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneBoundary_apply

#check @TopComb.PointedGSpace.coneBoundary_eq
/--
info: 'TopComb.PointedGSpace.coneBoundary_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneBoundary_eq

#check @TopComb.PointedGSpace.exists_coneBoundary
/--
info: 'TopComb.PointedGSpace.exists_coneBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_coneBoundary

#check @TopComb.PointedGSpace.exact_map_coneIncl
/--
info: 'TopComb.PointedGSpace.exact_map_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exact_map_coneIncl

#check @TopComb.PointedGSpace.exact_map_coneBoundary
/--
info: 'TopComb.PointedGSpace.exact_map_coneBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exact_map_coneBoundary

#check @TopComb.PointedGSpace.coneBoundary_naturality
/--
info: 'TopComb.PointedGSpace.coneBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneBoundary_naturality

#check @TopComb.PointedGSpace.exact_coneBoundary_map
/--
info: 'TopComb.PointedGSpace.exact_coneBoundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exact_coneBoundary_map

#check @TopComb.PointedGSpace.bijective_coneBoundary_susp
/--
info: 'TopComb.PointedGSpace.bijective_coneBoundary_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.bijective_coneBoundary_susp

#check @TopComb.PointedGSpace.suspEquiv
/--
info: 'TopComb.PointedGSpace.suspEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspEquiv

#check @TopComb.PointedGSpace.suspEquiv_map
/--
info: 'TopComb.PointedGSpace.suspEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspEquiv_map

#check @TopComb.PointedGSpace.collapse
/--
info: 'TopComb.PointedGSpace.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.collapse

#check @TopComb.PointedGSpace.suspEquiv_collapse
/--
info: 'TopComb.PointedGSpace.suspEquiv_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspEquiv_collapse

#check @TopComb.PointedGSpace.HasFixedDegree
/--
info: 'TopComb.PointedGSpace.HasFixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasFixedDegree

#check @TopComb.PointedGSpace.IsFixedSphere.susp
/--
info: 'TopComb.PointedGSpace.IsFixedSphere.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFixedSphere.susp

#check @TopComb.PointedGSpace.HasFixedDegree.susp
/--
info: 'TopComb.PointedGSpace.HasFixedDegree.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasFixedDegree.susp

#check @TopComb.PointedGSpace.redMap_coneIncl_eq_zero
/--
info: 'TopComb.PointedGSpace.redMap_coneIncl_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_coneIncl_eq_zero

#check @TopComb.PointedGSpace.injective_coneBoundary
/--
info: 'TopComb.PointedGSpace.injective_coneBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_coneBoundary

#check @TopComb.PointedGSpace.exists_generator_cone
/--
info: 'TopComb.PointedGSpace.exists_generator_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_generator_cone

#check @TopComb.PointedGSpace.orbitSphere
/--
info: 'TopComb.PointedGSpace.orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitSphere

#check @TopComb.PointedGSpace.hasCellDim_orbitSphere
/--
info: 'TopComb.PointedGSpace.hasCellDim_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasCellDim_orbitSphere

#check @TopComb.PointedGSpace.orbitWedge
/--
info: 'TopComb.PointedGSpace.orbitWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitWedge

#check @TopComb.PointedGSpace.orbitSum
/--
info: 'TopComb.PointedGSpace.orbitSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitSum

#check @TopComb.PointedGSpace.redMap_orbitSum
/--
info: 'TopComb.PointedGSpace.redMap_orbitSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_orbitSum

#check @TopComb.PointedGSpace.burnsideMap
/--
info: 'TopComb.PointedGSpace.burnsideMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.burnsideMap

#check @TopComb.PointedGSpace.redMap_burnsideMap
/--
info: 'TopComb.PointedGSpace.redMap_burnsideMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_burnsideMap

#check @TopComb.PointedGSpace.orbitIncl
/--
info: 'TopComb.PointedGSpace.orbitIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitIncl

#check @TopComb.PointedGSpace.shiftSummand
/--
info: 'TopComb.PointedGSpace.shiftSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.shiftSummand

#check @TopComb.PointedGSpace.shiftMap
/--
info: 'TopComb.PointedGSpace.shiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.shiftMap

#check @TopComb.PointedGSpace.orbitSumSystem
/--
info: 'TopComb.PointedGSpace.orbitSumSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitSumSystem

#check @TopComb.PointedGSpace.isShift_shiftMap
/--
info: 'TopComb.PointedGSpace.isShift_shiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isShift_shiftMap

#check @TopComb.PointedGSpace.exists_degree_cone
/--
info: 'TopComb.PointedGSpace.exists_degree_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_degree_cone

#check @TopComb.PointedGSpace.fixTheory
/--
info: 'TopComb.PointedGSpace.fixTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixTheory

#check @TopComb.PointedGSpace.fixMap
/--
info: 'TopComb.PointedGSpace.fixMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixMap

#check @TopComb.PointedGSpace.contractibleSpace_fixedPair_snd
/--
info: 'TopComb.PointedGSpace.contractibleSpace_fixedPair_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.contractibleSpace_fixedPair_snd

#check @TopComb.PointedGSpace.coeffEquiv
/--
info: 'TopComb.PointedGSpace.coeffEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coeffEquiv

#check @TopComb.PointedGSpace.relHom
/--
info: 'TopComb.PointedGSpace.relHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.relHom

#check @TopComb.PointedGSpace.bijective_relHom
/--
info: 'TopComb.PointedGSpace.bijective_relHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.bijective_relHom

#check @TopComb.PointedGSpace.fixedEquiv
/--
info: 'TopComb.PointedGSpace.fixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedEquiv

#check @TopComb.PointedGSpace.fixedEquiv_map
/--
info: 'TopComb.PointedGSpace.fixedEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedEquiv_map

#check @TopComb.PointedGSpace.subsingleton_red_neg
/--
info: 'TopComb.PointedGSpace.subsingleton_red_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_red_neg

#check @TopComb.PointedGSpace.subsingleton_red_zero
/--
info: 'TopComb.PointedGSpace.subsingleton_red_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_red_zero

#check @TopComb.PointedGSpace.IsFixedSphere
/--
info: 'TopComb.PointedGSpace.IsFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFixedSphere

#check @TopComb.PointedGSpace.homeoHZ
/--
info: 'TopComb.PointedGSpace.homeoHZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.homeoHZ

#check @TopComb.PointedGSpace.subsingleton_HZ_sph
/--
info: 'TopComb.PointedGSpace.subsingleton_HZ_sph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_HZ_sph

#check @TopComb.PointedGSpace.isFixedSphere_of_homeomorph
/--
info: 'TopComb.PointedGSpace.isFixedSphere_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFixedSphere_of_homeomorph

#check @TopComb.PointedGSpace.fixedSphHomeomorph
/--
info: 'TopComb.PointedGSpace.fixedSphHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedSphHomeomorph

#check @TopComb.PointedGSpace.isFixedSphere_repSphere
/--
info: 'TopComb.PointedGSpace.isFixedSphere_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFixedSphere_repSphere

#check @TopComb.PointedGSpace.redMap_sphereSelfMap
/--
info: 'TopComb.PointedGSpace.redMap_sphereSelfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_sphereSelfMap

#check @TopComb.IsCyclicGenerator
/--
info: 'TopComb.IsCyclicGenerator' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCyclicGenerator

#check @TopComb.IsCyclicGenerator.map
/--
info: 'TopComb.IsCyclicGenerator.map' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCyclicGenerator.map

#check @TopComb.IsCyclicGenerator.exists_unit
/--
info: 'TopComb.IsCyclicGenerator.exists_unit' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCyclicGenerator.exists_unit

#check @TopComb.IsCyclicGenerator.smul_eq_smul
/--
info: 'TopComb.IsCyclicGenerator.smul_eq_smul' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCyclicGenerator.smul_eq_smul

#check @TopComb.Sph
/--
info: 'TopComb.Sph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Sph

#check @TopComb.HZ
/--
info: 'TopComb.HZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HZ

#check @TopComb.sphGen
/--
info: 'TopComb.sphGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphGen

#check @TopComb.exists_zsmul_sphGen
/--
info: 'TopComb.exists_zsmul_sphGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_zsmul_sphGen

#check @TopComb.isCyclicGenerator_sphGen
/--
info: 'TopComb.isCyclicGenerator_sphGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclicGenerator_sphGen

#check @TopComb.sphereDegree_eq_of_generator
/--
info: 'TopComb.sphereDegree_eq_of_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_eq_of_generator

#check @TopComb.singularHomologyMap_eq_selfMapDegree_smul
/--
info: 'TopComb.singularHomologyMap_eq_selfMapDegree_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyMap_eq_selfMapDegree_smul

#check @TopComb.HomotopySphere.subsingleton_homotopyGroup_of_homology
/--
info: 'TopComb.HomotopySphere.subsingleton_homotopyGroup_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.subsingleton_homotopyGroup_of_homology

#check @TopComb.HomotopySphere.hasIndex_of_homology
/--
info: 'TopComb.HomotopySphere.hasIndex_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.hasIndex_of_homology

#check @TopComb.HomotopySphere.coneDegree_sphere
/--
info: 'TopComb.HomotopySphere.coneDegree_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.coneDegree_sphere

#check @TopComb.HomotopySphere.associated_coneDegree_of_homology
/--
info: 'TopComb.HomotopySphere.associated_coneDegree_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.associated_coneDegree_of_homology

#check @TopComb.PointedGSpace.fixedComplex
/--
info: 'TopComb.PointedGSpace.fixedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedComplex

#check @TopComb.PointedGSpace.mem_fixedComplex_skeletonLT
/--
info: 'TopComb.PointedGSpace.mem_fixedComplex_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mem_fixedComplex_skeletonLT

#check @TopComb.PointedGSpace.fixedCWComplex
/--
info: 'TopComb.PointedGSpace.fixedCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedCWComplex

#check @TopComb.PointedGSpace.isEmpty_fixedCell
/--
info: 'TopComb.PointedGSpace.isEmpty_fixedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isEmpty_fixedCell

#check @TopComb.PointedGSpace.cwType_fixedPoints
/--
info: 'TopComb.PointedGSpace.cwType_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cwType_fixedPoints

#check @TopComb.PointedGSpace.not_isZero_of_isFixedSphere
/--
info: 'TopComb.PointedGSpace.not_isZero_of_isFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.not_isZero_of_isFixedSphere

#check @TopComb.PointedGSpace.exists_notMem_skeletonLT
/--
info: 'TopComb.PointedGSpace.exists_notMem_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_notMem_skeletonLT

#check @TopComb.PointedGSpace.exists_stabilizer_eq
/--
info: 'TopComb.PointedGSpace.exists_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_stabilizer_eq

#check @TopComb.PointedGSpace.hasExpectedDimension_fixedPoints
/--
info: 'TopComb.PointedGSpace.hasExpectedDimension_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasExpectedDimension_fixedPoints

#check @TopComb.PointedGSpace.ordinary_of_isFixedSphere
/--
info: 'TopComb.PointedGSpace.ordinary_of_isFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ordinary_of_isFixedSphere

#check @TopComb.SeparatedPoints.comap
/--
info: 'TopComb.SeparatedPoints.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.comap

#check @TopComb.AllOrbits
/--
info: 'TopComb.AllOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AllOrbits

#check @TopComb.AllOrbitsRep
/--
info: 'TopComb.AllOrbitsRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AllOrbitsRep

#check @TopComb.continuousConstSMul_allOrbitsRep
/--
info: 'TopComb.continuousConstSMul_allOrbitsRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_allOrbitsRep

#check @TopComb.orbitPoints
/--
info: 'TopComb.orbitPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPoints

#check @TopComb.allOrbitsDim
/--
info: 'TopComb.allOrbitsDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.allOrbitsDim

#check @TopComb.two_le_allOrbitsDim
/--
info: 'TopComb.two_le_allOrbitsDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_allOrbitsDim

#check @TopComb.exists_stabilizer_allOrbitsRep
/--
info: 'TopComb.exists_stabilizer_allOrbitsRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_allOrbitsRep

#check @TopComb.allOrbitsDim_strictAnti
/--
info: 'TopComb.allOrbitsDim_strictAnti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.allOrbitsDim_strictAnti

#check @TopComb.exists_sphereFixedDegree_eq_mark
/--
info: 'TopComb.exists_sphereFixedDegree_eq_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereFixedDegree_eq_mark

#check @TopComb.PointedGSpace.ordinary_susp_susp
/--
info: 'TopComb.PointedGSpace.ordinary_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ordinary_susp_susp

#check @TopComb.PointedGSpace.hasDegrees_of_hasFixedDegree
/--
info: 'TopComb.PointedGSpace.hasDegrees_of_hasFixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasDegrees_of_hasFixedDegree

#check @TopComb.HomotopyRep.exists_hasDegrees_of_isCoprime
/--
info: 'TopComb.HomotopyRep.exists_hasDegrees_of_isCoprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_hasDegrees_of_isCoprime

#check @TopComb.HomotopyRep.degreeInvariant_surjective
/--
info: 'TopComb.HomotopyRep.degreeInvariant_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant_surjective

#check @TopComb.HomotopyRep.degreeInvariant_bijective
/--
info: 'TopComb.HomotopyRep.degreeInvariant_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant_bijective

#check @TopComb.GCellAttachment.sigma
/--
info: 'TopComb.GCellAttachment.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.sigma

#check @TopComb.RelGCWComplex.sigma
/--
info: 'TopComb.RelGCWComplex.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.sigma

#check @TopComb.PointedGSpace.CellDimLE
/--
info: 'TopComb.PointedGSpace.CellDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.CellDimLE

#check @TopComb.PointedGSpace.HasCellDim
/--
info: 'TopComb.PointedGSpace.HasCellDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasCellDim

#check @TopComb.PointedGSpace.sigmaComplex
/--
info: 'TopComb.PointedGSpace.sigmaComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sigmaComplex

#check @TopComb.PointedGSpace.wedgeComplex
/--
info: 'TopComb.PointedGSpace.wedgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeComplex

#check @TopComb.PointedGSpace.HasCellDim.wedge
/--
info: 'TopComb.PointedGSpace.HasCellDim.wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasCellDim.wedge

#check @TopComb.PointedGSpace.stabilizer_conePoint
/--
info: 'TopComb.PointedGSpace.stabilizer_conePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabilizer_conePoint

#check @TopComb.PointedGSpace.cellDimLE_coneComplex
/--
info: 'TopComb.PointedGSpace.cellDimLE_coneComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cellDimLE_coneComplex

#check @TopComb.PointedGSpace.exists_hasCellDim_cone
/--
info: 'TopComb.PointedGSpace.exists_hasCellDim_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_hasCellDim_cone

#check @TopComb.PointedGSpace.hasCellDim_point
/--
info: 'TopComb.PointedGSpace.hasCellDim_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasCellDim_point

#check @TopComb.PointedGSpace.HasCellDim.susp
/--
info: 'TopComb.PointedGSpace.HasCellDim.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasCellDim.susp

#check @TopComb.PointedGSpace.continuousSMul_repSphere
/--
info: 'TopComb.PointedGSpace.continuousSMul_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_repSphere

#check @TopComb.PointedGSpace.hasCellDim_onePoint
/--
info: 'TopComb.PointedGSpace.hasCellDim_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasCellDim_onePoint

#check @TopComb.PointedGSpace.continuousSMul_wedge
/--
info: 'TopComb.PointedGSpace.continuousSMul_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_wedge

#check @TopComb.PointedGSpace.sigmaToWedgePair
/--
info: 'TopComb.PointedGSpace.sigmaToWedgePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sigmaToWedgePair

#check @TopComb.PointedGSpace.bijective_sigmaToWedgePair
/--
info: 'TopComb.PointedGSpace.bijective_sigmaToWedgePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.bijective_sigmaToWedgePair

#check @TopComb.PointedGSpace.eq_sum_wedge
/--
info: 'TopComb.PointedGSpace.eq_sum_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.eq_sum_wedge

#check @TopComb.PointedGSpace.wedge_ext
/--
info: 'TopComb.PointedGSpace.wedge_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedge_ext

#check @TopComb.PointedGSpace.subsingleton_red_wedge
/--
info: 'TopComb.PointedGSpace.subsingleton_red_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_red_wedge

#check @TopComb.PointedGSpace.glue_smul
/--
info: 'TopComb.PointedGSpace.glue_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.glue_smul

#check @TopComb.PointedGSpace.continuous_pinchGlue
/--
info: 'TopComb.PointedGSpace.continuous_pinchGlue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuous_pinchGlue

#check @TopComb.PointedGSpace.pinchSum
/--
info: 'TopComb.PointedGSpace.pinchSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.pinchSum

#check @TopComb.PointedGSpace.pinchSum_comp
/--
info: 'TopComb.PointedGSpace.pinchSum_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.pinchSum_comp

#check @TopComb.PointedGSpace.pinchSum_const
/--
info: 'TopComb.PointedGSpace.pinchSum_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.pinchSum_const

#check @TopComb.PointedGSpace.const_pinchSum
/--
info: 'TopComb.PointedGSpace.const_pinchSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.const_pinchSum

#check @TopComb.PointedGSpace.redMap_pinchSum
/--
info: 'TopComb.PointedGSpace.redMap_pinchSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.redMap_pinchSum
