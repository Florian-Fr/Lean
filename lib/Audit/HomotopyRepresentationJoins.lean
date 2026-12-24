module

import TopComb.HomotopyRepresentations.Orientations.FixedOrientations
import TopComb.HomotopyRepresentations.Orientations.JoinOrientation
import TopComb.HomotopyRepresentations.Orientations.SelfMapCongruences
import TopComb.HomotopyRepresentations.Orientations.SphereJoins
import TopComb.HomotopyRepresentations.TorusJoins.AttachmentChains
import TopComb.HomotopyRepresentations.TorusJoins.CellPushout
import TopComb.HomotopyRepresentations.TorusJoins.ComplexCells
import TopComb.HomotopyRepresentations.TorusJoins.EquivariantCells
import TopComb.HomotopyRepresentations.TorusJoins.FixedSetDimension
import TopComb.HomotopyRepresentations.TorusJoins.JoinSystem
import TopComb.HomotopyRepresentations.TorusJoins.OrbitCells
import TopComb.HomotopyRepresentations.TorusJoins.PushoutInvariance
import TopComb.HomotopyRepresentations.TorusJoins.QuotientDimension
import TopComb.HomotopyRepresentations.TorusJoins.TorusJoin

#check @TopComb.ConeCohomology.hasIndex_fixed_join
/--
info: 'TopComb.ConeCohomology.hasIndex_fixed_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.hasIndex_fixed_join

#check @TopComb.ConeCohomology.ConeOrientation.fixedJoin
/--
info: 'TopComb.ConeCohomology.ConeOrientation.fixedJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.fixedJoin

#check @TopComb.ConeCohomology.coneDegree_fixed_symm
/--
info: 'TopComb.ConeCohomology.coneDegree_fixed_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_fixed_symm

#check @TopComb.ConeCohomology.coneDegree_fixed
/--
info: 'TopComb.ConeCohomology.coneDegree_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_fixed

#check @TopComb.ConeCohomology.coneDegree_fixedJoin
/--
info: 'TopComb.ConeCohomology.coneDegree_fixedJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_fixedJoin

#check @TopComb.ConeCohomology.assocFixed
/--
info: 'TopComb.ConeCohomology.assocFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.assocFixed

#check @TopComb.ConeCohomology.coneDegree_assocFixed
/--
info: 'TopComb.ConeCohomology.coneDegree_assocFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_assocFixed

#check @TopComb.HomotopyRep.FixedOrientation
/--
info: 'TopComb.HomotopyRep.FixedOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.FixedOrientation

#check @TopComb.HomotopyRep.FixedOrientation.join
/--
info: 'TopComb.HomotopyRep.FixedOrientation.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.FixedOrientation.join

#check @TopComb.HomotopyRep.FixedOrientation.pull_join
/--
info: 'TopComb.HomotopyRep.FixedOrientation.pull_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.FixedOrientation.pull_join

#check @TopComb.HomotopyRep.FixedOrientation.coneDegree_join_assoc
/--
info: 'TopComb.HomotopyRep.FixedOrientation.coneDegree_join_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.FixedOrientation.coneDegree_join_assoc

#check @TopComb.HomotopyRep.RepOrientation.all
/--
info: 'TopComb.HomotopyRep.RepOrientation.all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.all

#check @TopComb.HomotopyRep.RepOrientation.coneDegree_all_zero
/--
info: 'TopComb.HomotopyRep.RepOrientation.coneDegree_all_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.coneDegree_all_zero

#check @TopComb.HomotopyRep.RepOrientation.coneDegree_all_inclusion
/--
info: 'TopComb.HomotopyRep.RepOrientation.coneDegree_all_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.coneDegree_all_inclusion

#check @TopComb.HomotopyRep.fixed_index
/--
info: 'TopComb.HomotopyRep.fixed_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.fixed_index

#check @TopComb.HomotopyRep.RepOrientation.joinGen
/--
info: 'TopComb.HomotopyRep.RepOrientation.joinGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.joinGen

#check @TopComb.HomotopyRep.RepOrientation.coneDegree_joinGen
/--
info: 'TopComb.HomotopyRep.RepOrientation.coneDegree_joinGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.coneDegree_joinGen

#check @TopComb.HomotopyRep.RepOrientation.join
/--
info: 'TopComb.HomotopyRep.RepOrientation.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.RepOrientation.join

#check @TopComb.HomotopyRep.degreeFunction_gmap
/--
info: 'TopComb.HomotopyRep.degreeFunction_gmap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeFunction_gmap

#check @TopComb.HomotopyRep.Coherent.join
/--
info: 'TopComb.HomotopyRep.Coherent.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Coherent.join

#check @TopComb.ConeCohomology.USphere
/--
info: 'TopComb.ConeCohomology.USphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.USphere

#check @TopComb.ConeCohomology.hasIndex_uSphere
/--
info: 'TopComb.ConeCohomology.hasIndex_uSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.hasIndex_uSphere

#check @TopComb.ConeCohomology.uSphereJoin
/--
info: 'TopComb.ConeCohomology.uSphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.uSphereJoin

#check @TopComb.ConeCohomology.coneDegree_mul_symm
/--
info: 'TopComb.ConeCohomology.coneDegree_mul_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_mul_symm

#check @TopComb.ConeCohomology.SphereGenerators
/--
info: 'TopComb.ConeCohomology.SphereGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.SphereGenerators

#check @TopComb.ConeCohomology.nonempty_sphereGenerators
/--
info: 'TopComb.ConeCohomology.nonempty_sphereGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.nonempty_sphereGenerators

#check @TopComb.ConeCohomology.chart
/--
info: 'TopComb.ConeCohomology.chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.chart

#check @TopComb.ConeCohomology.joinChart
/--
info: 'TopComb.ConeCohomology.joinChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.joinChart

#check @TopComb.ConeCohomology.ConeOrientation.unitSMul
/--
info: 'TopComb.ConeCohomology.ConeOrientation.unitSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.unitSMul

#check @TopComb.ConeCohomology.coneDegree_unitSMul
/--
info: 'TopComb.ConeCohomology.coneDegree_unitSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_unitSMul

#check @TopComb.ConeCohomology.ConeOrientation.join
/--
info: 'TopComb.ConeCohomology.ConeOrientation.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.join

#check @TopComb.ConeCohomology.degree_uSphereJoin_conj
/--
info: 'TopComb.ConeCohomology.degree_uSphereJoin_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.degree_uSphereJoin_conj

#check @TopComb.ConeCohomology.coneDegree_pullEquiv
/--
info: 'TopComb.ConeCohomology.coneDegree_pullEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_pullEquiv

#check @TopComb.ConeCohomology.homotopic_comp_invFun
/--
info: 'TopComb.ConeCohomology.homotopic_comp_invFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.homotopic_comp_invFun

#check @TopComb.ConeCohomology.joinChart_homotopic
/--
info: 'TopComb.ConeCohomology.joinChart_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.joinChart_homotopic

#check @TopComb.ConeCohomology.coneDegree_join_uSphere
/--
info: 'TopComb.ConeCohomology.coneDegree_join_uSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_join_uSphere

#check @TopComb.ConeCohomology.coneDegree_join
/--
info: 'TopComb.ConeCohomology.coneDegree_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_join

#check @TopComb.ConeCohomology.coneDegree_uSphereJoin
/--
info: 'TopComb.ConeCohomology.coneDegree_uSphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_uSphereJoin

#check @TopComb.ConeCohomology.ConeOrientation.eq_of_coneDegree
/--
info: 'TopComb.ConeCohomology.ConeOrientation.eq_of_coneDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.eq_of_coneDegree

#check @TopComb.ConeCohomology.ConeOrientation.join_unique
/--
info: 'TopComb.ConeCohomology.ConeOrientation.join_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.join_unique

#check @TopComb.ConeCohomology.ConeOrientation.cast
/--
info: 'TopComb.ConeCohomology.ConeOrientation.cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.ConeOrientation.cast

#check @TopComb.ConeCohomology.coneDegree_cast
/--
info: 'TopComb.ConeCohomology.coneDegree_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_cast

#check @TopComb.ConeCohomology.coneDegree_castModel
/--
info: 'TopComb.ConeCohomology.coneDegree_castModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_castModel

#check @TopComb.ConeCohomology.coneDegree_assoc
/--
info: 'TopComb.ConeCohomology.coneDegree_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.coneDegree_assoc

#check @TopComb.HomotopyRep.selfMapCoeff
/--
info: 'TopComb.HomotopyRep.selfMapCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfMapCoeff

#check @TopComb.HomotopyRep.lt_of_selfMapCoeff_ne_zero
/--
info: 'TopComb.HomotopyRep.lt_of_selfMapCoeff_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lt_of_selfMapCoeff_ne_zero

#check @TopComb.HomotopyRep.exists_mapConjSubgroup_out
/--
info: 'TopComb.HomotopyRep.exists_mapConjSubgroup_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_mapConjSubgroup_out

#check @TopComb.HomotopyRep.selfDegree_out
/--
info: 'TopComb.HomotopyRep.selfDegree_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_out

#check @TopComb.HomotopyRep.selfDegree_modEq
/--
info: 'TopComb.HomotopyRep.selfDegree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_modEq

#check @TopComb.HomotopyRep.exists_selfDegree_modEq
/--
info: 'TopComb.HomotopyRep.exists_selfDegree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_selfDegree_modEq

#check @TopComb.HomotopyRep.selfDegree_modEq_one
/--
info: 'TopComb.HomotopyRep.selfDegree_modEq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_modEq_one

#check @TopComb.HomotopySphere.homotopic_of_mul_nonneg
/--
info: 'TopComb.HomotopySphere.homotopic_of_mul_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.homotopic_of_mul_nonneg

#check @TopComb.HomotopySphere.castModel
/--
info: 'TopComb.HomotopySphere.castModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.castModel

#check @TopComb.HomotopySphere.castModel_apply
/--
info: 'TopComb.HomotopySphere.castModel_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.castModel_apply

#check @TopComb.HomotopySphere.appendIsometry
/--
info: 'TopComb.HomotopySphere.appendIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.appendIsometry

#check @TopComb.HomotopySphere.modelJoin
/--
info: 'TopComb.HomotopySphere.modelJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin

#check @TopComb.HomotopySphere.modelJoin_eq
/--
info: 'TopComb.HomotopySphere.modelJoin_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_eq

#check @TopComb.HomotopySphere.modelJoin_castAdd
/--
info: 'TopComb.HomotopySphere.modelJoin_castAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_castAdd

#check @TopComb.HomotopySphere.modelJoin_castAdd_eq_zero
/--
info: 'TopComb.HomotopySphere.modelJoin_castAdd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_castAdd_eq_zero

#check @TopComb.HomotopySphere.modelJoin_natAdd
/--
info: 'TopComb.HomotopySphere.modelJoin_natAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_natAdd

#check @TopComb.HomotopySphere.modelJoin_natAdd_eq_zero
/--
info: 'TopComb.HomotopySphere.modelJoin_natAdd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_natAdd_eq_zero

#check @TopComb.HomotopySphere.modelJoin_assoc
/--
info: 'TopComb.HomotopySphere.modelJoin_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.modelJoin_assoc

#check @TopComb.GCellAttachment.image
/--
info: 'TopComb.GCellAttachment.image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.image

#check @TopComb.RelGCWComplex.image
/--
info: 'TopComb.RelGCWComplex.image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.image

#check @TopComb.GCWComplex.HasCell
/--
info: 'TopComb.GCWComplex.HasCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.HasCell

#check @TopComb.GSpaceCat.exists_complex_of_attachment
/--
info: 'TopComb.GSpaceCat.exists_complex_of_attachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_complex_of_attachment

#check @TopComb.GCellSystem.isClosed_skel
/--
info: 'TopComb.GCellSystem.isClosed_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.isClosed_skel

#check @TopComb.GCellSystem.smul_mem_skel
/--
info: 'TopComb.GCellSystem.smul_mem_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.smul_mem_skel

#check @TopComb.GCellSystem.exists_gcwComplex
/--
info: 'TopComb.GCellSystem.exists_gcwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_gcwComplex

#check @TopComb.CellBoundary.instMulAction
/--
info: 'TopComb.CellBoundary.instMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellBoundary.instMulAction

#check @TopComb.CellBoundary.instContinuousSMul
/--
info: 'TopComb.CellBoundary.instContinuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellBoundary.instContinuousSMul

#check @TopComb.GSpaceCat.cells
/--
info: 'TopComb.GSpaceCat.cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.cells

#check @TopComb.GSpaceCat.cellSpheres
/--
info: 'TopComb.GSpaceCat.cellSpheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.cellSpheres

#check @TopComb.GSpaceCat.cellIncl
/--
info: 'TopComb.GSpaceCat.cellIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.cellIncl

#check @TopComb.GSpaceCat.cells_induction
/--
info: 'TopComb.GSpaceCat.cells_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.cells_induction

#check @TopComb.GSpaceCat.cellSpheres_induction
/--
info: 'TopComb.GSpaceCat.cellSpheres_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.cellSpheres_induction

#check @TopComb.GSpaceCat.exists_cellsMap
/--
info: 'TopComb.GSpaceCat.exists_cellsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_cellsMap

#check @TopComb.GSpaceCat.isGCofibration_cellIncl
/--
info: 'TopComb.GSpaceCat.isGCofibration_cellIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGCofibration_cellIncl

#check @TopComb.GSpaceCat.exists_isPushout_of_attachment
/--
info: 'TopComb.GSpaceCat.exists_isPushout_of_attachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_isPushout_of_attachment

#check @TopComb.GSpaceCat.exists_sphere_complex
/--
info: 'TopComb.GSpaceCat.exists_sphere_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_sphere_complex

#check @TopComb.GSpaceCat.exists_cellular_attachingMap
/--
info: 'TopComb.GSpaceCat.exists_cellular_attachingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_cellular_attachingMap

#check @TopComb.GCWComplex.exists_openCell
/--
info: 'TopComb.GCWComplex.exists_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.exists_openCell

#check @TopComb.GCWComplex.isClosed_of_subsingleton
/--
info: 'TopComb.GCWComplex.isClosed_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.isClosed_of_subsingleton

#check @TopComb.GCWComplex.finite_cells_of_isCompact
/--
info: 'TopComb.GCWComplex.finite_cells_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.finite_cells_of_isCompact

#check @TopComb.GCellSystem.ofComplex
/--
info: 'TopComb.GCellSystem.ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.ofComplex

#check @TopComb.GCellSystem.CompactFinite
/--
info: 'TopComb.GCellSystem.CompactFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.CompactFinite

#check @TopComb.GCellSystem.compactFinite_ofComplex
/--
info: 'TopComb.GCellSystem.compactFinite_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.compactFinite_ofComplex

#check @TopComb.GCellSystem.weakHomeomorph
/--
info: 'TopComb.GCellSystem.weakHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.weakHomeomorph

#check @TopComb.GCellSystem
/--
info: 'TopComb.GCellSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem

#check @TopComb.GCellSystem.cellMap
/--
info: 'TopComb.GCellSystem.cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.cellMap

#check @TopComb.GCellSystem.closedCell
/--
info: 'TopComb.GCellSystem.closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.closedCell

#check @TopComb.GCellSystem.openCell
/--
info: 'TopComb.GCellSystem.openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.openCell

#check @TopComb.GCellSystem.openCell_subset_closedCell
/--
info: 'TopComb.GCellSystem.openCell_subset_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.openCell_subset_closedCell

#check @TopComb.GCellSystem.smul_mem_closedCell
/--
info: 'TopComb.GCellSystem.smul_mem_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.smul_mem_closedCell

#check @TopComb.GCellSystem.disjoint_openCell
/--
info: 'TopComb.GCellSystem.disjoint_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.disjoint_openCell

#check @TopComb.GCellSystem.exists_openCell
/--
info: 'TopComb.GCellSystem.exists_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_openCell

#check @TopComb.GCellSystem.boundary_notMem
/--
info: 'TopComb.GCellSystem.boundary_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.boundary_notMem

#check @TopComb.GCellSystem.exists_mem_openCell
/--
info: 'TopComb.GCellSystem.exists_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_mem_openCell

#check @TopComb.GCellSystem.Weak
/--
info: 'TopComb.GCellSystem.Weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.Weak

#check @TopComb.GCellSystem.wmap
/--
info: 'TopComb.GCellSystem.wmap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.wmap

#check @TopComb.GCellSystem.continuous_of_cellMap
/--
info: 'TopComb.GCellSystem.continuous_of_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_of_cellMap

#check @TopComb.GCellSystem.isClosed_iff
/--
info: 'TopComb.GCellSystem.isClosed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.isClosed_iff

#check @TopComb.GCellSystem.continuous_prod_of_cellMap
/--
info: 'TopComb.GCellSystem.continuous_prod_of_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_prod_of_cellMap

#check @TopComb.GCellSystem.continuous_cellMap
/--
info: 'TopComb.GCellSystem.continuous_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_cellMap

#check @TopComb.GCellSystem.forget
/--
info: 'TopComb.GCellSystem.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.forget

#check @TopComb.GCellSystem.isCompact_closedCell
/--
info: 'TopComb.GCellSystem.isCompact_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.isCompact_closedCell

#check @TopComb.GCellSystem.continuous_of_finite
/--
info: 'TopComb.GCellSystem.continuous_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_of_finite

#check @TopComb.GCellSystem.skel
/--
info: 'TopComb.GCellSystem.skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.skel

#check @TopComb.GCellSystem.closedCell_subset_skel
/--
info: 'TopComb.GCellSystem.closedCell_subset_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.closedCell_subset_skel

#check @TopComb.GCellSystem.isClosed_of_subset_skel
/--
info: 'TopComb.GCellSystem.isClosed_of_subset_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.isClosed_of_subset_skel

#check @TopComb.GCellSystem.castDisk
/--
info: 'TopComb.GCellSystem.castDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.castDisk

#check @TopComb.GCellSystem.norm_castDisk
/--
info: 'TopComb.GCellSystem.norm_castDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.norm_castDisk

#check @TopComb.GCellSystem.exists_castDisk
/--
info: 'TopComb.GCellSystem.exists_castDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_castDisk

#check @TopComb.GCellSystem.attachment
/--
info: 'TopComb.GCellSystem.attachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.attachment

#check @TopComb.GCellSystem.gcwComplex
/--
info: 'TopComb.GCellSystem.gcwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.gcwComplex

#check @TopComb.TorusRep.hasCoveringDimLT_quotient_ball_iff
/--
info: 'TopComb.TorusRep.hasCoveringDimLT_quotient_ball_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLT_quotient_ball_iff

#check @TopComb.TorusRep.exists_isClosedEmbedding_cellPart
/--
info: 'TopComb.TorusRep.exists_isClosedEmbedding_cellPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_isClosedEmbedding_cellPart

#check @TopComb.TorusRep.stabilizer_smul_charMap
/--
info: 'TopComb.TorusRep.stabilizer_smul_charMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.stabilizer_smul_charMap

#check @TopComb.TorusRep.hasCell_iff
/--
info: 'TopComb.TorusRep.hasCell_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCell_iff

#check @TopComb.TorusRep.hasCoveringDimLE_of_subset_skeletonLT
/--
info: 'TopComb.TorusRep.hasCoveringDimLE_of_subset_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLE_of_subset_skeletonLT

#check @TopComb.TorusRep.hasCoveringDimLT_fixedPoints_iff
/--
info: 'TopComb.TorusRep.hasCoveringDimLT_fixedPoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasCoveringDimLT_fixedPoints_iff

#check @TopComb.GCellSystem.JoinCell
/--
info: 'TopComb.GCellSystem.JoinCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.JoinCell

#check @TopComb.GCellSystem.joinDim
/--
info: 'TopComb.GCellSystem.joinDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.joinDim

#check @TopComb.GCellSystem.orbDim
/--
info: 'TopComb.GCellSystem.orbDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.orbDim

#check @TopComb.GCellSystem.crdL
/--
info: 'TopComb.GCellSystem.crdL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.crdL

#check @TopComb.GCellSystem.crdR
/--
info: 'TopComb.GCellSystem.crdR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.crdR

#check @TopComb.GCellSystem.crdW
/--
info: 'TopComb.GCellSystem.crdW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.crdW

#check @TopComb.GCellSystem.crdO
/--
info: 'TopComb.GCellSystem.crdO' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.crdO

#check @TopComb.GCellSystem.continuous_crdL
/--
info: 'TopComb.GCellSystem.continuous_crdL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_crdL

#check @TopComb.GCellSystem.continuous_crdR
/--
info: 'TopComb.GCellSystem.continuous_crdR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_crdR

#check @TopComb.GCellSystem.continuous_crdW
/--
info: 'TopComb.GCellSystem.continuous_crdW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_crdW

#check @TopComb.GCellSystem.continuous_crdO
/--
info: 'TopComb.GCellSystem.continuous_crdO' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.continuous_crdO

#check @TopComb.GCellSystem.exists_crd
/--
info: 'TopComb.GCellSystem.exists_crd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_crd

#check @TopComb.GCellSystem.crd_ext
/--
info: 'TopComb.GCellSystem.crd_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.crd_ext

#check @TopComb.GCellSystem.norm_lt_one_iff_crd
/--
info: 'TopComb.GCellSystem.norm_lt_one_iff_crd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.norm_lt_one_iff_crd

#check @TopComb.GCellSystem.smul_mk'
/--
info: 'TopComb.GCellSystem.smul_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.smul_mk'

#check @TopComb.GCellSystem.joinMap
/--
info: 'TopComb.GCellSystem.joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.joinMap

#check @TopComb.GCellSystem.exists_joinMap
/--
info: 'TopComb.GCellSystem.exists_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_joinMap

#check @TopComb.GCellSystem.joinMap_cell
/--
info: 'TopComb.GCellSystem.joinMap_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.joinMap_cell

#check @TopComb.GCellSystem.joinMap_orbit
/--
info: 'TopComb.GCellSystem.joinMap_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.joinMap_orbit

#check @TopComb.GCellSystem.joinMap_injective
/--
info: 'TopComb.GCellSystem.joinMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.joinMap_injective

#check @TopComb.GCellSystem.join
/--
info: 'TopComb.GCellSystem.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.join

#check @TopComb.GCellSystem.mem_closedCell_join
/--
info: 'TopComb.GCellSystem.mem_closedCell_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.mem_closedCell_join

#check @TopComb.GCellSystem.exists_finite_join
/--
info: 'TopComb.GCellSystem.exists_finite_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_finite_join

#check @TopComb.GCellSystem.exists_compact_coords
/--
info: 'TopComb.GCellSystem.exists_compact_coords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.exists_compact_coords

#check @TopComb.GCellSystem.gHomotopyEquivalent_weak
/--
info: 'TopComb.GCellSystem.gHomotopyEquivalent_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.gHomotopyEquivalent_weak

#check @TopComb.LiftedOrbitCells
/--
info: 'TopComb.LiftedOrbitCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftedOrbitCells

#check @TopComb.TorusCells.extend
/--
info: 'TopComb.TorusCells.extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.extend

#check @TopComb.TorusCells.abs_extend_le
/--
info: 'TopComb.TorusCells.abs_extend_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.abs_extend_le

#check @TopComb.TorusCells.abs_extend_lt_iff
/--
info: 'TopComb.TorusCells.abs_extend_lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.abs_extend_lt_iff

#check @TopComb.TorusCells.extend_injective
/--
info: 'TopComb.TorusCells.extend_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.extend_injective

#check @TopComb.TorusCells.exists_face
/--
info: 'TopComb.TorusCells.exists_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.exists_face

#check @TopComb.TorusCells.turn
/--
info: 'TopComb.TorusCells.turn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.turn

#check @TopComb.TorusCells.turn_of_abs_eq
/--
info: 'TopComb.TorusCells.turn_of_abs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.turn_of_abs_eq

#check @TopComb.TorusCells.turn_injOn
/--
info: 'TopComb.TorusCells.turn_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.turn_injOn

#check @TopComb.TorusCells.exists_turn
/--
info: 'TopComb.TorusCells.exists_turn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.exists_turn

#check @TopComb.TorusCells.half
/--
info: 'TopComb.TorusCells.half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusCells.half

#check @TopComb.exists_lift_quotient_path
/--
info: 'TopComb.exists_lift_quotient_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_quotient_path

#check @TopComb.isLocallyEuclideanAt_circle_pi
/--
info: 'TopComb.isLocallyEuclideanAt_circle_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_circle_pi

#check @TopComb.exists_liftedOrbitCells
/--
info: 'TopComb.exists_liftedOrbitCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_liftedOrbitCells

#check @TopComb.GSpaceCat.IsGHomotopyEquiv.comp
/--
info: 'TopComb.GSpaceCat.IsGHomotopyEquiv.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.IsGHomotopyEquiv.comp

#check @TopComb.GSpaceCat.IsGHomotopyEquiv.congr
/--
info: 'TopComb.GSpaceCat.IsGHomotopyEquiv.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.IsGHomotopyEquiv.congr

#check @TopComb.GSpaceCat.IsGHomotopyEquiv.exists_symm
/--
info: 'TopComb.GSpaceCat.IsGHomotopyEquiv.exists_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.IsGHomotopyEquiv.exists_symm

#check @TopComb.GSpaceCat.IsGHomotopyEquiv.of_comp_of_comp
/--
info: 'TopComb.GSpaceCat.IsGHomotopyEquiv.of_comp_of_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.IsGHomotopyEquiv.of_comp_of_comp

#check @TopComb.GSpaceCat.exists_cylPath
/--
info: 'TopComb.GSpaceCat.exists_cylPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_cylPath

#check @TopComb.GSpaceCat.doubleCylinder_smul_eq
/--
info: 'TopComb.GSpaceCat.doubleCylinder_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.doubleCylinder_smul_eq

#check @TopComb.GSpaceCat.exists_cylShift
/--
info: 'TopComb.GSpaceCat.exists_cylShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_cylShift

#check @TopComb.GSpaceCat.gHomotopic_of_cylPath
/--
info: 'TopComb.GSpaceCat.gHomotopic_of_cylPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.gHomotopic_of_cylPath

#check @TopComb.GSpaceCat.isGHomotopyEquiv_cylShift
/--
info: 'TopComb.GSpaceCat.isGHomotopyEquiv_cylShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGHomotopyEquiv_cylShift

#check @TopComb.GSpaceCat.exists_cylPush
/--
info: 'TopComb.GSpaceCat.exists_cylPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_cylPush

#check @TopComb.GSpaceCat.isGHomotopyEquiv_cylPush_self
/--
info: 'TopComb.GSpaceCat.isGHomotopyEquiv_cylPush_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGHomotopyEquiv_cylPush_self

#check @TopComb.GSpaceCat.exists_doubleCylinder_equiv
/--
info: 'TopComb.GSpaceCat.exists_doubleCylinder_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_doubleCylinder_equiv

#check @TopComb.GSpaceCat.exists_pushout_equiv
/--
info: 'TopComb.GSpaceCat.exists_pushout_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.exists_pushout_equiv

#check @TopComb.TorusRep.quotDim
/--
info: 'TopComb.TorusRep.quotDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.quotDim

#check @TopComb.TorusRep.quotDim_spec
/--
info: 'TopComb.TorusRep.quotDim_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.quotDim_spec

#check @TopComb.TorusRep.quotDim_antitone
/--
info: 'TopComb.TorusRep.quotDim_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.quotDim_antitone

#check @TopComb.TorusRep.isClosed_sup
/--
info: 'TopComb.TorusRep.isClosed_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_sup

#check @TopComb.TorusRep.quotDim_inf_add_sup
/--
info: 'TopComb.TorusRep.quotDim_inf_add_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.quotDim_inf_add_sup

#check @TopComb.TorusRep.exists_orbitCells
/--
info: 'TopComb.TorusRep.exists_orbitCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_orbitCells

#check @TopComb.TorusRep.exists_stabilizer
/--
info: 'TopComb.TorusRep.exists_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_stabilizer

#check @TopComb.TorusRep.ordinary_antitone
/--
info: 'TopComb.TorusRep.ordinary_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ordinary_antitone

#check @TopComb.TorusRep.ordinary_lt_of_not_le
/--
info: 'TopComb.TorusRep.ordinary_lt_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ordinary_lt_of_not_le

#check @TopComb.TorusRep.strict_join
/--
info: 'TopComb.TorusRep.strict_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.strict_join

#check @TopComb.TorusRep.CellDim
/--
info: 'TopComb.TorusRep.CellDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.CellDim

#check @TopComb.TorusRep.hasExpectedDimension_iff_cellDim
/--
info: 'TopComb.TorusRep.hasExpectedDimension_iff_cellDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasExpectedDimension_iff_cellDim

#check @TopComb.GCellSystem.stabilizer_eq
/--
info: 'TopComb.GCellSystem.stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.stabilizer_eq

#check @TopComb.HomotopyRep.Generalized.exists_join_torus
/--
info: 'TopComb.HomotopyRep.Generalized.exists_join_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Generalized.exists_join_torus

#check @TopComb.TorusRep.mem_generatedTypes_iff
/--
info: 'TopComb.TorusRep.mem_generatedTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_generatedTypes_iff

#check @TopComb.TorusRep.mem_finiteRepTypes_iff
/--
info: 'TopComb.TorusRep.mem_finiteRepTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_finiteRepTypes_iff

#check @TopComb.TorusRep.mem_repTypes_iff
/--
info: 'TopComb.TorusRep.mem_repTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_repTypes_iff

#check @TopComb.TorusRep.mem_generalizedRepTypes_iff
/--
info: 'TopComb.TorusRep.mem_generalizedRepTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_generalizedRepTypes_iff
