module

import TopComb.EquivariantHomotopy.HomotopyRepPicard.BurnsideDegrees
import TopComb.EquivariantHomotopy.HomotopyRepPicard.DegreeInvariant
import TopComb.EquivariantHomotopy.HomotopyRepPicard.Injectivity
import TopComb.EquivariantHomotopy.HomotopyRepPicard.JoinDegrees
import TopComb.EquivariantHomotopy.HomotopyRepPicard.LargeRepresentation
import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearDegrees
import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearSphereComplex
import TopComb.EquivariantHomotopy.HomotopyRepPicard.PicardGroup
import TopComb.EquivariantHomotopy.HomotopyRepPicard.PinchField
import TopComb.EquivariantHomotopy.HomotopyRepPicard.SphereArrangement

#check @TopComb.HomotopyRep.closedFamily_induction
/--
info: 'TopComb.HomotopyRep.closedFamily_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.closedFamily_induction

#check @TopComb.HomotopyRep.mark_mapConjSubgroup
/--
info: 'TopComb.HomotopyRep.mark_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mark_mapConjSubgroup

#check @TopComb.HomotopyRep.selfDegree_mapConjSubgroup
/--
info: 'TopComb.HomotopyRep.selfDegree_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_mapConjSubgroup

#check @TopComb.HomotopyRep.IsStable
/--
info: 'TopComb.HomotopyRep.IsStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsStable

#check @TopComb.HomotopyRep.degreeFunction_modEq
/--
info: 'TopComb.HomotopyRep.degreeFunction_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeFunction_modEq

#check @TopComb.HomotopyRep.IsStable.exists_mark_eq
/--
info: 'TopComb.HomotopyRep.IsStable.exists_mark_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsStable.exists_mark_eq

#check @TopComb.HomotopyRep.IsLarge.isStable
/--
info: 'TopComb.HomotopyRep.IsLarge.isStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsLarge.isStable

#check @TopComb.HomotopyRep.IsStable.join
/--
info: 'TopComb.HomotopyRep.IsStable.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsStable.join

#check @TopComb.HomotopyRep.exists_isStable_repSphere
/--
info: 'TopComb.HomotopyRep.exists_isStable_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_isStable_repSphere

#check @TopComb.HomotopyRep.dvd_mark_of_family
/--
info: 'TopComb.HomotopyRep.dvd_mark_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dvd_mark_of_family

#check @TopComb.HomotopyRep.exists_mark_eq_selfDegree
/--
info: 'TopComb.HomotopyRep.exists_mark_eq_selfDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_mark_eq_selfDegree

#check @TopComb.HomotopyRep.HasDegrees
/--
info: 'TopComb.HomotopyRep.HasDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees

#check @TopComb.HomotopyRep.HasDegrees.of_orientation
/--
info: 'TopComb.HomotopyRep.HasDegrees.of_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees.of_orientation

#check @TopComb.HomotopyRep.HasDegrees.of_coherent
/--
info: 'TopComb.HomotopyRep.HasDegrees.of_coherent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees.of_coherent

#check @TopComb.HomotopyRep.exists_hasDegrees
/--
info: 'TopComb.HomotopyRep.exists_hasDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_hasDegrees

#check @TopComb.HomotopyRep.exists_hasDegrees_isCoprime
/--
info: 'TopComb.HomotopyRep.exists_hasDegrees_isCoprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_hasDegrees_isCoprime

#check @TopComb.HomotopyRep.HasDegrees.comp
/--
info: 'TopComb.HomotopyRep.HasDegrees.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees.comp

#check @TopComb.HomotopyRep.HasDegrees.join
/--
info: 'TopComb.HomotopyRep.HasDegrees.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees.join

#check @TopComb.HomotopyRep.HasDegrees.picardClass_eq
/--
info: 'TopComb.HomotopyRep.HasDegrees.picardClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasDegrees.picardClass_eq

#check @TopComb.HomotopyRep.exists_geometric_join
/--
info: 'TopComb.HomotopyRep.exists_geometric_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_geometric_join

#check @TopComb.HomotopyRep.picardClass_eq
/--
info: 'TopComb.HomotopyRep.picardClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.picardClass_eq

#check @TopComb.HomotopyRep.mk_mem_homotopyTypes
/--
info: 'TopComb.HomotopyRep.mk_mem_homotopyTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mk_mem_homotopyTypes

#check @TopComb.HomotopyRep.repClass
/--
info: 'TopComb.HomotopyRep.repClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.repClass

#check @TopComb.HomotopyRep.dim_repClass
/--
info: 'TopComb.HomotopyRep.dim_repClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dim_repClass

#check @TopComb.HomotopyRep.IsDegreeClass
/--
info: 'TopComb.HomotopyRep.IsDegreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsDegreeClass

#check @TopComb.HomotopyRep.mk_eq_of_sub_of
/--
info: 'TopComb.HomotopyRep.mk_eq_of_sub_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mk_eq_of_sub_of

#check @TopComb.HomotopyRep.exists_eq_repClass_sub
/--
info: 'TopComb.HomotopyRep.exists_eq_repClass_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_eq_repClass_sub

#check @TopComb.HomotopyRep.exists_gHomotopyEquivalent_of_sub_eq
/--
info: 'TopComb.HomotopyRep.exists_gHomotopyEquivalent_of_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_gHomotopyEquivalent_of_sub_eq

#check @TopComb.HomotopyRep.IsDegreeClass.unique
/--
info: 'TopComb.HomotopyRep.IsDegreeClass.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsDegreeClass.unique

#check @TopComb.HomotopyRep.dim_eq_of_mem_ker
/--
info: 'TopComb.HomotopyRep.dim_eq_of_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dim_eq_of_mem_ker

#check @TopComb.HomotopyRep.exists_isDegreeClass
/--
info: 'TopComb.HomotopyRep.exists_isDegreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_isDegreeClass

#check @TopComb.HomotopyRep.exists_repClass_add
/--
info: 'TopComb.HomotopyRep.exists_repClass_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_repClass_add

#check @TopComb.HomotopyRep.IsDegreeClass.add
/--
info: 'TopComb.HomotopyRep.IsDegreeClass.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsDegreeClass.add

#check @TopComb.HomotopyRep.degreeInvariant
/--
info: 'TopComb.HomotopyRep.degreeInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant

#check @TopComb.HomotopyRep.degreeInvariant_eq
/--
info: 'TopComb.HomotopyRep.degreeInvariant_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant_eq

#check @TopComb.HomotopyRep.repClass_sub_mem_ker
/--
info: 'TopComb.HomotopyRep.repClass_sub_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.repClass_sub_mem_ker

#check @TopComb.HomotopyRep.isGHomotopic_of_degreeFunction_eq
/--
info: 'TopComb.HomotopyRep.isGHomotopic_of_degreeFunction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.isGHomotopic_of_degreeFunction_eq

#check @TopComb.HomotopyRep.exists_degreeFunction_eq_of_modEq
/--
info: 'TopComb.HomotopyRep.exists_degreeFunction_eq_of_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_degreeFunction_eq_of_modEq

#check @TopComb.HomotopyRep.gHomotopyEquivalent_of_modEq
/--
info: 'TopComb.HomotopyRep.gHomotopyEquivalent_of_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.gHomotopyEquivalent_of_modEq

#check @TopComb.HomotopyRep.degreeInvariant_injective
/--
info: 'TopComb.HomotopyRep.degreeInvariant_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant_injective

#check @TopComb.ConeCohomology.associated_coneDegree
/--
info: 'TopComb.ConeCohomology.associated_coneDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCohomology.associated_coneDegree

#check @TopComb.HomotopyRep.associated_degreeFunction_coneDegree
/--
info: 'TopComb.HomotopyRep.associated_degreeFunction_coneDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.associated_degreeFunction_coneDegree

#check @TopComb.HomotopyRep.exists_join_map
/--
info: 'TopComb.HomotopyRep.exists_join_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_join_map

#check @TopComb.HomotopyRep.exists_join_selfMap
/--
info: 'TopComb.HomotopyRep.exists_join_selfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_join_selfMap

#check @TopComb.HomotopyRep.permRep
/--
info: 'TopComb.HomotopyRep.permRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.permRep

#check @TopComb.HomotopyRep.permRep_apply
/--
info: 'TopComb.HomotopyRep.permRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.permRep_apply

#check @TopComb.HomotopyRep.permRep_single
/--
info: 'TopComb.HomotopyRep.permRep_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.permRep_single

#check @TopComb.HomotopyRep.single_one_inj
/--
info: 'TopComb.HomotopyRep.single_one_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.single_one_inj

#check @TopComb.HomotopyRep.tripleRep
/--
info: 'TopComb.HomotopyRep.tripleRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.tripleRep

#check @TopComb.HomotopyRep.tripleRep_apply
/--
info: 'TopComb.HomotopyRep.tripleRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.tripleRep_apply

#check @TopComb.HomotopyRep.tripleFixed
/--
info: 'TopComb.HomotopyRep.tripleFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.tripleFixed

#check @TopComb.HomotopyRep.dim_tripleRep
/--
info: 'TopComb.HomotopyRep.dim_tripleRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dim_tripleRep

#check @TopComb.HomotopyRep.IsLarge
/--
info: 'TopComb.HomotopyRep.IsLarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsLarge

#check @TopComb.HomotopyRep.exists_isLarge
/--
info: 'TopComb.HomotopyRep.exists_isLarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_isLarge

#check @TopComb.HomotopyRep.IsLarge.exists_stabilizer
/--
info: 'TopComb.HomotopyRep.IsLarge.exists_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsLarge.exists_stabilizer

#check @TopComb.HomotopyRep.selfDegree
/--
info: 'TopComb.HomotopyRep.selfDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree

#check @TopComb.HomotopyRep.selfDegree_id
/--
info: 'TopComb.HomotopyRep.selfDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_id

#check @TopComb.HomotopyRep.selfDegree_comp
/--
info: 'TopComb.HomotopyRep.selfDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_comp

#check @TopComb.HomotopyRep.degreeFunction_self
/--
info: 'TopComb.HomotopyRep.degreeFunction_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeFunction_self

#check @TopComb.HomotopyRep.fixedRepSphere
/--
info: 'TopComb.HomotopyRep.fixedRepSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.fixedRepSphere

#check @TopComb.HomotopyRep.selfDegree_repSphere
/--
info: 'TopComb.HomotopyRep.selfDegree_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_repSphere

#check @TopComb.PinchData.field_smul
/--
info: 'TopComb.PinchData.field_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field_smul

#check @TopComb.HomotopyRep.fieldMap
/--
info: 'TopComb.HomotopyRep.fieldMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.fieldMap

#check @TopComb.HomotopyRep.selfDegree_fieldMap
/--
info: 'TopComb.HomotopyRep.selfDegree_fieldMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.selfDegree_fieldMap

#check @TopComb.HomotopyRep.exists_selfDegree_eq_mark
/--
info: 'TopComb.HomotopyRep.exists_selfDegree_eq_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_selfDegree_eq_mark

#check @TopComb.CellSystem.exists_cwComplex
/--
info: 'TopComb.CellSystem.exists_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSystem.exists_cwComplex

#check @TopComb.RepSphere.fixedSpace
/--
info: 'TopComb.RepSphere.fixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.fixedSpace

#check @TopComb.RepSphere.dim
/--
info: 'TopComb.RepSphere.dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.dim

#check @TopComb.RepSphere.mem_fixedPoints_iff
/--
info: 'TopComb.RepSphere.mem_fixedPoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.mem_fixedPoints_iff

#check @TopComb.RepSphere.exists_cwComplex
/--
info: 'TopComb.RepSphere.exists_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_cwComplex

#check @TopComb.HomotopyRep.finiteComplex_repSphere
/--
info: 'TopComb.HomotopyRep.finiteComplex_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.finiteComplex_repSphere

#check @TopComb.HomotopyRep.ordinary_repSphere
/--
info: 'TopComb.HomotopyRep.ordinary_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.ordinary_repSphere

#check @TopComb.HomotopyRep.linearTypes_le_finiteHomotopyTypes
/--
info: 'TopComb.HomotopyRep.linearTypes_le_finiteHomotopyTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.linearTypes_le_finiteHomotopyTypes

#check @TopComb.HomotopyRep.weylCard_dvd_weylLcm
/--
info: 'TopComb.HomotopyRep.weylCard_dvd_weylLcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.weylCard_dvd_weylLcm

#check @TopComb.HomotopyRep.weylLcm_mul_mem_range
/--
info: 'TopComb.HomotopyRep.weylLcm_mul_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.weylLcm_mul_mem_range

#check @TopComb.HomotopyRep.weylIdeal
/--
info: 'TopComb.HomotopyRep.weylIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.weylIdeal

#check @TopComb.HomotopyRep.DegreeRing
/--
info: 'TopComb.HomotopyRep.DegreeRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.DegreeRing

#check @TopComb.HomotopyRep.DegreeRing.mk
/--
info: 'TopComb.HomotopyRep.DegreeRing.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.DegreeRing.mk

#check @TopComb.HomotopyRep.burnsideSubring
/--
info: 'TopComb.HomotopyRep.burnsideSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.burnsideSubring

#check @TopComb.HomotopyRep.signUnits
/--
info: 'TopComb.HomotopyRep.signUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.signUnits

#check @TopComb.HomotopyRep.burnsideUnits
/--
info: 'TopComb.HomotopyRep.burnsideUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.burnsideUnits

#check @TopComb.HomotopyRep.PicardGroup
/--
info: 'TopComb.HomotopyRep.PicardGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.PicardGroup

#check @TopComb.HomotopyRep.mem_weylIdeal_iff
/--
info: 'TopComb.HomotopyRep.mem_weylIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mem_weylIdeal_iff

#check @TopComb.HomotopyRep.DegreeRing.mk_surjective
/--
info: 'TopComb.HomotopyRep.DegreeRing.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.DegreeRing.mk_surjective

#check @TopComb.HomotopyRep.mk_eq_mk_iff
/--
info: 'TopComb.HomotopyRep.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mk_eq_mk_iff

#check @TopComb.HomotopyRep.mk_mem_burnsideSubring_iff
/--
info: 'TopComb.HomotopyRep.mk_mem_burnsideSubring_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.mk_mem_burnsideSubring_iff

#check @TopComb.HomotopyRep.nonempty_burnsideQuotientEquiv
/--
info: 'TopComb.HomotopyRep.nonempty_burnsideQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.nonempty_burnsideQuotientEquiv

#check @TopComb.HomotopyRep.isUnit_mk
/--
info: 'TopComb.HomotopyRep.isUnit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.isUnit_mk

#check @TopComb.HomotopyRep.picardClass
/--
info: 'TopComb.HomotopyRep.picardClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.picardClass

#check @TopComb.HomotopyRep.picardClass_surjective
/--
info: 'TopComb.HomotopyRep.picardClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.picardClass_surjective

#check @TopComb.HomotopyRep.picardClass_mul
/--
info: 'TopComb.HomotopyRep.picardClass_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.picardClass_mul

#check @TopComb.HomotopyRep.unit_mem_burnsideUnits
/--
info: 'TopComb.HomotopyRep.unit_mem_burnsideUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.unit_mem_burnsideUnits

#check @TopComb.HomotopyRep.picardClass_eq_iff
/--
info: 'TopComb.HomotopyRep.picardClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.picardClass_eq_iff

#check @TopComb.PinchData
/--
info: 'TopComb.PinchData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData

#check @TopComb.PinchData.exists_scale
/--
info: 'TopComb.PinchData.exists_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.exists_scale

#check @TopComb.PinchData.sgn
/--
info: 'TopComb.PinchData.sgn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.sgn

#check @TopComb.PinchData.proj
/--
info: 'TopComb.PinchData.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.proj

#check @TopComb.PinchData.bump
/--
info: 'TopComb.PinchData.bump' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.bump

#check @TopComb.PinchData.field
/--
info: 'TopComb.PinchData.field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field

#check @TopComb.PinchData.inner_e_e
/--
info: 'TopComb.PinchData.inner_e_e' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.inner_e_e

#check @TopComb.PinchData.inner_proj
/--
info: 'TopComb.PinchData.inner_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.inner_proj

#check @TopComb.PinchData.proj_pt
/--
info: 'TopComb.PinchData.proj_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.proj_pt

#check @TopComb.PinchData.continuous_proj
/--
info: 'TopComb.PinchData.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.continuous_proj

#check @TopComb.PinchData.continuous_bump
/--
info: 'TopComb.PinchData.continuous_bump' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.continuous_bump

#check @TopComb.PinchData.continuous_field
/--
info: 'TopComb.PinchData.continuous_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.continuous_field

#check @TopComb.PinchData.bump_eq_zero
/--
info: 'TopComb.PinchData.bump_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.bump_eq_zero

#check @TopComb.PinchData.field_eq
/--
info: 'TopComb.PinchData.field_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field_eq

#check @TopComb.PinchData.sgn_ne_zero
/--
info: 'TopComb.PinchData.sgn_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.sgn_ne_zero

#check @TopComb.PinchData.eq_zero_of_add
/--
info: 'TopComb.PinchData.eq_zero_of_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.eq_zero_of_add

#check @TopComb.PinchData.field_eq_near
/--
info: 'TopComb.PinchData.field_eq_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field_eq_near

#check @TopComb.PinchData.field_eq_zero_iff
/--
info: 'TopComb.PinchData.field_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field_eq_zero_iff

#check @TopComb.PinchData.field_ne_zero
/--
info: 'TopComb.PinchData.field_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.field_ne_zero

#check @TopComb.PinchData.sphereDegree_eq
/--
info: 'TopComb.PinchData.sphereDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PinchData.sphereDegree_eq

#check @TopComb.SphereArrangement.Separating
/--
info: 'TopComb.SphereArrangement.Separating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.Separating

#check @TopComb.SphereArrangement.pattern
/--
info: 'TopComb.SphereArrangement.pattern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.pattern

#check @TopComb.SphereArrangement.patternSpace
/--
info: 'TopComb.SphereArrangement.patternSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.patternSpace

#check @TopComb.SphereArrangement.mem_patternSpace_self
/--
info: 'TopComb.SphereArrangement.mem_patternSpace_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.mem_patternSpace_self

#check @TopComb.SphereArrangement.Separating.exists_extreme
/--
info: 'TopComb.SphereArrangement.Separating.exists_extreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.Separating.exists_extreme

#check @TopComb.SphereArrangement.exists_characteristicMap
/--
info: 'TopComb.SphereArrangement.exists_characteristicMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.exists_characteristicMap

#check @TopComb.SphereArrangement.Cell
/--
info: 'TopComb.SphereArrangement.Cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.Cell

#check @TopComb.SphereArrangement.cellDim
/--
info: 'TopComb.SphereArrangement.cellDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.cellDim

#check @TopComb.SphereArrangement.exists_cellMap
/--
info: 'TopComb.SphereArrangement.exists_cellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.exists_cellMap

#check @TopComb.SphereArrangement.cellDim_lt
/--
info: 'TopComb.SphereArrangement.cellDim_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.cellDim_lt

#check @TopComb.SphereArrangement.cellSystem
/--
info: 'TopComb.SphereArrangement.cellSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.cellSystem

#check @TopComb.SphereArrangement.mem_openCell_iff
/--
info: 'TopComb.SphereArrangement.mem_openCell_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.mem_openCell_iff

#check @TopComb.SphereArrangement.pattern_smul
/--
info: 'TopComb.SphereArrangement.pattern_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.pattern_smul

#check @TopComb.SphereArrangement.isCellular
/--
info: 'TopComb.SphereArrangement.isCellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereArrangement.isCellular
