module

import TopComb.EquivariantHomotopy.IndexedSpectraLie.AdditivityOver
import TopComb.EquivariantHomotopy.IndexedSpectraLie.CofinalSpectra
import TopComb.EquivariantHomotopy.IndexedSpectraLie.RestrictedSpectra
import TopComb.EquivariantHomotopy.IndexedSpectraLie.SpectrumClassesOver
import TopComb.EquivariantHomotopy.IndexedSpectraLie.SphereSpectrumOver
import TopComb.EquivariantHomotopy.IndexedSpectraLie.StableBifunctors
import TopComb.EquivariantHomotopy.IndexedSpectraLie.SuspensionOver
import TopComb.EquivariantHomotopy.IndexedSpectraLie.TheoriesOver

/-! Spectra over a class of representations, in particular over the continuous representations of a
compact Lie group; tom Dieck, *Transformation Groups*, II (6.2)–(6.7), p. 141–146. Each
`#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.PointedGSpace.HoMap.exists_retract_comp_eq
/--
info: 'TopComb.PointedGSpace.HoMap.exists_retract_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.exists_retract_comp_eq

#check @TopComb.StableBifunctor.IsFinitelySupported
/--
info: 'TopComb.StableBifunctor.IsFinitelySupported' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.IsFinitelySupported

#check @TopComb.StableBifunctor.IsFinitelySupported.exists_gradedMap_eq
/--
info: 'TopComb.StableBifunctor.IsFinitelySupported.exists_gradedMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.IsFinitelySupported.exists_gradedMap_eq

#check @TopComb.StableBifunctor.IsFinitelySupported.isAdditive_homology
/--
info: 'TopComb.StableBifunctor.IsFinitelySupported.isAdditive_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.IsFinitelySupported.isAdditive_homology

#check @TopComb.HomotopySpectrum.isFinitelySupported_bifunctorOver
/--
info: 'TopComb.HomotopySpectrum.isFinitelySupported_bifunctorOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.isFinitelySupported_bifunctorOver

#check @TopComb.HomotopySpectrum.isAdditive_homology_over
/--
info: 'TopComb.HomotopySpectrum.isAdditive_homology_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.isAdditive_homology_over

#check @TopComb.IndexedSpectrumOver.exists_cofinal_rep_eq
/--
info: 'TopComb.IndexedSpectrumOver.exists_cofinal_rep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.exists_cofinal_rep_eq

#check @TopComb.IndexedSpectrumOver.exists_cofinal_bond_eq
/--
info: 'TopComb.IndexedSpectrumOver.exists_cofinal_bond_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.exists_cofinal_bond_eq

#check @TopComb.PointedGSpace.guarded
/--
info: 'TopComb.PointedGSpace.guarded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.guarded

#check @TopComb.PointedGSpace.ofGuarded
/--
info: 'TopComb.PointedGSpace.ofGuarded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ofGuarded

#check @TopComb.PointedGSpace.guardedLift
/--
info: 'TopComb.PointedGSpace.guardedLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.guardedLift

#check @TopComb.PointedGSpace.toGuarded
/--
info: 'TopComb.PointedGSpace.toGuarded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.toGuarded

#check @TopComb.PointedGSpace.ofGuarded_comp_guardedLift
/--
info: 'TopComb.PointedGSpace.ofGuarded_comp_guardedLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ofGuarded_comp_guardedLift

#check @TopComb.PointedGSpace.ofGuarded_comp_toGuarded
/--
info: 'TopComb.PointedGSpace.ofGuarded_comp_toGuarded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ofGuarded_comp_toGuarded

#check @TopComb.PointedGSpace.toGuarded_comp_ofGuarded
/--
info: 'TopComb.PointedGSpace.toGuarded_comp_ofGuarded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.toGuarded_comp_ofGuarded

#check @TopComb.PointedGSpace.guarded_homotopic
/--
info: 'TopComb.PointedGSpace.guarded_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.guarded_homotopic

#check @TopComb.IndexedSpectrumOver
/--
info: 'TopComb.IndexedSpectrumOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver

#check @TopComb.IndexedSpectrum.over
/--
info: 'TopComb.IndexedSpectrum.over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.over

#check @TopComb.IndexedSpectrumOver.restrict
/--
info: 'TopComb.IndexedSpectrumOver.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.restrict

#check @TopComb.IndexedSpectrumOver.extend
/--
info: 'TopComb.IndexedSpectrumOver.extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.extend

#check @TopComb.HomotopySpectrum.systemMap
/--
info: 'TopComb.HomotopySpectrum.systemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.systemMap

#check @TopComb.HomotopySpectrum.Hom.smash
/--
info: 'TopComb.HomotopySpectrum.Hom.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.Hom.smash

#check @TopComb.HomotopySpectrum.ClassesOver
/--
info: 'TopComb.HomotopySpectrum.ClassesOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.ClassesOver

#check @TopComb.HomotopySpectrum.repOver
/--
info: 'TopComb.HomotopySpectrum.repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver

#check @TopComb.HomotopySpectrum.repOver_induction
/--
info: 'TopComb.HomotopySpectrum.repOver_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver_induction

#check @TopComb.HomotopySpectrum.repOver_eq_iff
/--
info: 'TopComb.HomotopySpectrum.repOver_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver_eq_iff

#check @TopComb.HomotopySpectrum.repOver_bond
/--
info: 'TopComb.HomotopySpectrum.repOver_bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver_bond

#check @TopComb.HomotopySpectrum.exists_repOver_eq₂
/--
info: 'TopComb.HomotopySpectrum.exists_repOver_eq₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_repOver_eq₂

#check @TopComb.HomotopySpectrum.repOver_add
/--
info: 'TopComb.HomotopySpectrum.repOver_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver_add

#check @TopComb.HomotopySpectrum.repOver_zero
/--
info: 'TopComb.HomotopySpectrum.repOver_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.repOver_zero

#check @TopComb.HomotopySpectrum.exists_bond_eq_zero_of_repOver
/--
info: 'TopComb.HomotopySpectrum.exists_bond_eq_zero_of_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_bond_eq_zero_of_repOver

#check @TopComb.HomotopySpectrum.classesOver_hom_ext
/--
info: 'TopComb.HomotopySpectrum.classesOver_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.classesOver_hom_ext

#check @TopComb.HomotopySpectrum.mapHomOver
/--
info: 'TopComb.HomotopySpectrum.mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver

#check @TopComb.HomotopySpectrum.mapHomOver_repOver
/--
info: 'TopComb.HomotopySpectrum.mapHomOver_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver_repOver

#check @TopComb.HomotopySpectrum.mapHomOver_id
/--
info: 'TopComb.HomotopySpectrum.mapHomOver_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver_id

#check @TopComb.HomotopySpectrum.mapHomOver_mapHomOver
/--
info: 'TopComb.HomotopySpectrum.mapHomOver_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver_mapHomOver

#check @TopComb.HomotopySpectrum.mapHomOver_zero_right
/--
info: 'TopComb.HomotopySpectrum.mapHomOver_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver_zero_right

#check @TopComb.HomotopySpectrum.mapHomOver_zero_left
/--
info: 'TopComb.HomotopySpectrum.mapHomOver_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHomOver_zero_left

#check @TopComb.HomotopySpectrum.changeOver
/--
info: 'TopComb.HomotopySpectrum.changeOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.changeOver

#check @TopComb.HomotopySpectrum.changeOver_repOver
/--
info: 'TopComb.HomotopySpectrum.changeOver_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.changeOver_repOver

#check @TopComb.HomotopySpectrum.changeOver_mapHomOver
/--
info: 'TopComb.HomotopySpectrum.changeOver_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.changeOver_mapHomOver

#check @TopComb.HomotopySpectrum.bijective_changeOver
/--
info: 'TopComb.HomotopySpectrum.bijective_changeOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_changeOver

#check @TopComb.HomotopySpectrum.inclusionOver
/--
info: 'TopComb.HomotopySpectrum.inclusionOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.inclusionOver

#check @TopComb.HomotopySpectrum.inclusionOver_repOver
/--
info: 'TopComb.HomotopySpectrum.inclusionOver_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.inclusionOver_repOver

#check @TopComb.HomotopySpectrum.inclusionOver_mapHomOver
/--
info: 'TopComb.HomotopySpectrum.inclusionOver_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.inclusionOver_mapHomOver

#check @TopComb.HomotopySpectrum.topEquivOver
/--
info: 'TopComb.HomotopySpectrum.topEquivOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.topEquivOver

#check @TopComb.HomotopySpectrum.topEquivOver_repOver
/--
info: 'TopComb.HomotopySpectrum.topEquivOver_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.topEquivOver_repOver

#check @TopComb.HomotopySpectrum.topEquivOver_mapHomOver
/--
info: 'TopComb.HomotopySpectrum.topEquivOver_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.topEquivOver_mapHomOver

#check @TopComb.IndexedSpectrumOver.toHomotopySpectrum
/--
info: 'TopComb.IndexedSpectrumOver.toHomotopySpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.toHomotopySpectrum

#check @TopComb.IndexedSpectrumOver.Classes
/--
info: 'TopComb.IndexedSpectrumOver.Classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.Classes

#check @TopComb.IndexedSpectrumOver.toExtend
/--
info: 'TopComb.IndexedSpectrumOver.toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.toExtend

#check @TopComb.IndexedSpectrumOver.ofExtend
/--
info: 'TopComb.IndexedSpectrumOver.ofExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.ofExtend

#check @TopComb.IndexedSpectrumOver.ofExtend_comp_toExtend
/--
info: 'TopComb.IndexedSpectrumOver.ofExtend_comp_toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.ofExtend_comp_toExtend

#check @TopComb.IndexedSpectrumOver.toExtend_comp_ofExtend
/--
info: 'TopComb.IndexedSpectrumOver.toExtend_comp_ofExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.toExtend_comp_ofExtend

#check @TopComb.IndexedSpectrumOver.str_comp_toExtend
/--
info: 'TopComb.IndexedSpectrumOver.str_comp_toExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.str_comp_toExtend

#check @TopComb.IndexedSpectrumOver.extendClasses
/--
info: 'TopComb.IndexedSpectrumOver.extendClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.extendClasses

#check @TopComb.IndexedSpectrumOver.extendClasses_apply
/--
info: 'TopComb.IndexedSpectrumOver.extendClasses_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.extendClasses_apply

#check @TopComb.IndexedSpectrumOver.bond
/--
info: 'TopComb.IndexedSpectrumOver.bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.bond

#check @TopComb.IndexedSpectrumOver.bond_extendClasses
/--
info: 'TopComb.IndexedSpectrumOver.bond_extendClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.bond_extendClasses

#check @TopComb.IndexedSpectrumOver.rep
/--
info: 'TopComb.IndexedSpectrumOver.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep

#check @TopComb.IndexedSpectrumOver.rep_induction
/--
info: 'TopComb.IndexedSpectrumOver.rep_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_induction

#check @TopComb.IndexedSpectrumOver.rep_bond
/--
info: 'TopComb.IndexedSpectrumOver.rep_bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_bond

#check @TopComb.IndexedSpectrumOver.rep_eq_rep_iff
/--
info: 'TopComb.IndexedSpectrumOver.rep_eq_rep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_eq_rep_iff

#check @TopComb.IndexedSpectrumOver.extendClasses_zero
/--
info: 'TopComb.IndexedSpectrumOver.extendClasses_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.extendClasses_zero

#check @TopComb.IndexedSpectrumOver.rep_zero
/--
info: 'TopComb.IndexedSpectrumOver.rep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_zero

#check @TopComb.IndexedSpectrumOver.rep_eq_zero_iff
/--
info: 'TopComb.IndexedSpectrumOver.rep_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_eq_zero_iff

#check @TopComb.IndexedSpectrumOver.rep_add
/--
info: 'TopComb.IndexedSpectrumOver.rep_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.rep_add

#check @TopComb.IndexedSpectrumOver.exists_rep_eq₂
/--
info: 'TopComb.IndexedSpectrumOver.exists_rep_eq₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.exists_rep_eq₂

#check @TopComb.IndexedSpectrumOver.mapHomOver_rep
/--
info: 'TopComb.IndexedSpectrumOver.mapHomOver_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.mapHomOver_rep

#check @TopComb.IndexedSpectrum.toOver
/--
info: 'TopComb.IndexedSpectrum.toOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.toOver

#check @TopComb.IndexedSpectrum.toOver_app
/--
info: 'TopComb.IndexedSpectrum.toOver_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.toOver_app

#check @TopComb.IndexedSpectrum.overEquiv
/--
info: 'TopComb.IndexedSpectrum.overEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overEquiv

#check @TopComb.IndexedSpectrum.overEquiv_repOver
/--
info: 'TopComb.IndexedSpectrum.overEquiv_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overEquiv_repOver

#check @TopComb.IndexedSpectrum.overEquiv_mapHomOver
/--
info: 'TopComb.IndexedSpectrum.overEquiv_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overEquiv_mapHomOver

#check @TopComb.sphereSpectrumOver
/--
info: 'TopComb.sphereSpectrumOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSpectrumOver

#check @TopComb.sphereSystemHom
/--
info: 'TopComb.sphereSystemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSystemHom

#check @TopComb.sphereClassesOverEquiv
/--
info: 'TopComb.sphereClassesOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesOverEquiv

#check @TopComb.sphereClassesOverEquiv_repOver
/--
info: 'TopComb.sphereClassesOverEquiv_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesOverEquiv_repOver

#check @TopComb.sphereClassesOverEquiv_mapHomOver
/--
info: 'TopComb.sphereClassesOverEquiv_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesOverEquiv_mapHomOver

#check @TopComb.sphere_suspendRep
/--
info: 'TopComb.sphere_suspendRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphere_suspendRep

#check @TopComb.sphereClassesOverEquiv_suspendOver
/--
info: 'TopComb.sphereClassesOverEquiv_suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesOverEquiv_suspendOver

#check @TopComb.sphereGradedClassesOverEquiv
/--
info: 'TopComb.sphereGradedClassesOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedClassesOverEquiv

#check @TopComb.sphereGradedClassesOverEquiv_gradedMap
/--
info: 'TopComb.sphereGradedClassesOverEquiv_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedClassesOverEquiv_gradedMap

#check @TopComb.sphereGradedClassesOverEquiv_suspendRight
/--
info: 'TopComb.sphereGradedClassesOverEquiv_suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedClassesOverEquiv_suspendRight

#check @TopComb.sphereGradedClassesOverEquiv_suspendLeft
/--
info: 'TopComb.sphereGradedClassesOverEquiv_suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedClassesOverEquiv_suspendLeft

#check @TopComb.sphereOverEquiv
/--
info: 'TopComb.sphereOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereOverEquiv

#check @TopComb.sphereOverEquiv_rep
/--
info: 'TopComb.sphereOverEquiv_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereOverEquiv_rep

#check @TopComb.sphereRestrictEquiv
/--
info: 'TopComb.sphereRestrictEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereRestrictEquiv

#check @TopComb.sphereGradedOverEquiv
/--
info: 'TopComb.sphereGradedOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedOverEquiv

#check @TopComb.sphereGradedOverEquiv_sphereRestrictEquiv
/--
info: 'TopComb.sphereGradedOverEquiv_sphereRestrictEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedOverEquiv_sphereRestrictEquiv

#check @TopComb.sphereGradedOverEquiv_gradedMap
/--
info: 'TopComb.sphereGradedOverEquiv_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedOverEquiv_gradedMap

#check @TopComb.sphereGradedOverEquiv_suspendRight
/--
info: 'TopComb.sphereGradedOverEquiv_suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedOverEquiv_suspendRight

#check @TopComb.sphereGradedOverEquiv_suspendLeft
/--
info: 'TopComb.sphereGradedOverEquiv_suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedOverEquiv_suspendLeft

#check @TopComb.sphereHomologyOver
/--
info: 'TopComb.sphereHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereHomologyOver

#check @TopComb.bijective_sphereHomologyOver
/--
info: 'TopComb.bijective_sphereHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sphereHomologyOver

#check @TopComb.StableBifunctor
/--
info: 'TopComb.StableBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor

#check @TopComb.StableBifunctor.coneIncl_comp
/--
info: 'TopComb.StableBifunctor.coneIncl_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.coneIncl_comp

#check @TopComb.StableBifunctor.map_zero_right
/--
info: 'TopComb.StableBifunctor.map_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.map_zero_right

#check @TopComb.StableBifunctor.map_zero_left
/--
info: 'TopComb.StableBifunctor.map_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.map_zero_left

#check @TopComb.StableBifunctor.exact_right_smash
/--
info: 'TopComb.StableBifunctor.exact_right_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.exact_right_smash

#check @TopComb.StableBifunctor.exact_left_smash
/--
info: 'TopComb.StableBifunctor.exact_left_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.exact_left_smash

#check @TopComb.StableBifunctor.Graded
/--
info: 'TopComb.StableBifunctor.Graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Graded

#check @TopComb.StableBifunctor.instAddCommGroupGraded
/--
info: 'TopComb.StableBifunctor.instAddCommGroupGraded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.instAddCommGroupGraded

#check @TopComb.StableBifunctor.gradedMap
/--
info: 'TopComb.StableBifunctor.gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.gradedMap

#check @TopComb.StableBifunctor.gradedMap_id
/--
info: 'TopComb.StableBifunctor.gradedMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.gradedMap_id

#check @TopComb.StableBifunctor.gradedMap_gradedMap
/--
info: 'TopComb.StableBifunctor.gradedMap_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.gradedMap_gradedMap

#check @TopComb.StableBifunctor.mapEquiv
/--
info: 'TopComb.StableBifunctor.mapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.mapEquiv

#check @TopComb.StableBifunctor.congrLeft
/--
info: 'TopComb.StableBifunctor.congrLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.congrLeft

#check @TopComb.StableBifunctor.congrRight
/--
info: 'TopComb.StableBifunctor.congrRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.congrRight

#check @TopComb.StableBifunctor.suspendRight
/--
info: 'TopComb.StableBifunctor.suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.suspendRight

#check @TopComb.StableBifunctor.suspendLeft
/--
info: 'TopComb.StableBifunctor.suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.suspendLeft

#check @TopComb.StableBifunctor.suspendRight_gradedMap
/--
info: 'TopComb.StableBifunctor.suspendRight_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.suspendRight_gradedMap

#check @TopComb.StableBifunctor.suspendLeft_gradedMap
/--
info: 'TopComb.StableBifunctor.suspendLeft_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.suspendLeft_gradedMap

#check @TopComb.StableBifunctor.graded_exact_right
/--
info: 'TopComb.StableBifunctor.graded_exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.graded_exact_right

#check @TopComb.StableBifunctor.graded_exact_left
/--
info: 'TopComb.StableBifunctor.graded_exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.graded_exact_left

#check @TopComb.StableBifunctor.homology
/--
info: 'TopComb.StableBifunctor.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.homology

#check @TopComb.StableBifunctor.gradedCongr
/--
info: 'TopComb.StableBifunctor.gradedCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.gradedCongr

#check @TopComb.StableBifunctor.gradedCongr_gradedMap
/--
info: 'TopComb.StableBifunctor.gradedCongr_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.gradedCongr_gradedMap

#check @TopComb.StableBifunctor.cohomologySuspension
/--
info: 'TopComb.StableBifunctor.cohomologySuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.cohomologySuspension

#check @TopComb.StableBifunctor.cohomology
/--
info: 'TopComb.StableBifunctor.cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.cohomology

#check @TopComb.StableBifunctor.Hom
/--
info: 'TopComb.StableBifunctor.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom

#check @TopComb.StableBifunctor.Hom.graded
/--
info: 'TopComb.StableBifunctor.Hom.graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.graded

#check @TopComb.StableBifunctor.Hom.bijective_graded
/--
info: 'TopComb.StableBifunctor.Hom.bijective_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.bijective_graded

#check @TopComb.StableBifunctor.Hom.graded_gradedMap
/--
info: 'TopComb.StableBifunctor.Hom.graded_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.graded_gradedMap

#check @TopComb.StableBifunctor.Hom.graded_suspendRight
/--
info: 'TopComb.StableBifunctor.Hom.graded_suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.graded_suspendRight

#check @TopComb.StableBifunctor.Hom.graded_suspendLeft
/--
info: 'TopComb.StableBifunctor.Hom.graded_suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.graded_suspendLeft

#check @TopComb.StableBifunctor.Hom.comp
/--
info: 'TopComb.StableBifunctor.Hom.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.comp

#check @TopComb.StableBifunctor.Hom.inverse
/--
info: 'TopComb.StableBifunctor.Hom.inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.inverse

#check @TopComb.StableBifunctor.Hom.inverse_app_app
/--
info: 'TopComb.StableBifunctor.Hom.inverse_app_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.inverse_app_app

#check @TopComb.StableBifunctor.Hom.bijective_inverse
/--
info: 'TopComb.StableBifunctor.Hom.bijective_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.bijective_inverse

#check @TopComb.StableBifunctor.Hom.homology
/--
info: 'TopComb.StableBifunctor.Hom.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableBifunctor.Hom.homology

#check @TopComb.HomotopySpectrum.suspendRep_suspendRep_eq
/--
info: 'TopComb.HomotopySpectrum.suspendRep_suspendRep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendRep_suspendRep_eq

#check @TopComb.HomotopySpectrum.suspendRep_natural
/--
info: 'TopComb.HomotopySpectrum.suspendRep_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendRep_natural

#check @TopComb.HomotopySpectrum.exists_inverse_suspendRep
/--
info: 'TopComb.HomotopySpectrum.exists_inverse_suspendRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_inverse_suspendRep

#check @TopComb.HomotopySpectrum.suspendSystem
/--
info: 'TopComb.HomotopySpectrum.suspendSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendSystem

#check @TopComb.HomotopySpectrum.suspendOver
/--
info: 'TopComb.HomotopySpectrum.suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOver

#check @TopComb.HomotopySpectrum.suspendOver_repOver
/--
info: 'TopComb.HomotopySpectrum.suspendOver_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOver_repOver

#check @TopComb.HomotopySpectrum.suspendOver_mapHomOver
/--
info: 'TopComb.HomotopySpectrum.suspendOver_mapHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOver_mapHomOver

#check @TopComb.HomotopySpectrum.suspendOver_changeOver
/--
info: 'TopComb.HomotopySpectrum.suspendOver_changeOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOver_changeOver

#check @TopComb.HomotopySpectrum.inclusionOver_suspendOver
/--
info: 'TopComb.HomotopySpectrum.inclusionOver_suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.inclusionOver_suspendOver

#check @TopComb.HomotopySpectrum.topEquivOver_suspendOver
/--
info: 'TopComb.HomotopySpectrum.topEquivOver_suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.topEquivOver_suspendOver

#check @TopComb.HomotopySpectrum.suspendOver_suspendOver
/--
info: 'TopComb.HomotopySpectrum.suspendOver_suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOver_suspendOver

#check @TopComb.HomotopySpectrum.bijective_suspendOver_of_complex
/--
info: 'TopComb.HomotopySpectrum.bijective_suspendOver_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_suspendOver_of_complex

#check @TopComb.HomotopySpectrum.bijective_suspendOver
/--
info: 'TopComb.HomotopySpectrum.bijective_suspendOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_suspendOver

#check @TopComb.HomotopySpectrum.bijective_suspendOver_continuous
/--
info: 'TopComb.HomotopySpectrum.bijective_suspendOver_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_suspendOver_continuous

#check @TopComb.IndexedSpectrumOver.suspendOver_rep
/--
info: 'TopComb.IndexedSpectrumOver.suspendOver_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.suspendOver_rep

#check @TopComb.HomotopySpectrum.exact_right_over
/--
info: 'TopComb.HomotopySpectrum.exact_right_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_right_over

#check @TopComb.HomotopySpectrum.exact_left_over
/--
info: 'TopComb.HomotopySpectrum.exact_left_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_left_over

#check @TopComb.HomotopySpectrum.suspendOneOver
/--
info: 'TopComb.HomotopySpectrum.suspendOneOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOneOver

#check @TopComb.HomotopySpectrum.bifunctorOver
/--
info: 'TopComb.HomotopySpectrum.bifunctorOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bifunctorOver

#check @TopComb.HomotopySpectrum.bifunctor
/--
info: 'TopComb.HomotopySpectrum.bifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bifunctor

#check @TopComb.HomotopySpectrum.changeBifunctor
/--
info: 'TopComb.HomotopySpectrum.changeBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.changeBifunctor

#check @TopComb.HomotopySpectrum.inclusionBifunctor
/--
info: 'TopComb.HomotopySpectrum.inclusionBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.inclusionBifunctor

#check @TopComb.HomotopySpectrum.toBifunctor
/--
info: 'TopComb.HomotopySpectrum.toBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.toBifunctor

#check @TopComb.HomotopySpectrum.toBifunctor_repOver
/--
info: 'TopComb.HomotopySpectrum.toBifunctor_repOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.toBifunctor_repOver

#check @TopComb.HomotopySpectrum.bijective_toBifunctor
/--
info: 'TopComb.HomotopySpectrum.bijective_toBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_toBifunctor

#check @TopComb.HomotopySpectrum.bijective_toBifunctor_continuous
/--
info: 'TopComb.HomotopySpectrum.bijective_toBifunctor_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_toBifunctor_continuous

#check @TopComb.HomotopySpectrum.gradedBifunctorEquiv
/--
info: 'TopComb.HomotopySpectrum.gradedBifunctorEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedBifunctorEquiv

#check @TopComb.HomotopySpectrum.gradedBifunctorEquiv_gradedMap
/--
info: 'TopComb.HomotopySpectrum.gradedBifunctorEquiv_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedBifunctorEquiv_gradedMap

#check @TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendRight
/--
info: 'TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendRight

#check @TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendLeft
/--
info: 'TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedBifunctorEquiv_suspendLeft

#check @TopComb.IndexedSpectrumOver.bifunctor
/--
info: 'TopComb.IndexedSpectrumOver.bifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrumOver.bifunctor

#check @TopComb.IndexedSpectrum.overBifunctor
/--
info: 'TopComb.IndexedSpectrum.overBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overBifunctor

#check @TopComb.IndexedSpectrum.bijective_overBifunctor
/--
info: 'TopComb.IndexedSpectrum.bijective_overBifunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.bijective_overBifunctor

#check @TopComb.IndexedSpectrum.overComparison
/--
info: 'TopComb.IndexedSpectrum.overComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overComparison

#check @TopComb.IndexedSpectrum.overComparison_rep
/--
info: 'TopComb.IndexedSpectrum.overComparison_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.overComparison_rep

#check @TopComb.IndexedSpectrum.bijective_overComparison
/--
info: 'TopComb.IndexedSpectrum.bijective_overComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.bijective_overComparison
