module

import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
import TopComb.EquivariantHomotopy.AdmissibleStable.StemRing

/-! Stable equivariant homotopy groups over a class of representations, in particular over the
continuous representations of a compact Lie group: each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check @TopComb.AdmissibleReps.continuous_eq_top
/--
info: 'TopComb.AdmissibleReps.continuous_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.continuous_eq_top

#check @TopComb.AdmissibleReps.continuous_le_comap
/--
info: 'TopComb.AdmissibleReps.continuous_le_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.continuous_le_comap

#check @TopComb.AdditiveSystem.limitTopEquiv
/--
info: 'TopComb.AdditiveSystem.limitTopEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.limitTopEquiv

#check @TopComb.AdditiveSystem.Hom.exact_lim
/--
info: 'TopComb.AdditiveSystem.Hom.exact_lim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.Hom.exact_lim

#check @TopComb.AdditiveSystem.Pairing.lim
/--
info: 'TopComb.AdditiveSystem.Pairing.lim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.Pairing.lim

#check @TopComb.stableMapSystem
/--
info: 'TopComb.stableMapSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableMapSystem

#check @TopComb.stableClassOver_eq_iff
/--
info: 'TopComb.stableClassOver_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClassOver_eq_iff

#check @TopComb.stableClassOver_add
/--
info: 'TopComb.stableClassOver_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClassOver_add

#check @TopComb.StableClassesOver.mapHom
/--
info: 'TopComb.StableClassesOver.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom

#check @TopComb.StableClassesOver.mapHom_comp
/--
info: 'TopComb.StableClassesOver.mapHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_comp

#check @TopComb.StableClassesOver.mapHom_congr
/--
info: 'TopComb.StableClassesOver.mapHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_congr

#check @TopComb.StableClassesOver.topEquiv
/--
info: 'TopComb.StableClassesOver.topEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.topEquiv

#check @TopComb.StableClassesOver.discreteEquiv
/--
info: 'TopComb.StableClassesOver.discreteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.discreteEquiv

#check @TopComb.StableClassesOver.discreteEquiv_mapHom
/--
info: 'TopComb.StableClassesOver.discreteEquiv_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.discreteEquiv_mapHom

#check @TopComb.AdmissibleReps.memReal_continuous
/--
info: 'TopComb.AdmissibleReps.memReal_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.memReal_continuous

#check @TopComb.StableClassesOver.suspendHom_mapHom
/--
info: 'TopComb.StableClassesOver.suspendHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendHom_mapHom

#check @TopComb.StableClassesOver.bijective_suspendHom
/--
info: 'TopComb.StableClassesOver.bijective_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_suspendHom

#check @TopComb.StableClassesOver.suspendEquivContinuous
/--
info: 'TopComb.StableClassesOver.suspendEquivContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendEquivContinuous

#check @TopComb.StableClassesOver.exact_right
/--
info: 'TopComb.StableClassesOver.exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exact_right

#check @TopComb.StableClassesOver.exact_left
/--
info: 'TopComb.StableClassesOver.exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exact_left

#check @TopComb.GradedStableClassesOver.suspendRight
/--
info: 'TopComb.GradedStableClassesOver.suspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.suspendRight

#check @TopComb.GradedStableClassesOver.suspendLeft
/--
info: 'TopComb.GradedStableClassesOver.suspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.suspendLeft

#check @TopComb.GradedStableClassesOver.exact_right
/--
info: 'TopComb.GradedStableClassesOver.exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.exact_right

#check @TopComb.GradedStableClassesOver.exact_left
/--
info: 'TopComb.GradedStableClassesOver.exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.exact_left

#check @TopComb.GradedStableClassesOver.discreteEquiv
/--
info: 'TopComb.GradedStableClassesOver.discreteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.discreteEquiv

#check @TopComb.stableHomologyOver
/--
info: 'TopComb.stableHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomologyOver

#check @TopComb.stableCohomologyOver
/--
info: 'TopComb.stableCohomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomologyOver

#check @TopComb.StableClassesOver.compHom
/--
info: 'TopComb.StableClassesOver.compHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.compHom

#check @TopComb.StableClassesOver.comp_stableClassOver
/--
info: 'TopComb.StableClassesOver.comp_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.comp_stableClassOver

#check @TopComb.StableClassesOver.comp_assoc
/--
info: 'TopComb.StableClassesOver.comp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.comp_assoc

#check @TopComb.StableClassesOver.mapHom_eq_comp
/--
info: 'TopComb.StableClassesOver.mapHom_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_eq_comp

#check @TopComb.StableClassesOver.toStableClasses_comp
/--
info: 'TopComb.StableClassesOver.toStableClasses_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_comp

#check @TopComb.StableClassesOver.suspendHom_comp
/--
info: 'TopComb.StableClassesOver.suspendHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendHom_comp

#check @TopComb.StableClassesOver.instRing
/--
info: 'TopComb.StableClassesOver.instRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.instRing

#check @TopComb.StableClassesOver.inflHom
/--
info: 'TopComb.StableClassesOver.inflHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inflHom

#check @TopComb.StableClassesOver.inflHom_comp
/--
info: 'TopComb.StableClassesOver.inflHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inflHom_comp

#check @TopComb.StableClassesOver.toStableClasses_inflHom
/--
info: 'TopComb.StableClassesOver.toStableClasses_inflHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_inflHom

#check @TopComb.StableClassesOver.changeHom
/--
info: 'TopComb.StableClassesOver.changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom

#check @TopComb.StableClassesOver.changeHom_eq_of_forall
/--
info: 'TopComb.StableClassesOver.changeHom_eq_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom_eq_of_forall

#check @TopComb.StableClassesOver.changeHom_changeHom
/--
info: 'TopComb.StableClassesOver.changeHom_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom_changeHom

#check @TopComb.StableClassesOver.suspendHom_changeHom
/--
info: 'TopComb.StableClassesOver.suspendHom_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendHom_changeHom

#check @TopComb.StableClassesOver.resHom
/--
info: 'TopComb.StableClassesOver.resHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom

#check @TopComb.StableClassesOver.resHom_mapHom
/--
info: 'TopComb.StableClassesOver.resHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_mapHom

#check @TopComb.StableClassesOver.resHom_comp
/--
info: 'TopComb.StableClassesOver.resHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_comp

#check @TopComb.StableClassesOver.resHom_id
/--
info: 'TopComb.StableClassesOver.resHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_id

#check @TopComb.StableClassesOver.resHom_resHom
/--
info: 'TopComb.StableClassesOver.resHom_resHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_resHom

#check @TopComb.StableClassesOver.toStableClasses_resHom
/--
info: 'TopComb.StableClassesOver.toStableClasses_resHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_resHom

#check @TopComb.StableClassesOver.resHomContinuous
/--
info: 'TopComb.StableClassesOver.resHomContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHomContinuous

#check @TopComb.StableClassesOver.resHomSubgroup
/--
info: 'TopComb.StableClassesOver.resHomSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHomSubgroup

#check @TopComb.GradedStableClassesOver.changeHom
/--
info: 'TopComb.GradedStableClassesOver.changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.changeHom

#check @TopComb.GradedStableClassesOver.suspendRight_changeHom
/--
info: 'TopComb.GradedStableClassesOver.suspendRight_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.suspendRight_changeHom

#check @TopComb.GradedStableClassesOver.suspendLeft_changeHom
/--
info: 'TopComb.GradedStableClassesOver.suspendLeft_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.suspendLeft_changeHom

#check @TopComb.ContRep.isIsomorphic_of_dist_lt
/--
info: 'TopComb.ContRep.isIsomorphic_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContRep.isIsomorphic_of_dist_lt

#check @TopComb.AdmissibleReps.countable_continuous
/--
info: 'TopComb.AdmissibleReps.countable_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.countable_continuous

#check @TopComb.AdmissibleReps.countable_continuous_of_chartedSpace
/--
info: 'TopComb.AdmissibleReps.countable_continuous_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.countable_continuous_of_chartedSpace

#check @TopComb.CofinalSequence.nonempty_of_countable
/--
info: 'TopComb.CofinalSequence.nonempty_of_countable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.nonempty_of_countable

#check @TopComb.AdmissibleReps.nonempty_cofinalSequence_of_chartedSpace
/--
info: 'TopComb.AdmissibleReps.nonempty_cofinalSequence_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.nonempty_cofinalSequence_of_chartedSpace

#check @TopComb.ComplexRep.exists_isIsomorphic_prod_of_continuous
/--
info: 'TopComb.ComplexRep.exists_isIsomorphic_prod_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.exists_isIsomorphic_prod_of_continuous

#check @TopComb.StableClassesOver.exists_cofinal_eq
/--
info: 'TopComb.StableClassesOver.exists_cofinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_cofinal_eq

#check @TopComb.StableClassesOver.exists_cofinal_stab_eq
/--
info: 'TopComb.StableClassesOver.exists_cofinal_stab_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_cofinal_stab_eq

#check @TopComb.stemClassOver_eq_iff
/--
info: 'TopComb.stemClassOver_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassOver_eq_iff

#check @TopComb.stemClassOver_comp
/--
info: 'TopComb.stemClassOver_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassOver_comp

#check @TopComb.stemClassOver_smash
/--
info: 'TopComb.stemClassOver_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassOver_smash

#check @TopComb.StableStemOver.instCommRing
/--
info: 'TopComb.StableStemOver.instCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStemOver.instCommRing

#check @TopComb.StableStemOver.discreteRingEquiv
/--
info: 'TopComb.StableStemOver.discreteRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStemOver.discreteRingEquiv

#check @TopComb.StableStemOver.resRingHom
/--
info: 'TopComb.StableStemOver.resRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStemOver.resRingHom

#check @TopComb.StableStemOver.resRingHom_stemClassOver
/--
info: 'TopComb.StableStemOver.resRingHom_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStemOver.resRingHom_stemClassOver
