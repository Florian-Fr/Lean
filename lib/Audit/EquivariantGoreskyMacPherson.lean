module

import TopComb.EquivariantGoreskyMacPherson.Overview

/-!
# Axiom audit: the equivariant formula of Goresky and MacPherson

The main declarations of `TopComb.EquivariantGoreskyMacPherson` and the axioms on which they depend.
-/

#check @TopComb.FlatSystem.upperOpen
#check @TopComb.FlatSystem.localPart
#check @TopComb.FlatSystem.normalDet
#check @TopComb.FlatSystem.Symmetry
#check @TopComb.FlatSystem.IsCArrangement
#check @TopComb.IsCArrangement
#check @TopComb.IsInvariantArrangement
#check @TopComb.FlatSystem.Symmetry.Flats
#check @TopComb.FlatSystem.Symmetry.normalSign
#check @TopComb.FlatSystem.Symmetry.intervalRep
#check @TopComb.FlatSystem.Symmetry.intervalCohomologyRep
#check @TopComb.complementRep
#check @TopComb.complementHomologyRep
#check @TopComb.FlatSystem.exists_equiv_pi_localPart
#check @TopComb.FlatSystem.exists_localPart_equiv
#check @TopComb.FlatSystem.exists_gradedPiece
#check @TopComb.FlatSystem.Symmetry.map_codimFiltration_le
#check @TopComb.FlatSystem.restrictHomology_linearHomology
#check @TopComb.FlatSystem.Symmetry.exists_equivariant_pi
#check @TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_homology
#check @TopComb.exists_sum_ind_equiv_homology_arrangementComplement
#check @TopComb.EquivariantGM.upperInterval_homology
#check @TopComb.FlatSystem.IsCArrangement.isLowerModularLattice
#check @TopComb.FlatSystem.IsCArrangement.free_homology
#check @TopComb.FlatSystem.IsCArrangement.bijective_restrictHomology
#check @TopComb.FlatSystem.IsCArrangement.isInternal_cohomology
#check @TopComb.FlatSystem.IsCArrangement.subsingleton_cohomology
#check @TopComb.FlatSystem.IsCArrangement.exists_summandEquiv
#check @TopComb.FlatSystem.Symmetry.map_cohomologyRep
#check @TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv
#check @TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_proper
#check @TopComb.FlatSystem.Symmetry.cohomologyRep_zero
#check @TopComb.exists_sum_ind_equiv_arrangementComplement
#check @TopComb.complementRep_zero
#check @TopComb.complementRep_punctured

/--
info: 'TopComb.FlatSystem.exists_equiv_pi_localPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.exists_equiv_pi_localPart

/--
info: 'TopComb.FlatSystem.exists_localPart_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.exists_localPart_equiv

/--
info: 'TopComb.FlatSystem.exists_gradedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.exists_gradedPiece

/--
info: 'TopComb.FlatSystem.Symmetry.map_codimFiltration_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.map_codimFiltration_le

/--
info: 'TopComb.FlatSystem.restrictHomology_linearHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.restrictHomology_linearHomology

/--
info: 'TopComb.FlatSystem.Symmetry.exists_equivariant_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.exists_equivariant_pi

/--
info: 'TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_homology

/--
info: 'TopComb.exists_sum_ind_equiv_homology_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_ind_equiv_homology_arrangementComplement

/--
info: 'TopComb.EquivariantGM.upperInterval_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantGM.upperInterval_homology

/--
info: 'TopComb.FlatSystem.IsCArrangement.isLowerModularLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.isLowerModularLattice

/--
info: 'TopComb.FlatSystem.IsCArrangement.free_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.free_homology

/--
info: 'TopComb.FlatSystem.IsCArrangement.bijective_restrictHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.bijective_restrictHomology

/--
info: 'TopComb.FlatSystem.IsCArrangement.isInternal_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.isInternal_cohomology

/--
info: 'TopComb.FlatSystem.IsCArrangement.subsingleton_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.subsingleton_cohomology

/--
info: 'TopComb.FlatSystem.IsCArrangement.exists_summandEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.IsCArrangement.exists_summandEquiv

/--
info: 'TopComb.FlatSystem.Symmetry.map_cohomologyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.map_cohomologyRep

/--
info: 'TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv

/--
info: 'TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_proper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_proper

/--
info: 'TopComb.FlatSystem.Symmetry.cohomologyRep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.Symmetry.cohomologyRep_zero

/--
info: 'TopComb.exists_sum_ind_equiv_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_ind_equiv_arrangementComplement

/--
info: 'TopComb.complementRep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementRep_zero

/--
info: 'TopComb.complementRep_punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementRep_punctured
