module

import TopComb.Index.BoxComplexB
import TopComb.Index.LovaszComplex

/-! # Axiom audit of the library: the box complex `B(G)` and the Lovász complex `L(G)`

Prints the principal statements of `TopComb/Index/BoxComplexB.lean` and
`TopComb/Index/LovaszComplex.lean` (Section 5.9 of J. Matoušek, *Using the Borsuk–Ulam Theorem*)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/LovaszComplex.lean`. -/

#check TopComb.Lovasz.boxEquivariantMap
/-- info: 'TopComb.Lovasz.boxEquivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.boxEquivariantMap

#check TopComb.Lovasz.ind_boxComplex_le_of_hom
/-- info: 'TopComb.Lovasz.ind_boxComplex_le_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_boxComplex_le_of_hom

#check TopComb.Lovasz.isEmpty_hom_of_ind_lt
/-- info: 'TopComb.Lovasz.isEmpty_hom_of_ind_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.isEmpty_hom_of_ind_lt

#check TopComb.Lovasz.indexLE_boxComplex_top
/-- info: 'TopComb.Lovasz.indexLE_boxComplex_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.indexLE_boxComplex_top

#check TopComb.Lovasz.succ_ind_boxComplex_top_add_one_le
/-- info: 'TopComb.Lovasz.succ_ind_boxComplex_top_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.succ_ind_boxComplex_top_add_one_le

#check TopComb.Lovasz.succ_ind_boxComplex_add_one_le_chromaticNumber
/-- info: 'TopComb.Lovasz.succ_ind_boxComplex_add_one_le_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.succ_ind_boxComplex_add_one_le_chromaticNumber

#check TopComb.Lovasz.disjoint_left_right
/-- info: 'TopComb.Lovasz.disjoint_left_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.disjoint_left_right

#check TopComb.Lovasz.isFreeAction_lovaszComplex
/-- info: 'TopComb.Lovasz.isFreeAction_lovaszComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.isFreeAction_lovaszComplex

#check TopComb.Lovasz.lovaszBoxMap
/-- info: 'TopComb.Lovasz.lovaszBoxMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.lovaszBoxMap

#check TopComb.Lovasz.ind_lovaszComplex_le
/-- info: 'TopComb.Lovasz.ind_lovaszComplex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_lovaszComplex_le

#check TopComb.Lovasz.exists_deformationRetraction
/-- info: 'TopComb.Lovasz.exists_deformationRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_deformationRetraction

#check TopComb.Lovasz.exists_deformationRetraction_neighborhoodPre
/-- info: 'TopComb.Lovasz.exists_deformationRetraction_neighborhoodPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_deformationRetraction_neighborhoodPre

#check TopComb.Lovasz.nbhdComplexHomeomorph
/-- info: 'TopComb.Lovasz.nbhdComplexHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.nbhdComplexHomeomorph

#check TopComb.Lovasz.map_nbhdComplex
/--
info: 'TopComb.Lovasz.map_nbhdComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.map_nbhdComplex

#check TopComb.Lovasz.exists_deformationRetraction_of_homeomorph
/--
info: 'TopComb.Lovasz.exists_deformationRetraction_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_deformationRetraction_of_homeomorph
