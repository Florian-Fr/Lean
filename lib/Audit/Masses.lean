module

import TopComb.MassPartition.Masses

/-! # Axiom audit of the library: equipartitions of masses by `k` hyperplanes

Prints the principal statements of `TopComb/MassPartition/Masses.lean` (the number `Δ(j, k)`) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Masses.lean`.
The file imports only the module of the results it checks, not the root `TopComb`. -/

#check TopComb.MassPartition.isMass_of_absolutelyContinuous
/-- info: 'TopComb.MassPartition.isMass_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isMass_of_absolutelyContinuous

#check TopComb.MassPartition.sphereNormal_eq_hypNormal
/-- info: 'TopComb.MassPartition.sphereNormal_eq_hypNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sphereNormal_eq_hypNormal

#check TopComb.MassPartition.upperHalf_sphere_eq
/-- info: 'TopComb.MassPartition.upperHalf_sphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.upperHalf_sphere_eq

#check TopComb.MassPartition.isMass_iff_nullHyperplanes
/-- info: 'TopComb.MassPartition.isMass_iff_nullHyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isMass_iff_nullHyperplanes

#check TopComb.MassPartition.exists_orthant_eq_of_equipartPropK
/-- info: 'TopComb.MassPartition.exists_orthant_eq_of_equipartPropK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_orthant_eq_of_equipartPropK

#check TopComb.MassPartition.massEquipartPropK_iff_equipartPropK
/-- info: 'TopComb.MassPartition.massEquipartPropK_iff_equipartPropK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_iff_equipartPropK

#check TopComb.MassPartition.massEquipartPropK_two_iff
/-- info: 'TopComb.MassPartition.massEquipartPropK_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_two_iff

#check TopComb.MassPartition.MassEquipartPropK.mono
/-- info: 'TopComb.MassPartition.MassEquipartPropK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.MassEquipartPropK.mono

#check TopComb.MassPartition.massEquipartPropK_mlvz
/-- info: 'TopComb.MassPartition.massEquipartPropK_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_mlvz

#check TopComb.MassPartition.exists_massEquipartPropK
/-- info: 'TopComb.MassPartition.exists_massEquipartPropK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_massEquipartPropK

#check TopComb.MassPartition.massEquipartPropK_massDelta
/-- info: 'TopComb.MassPartition.massEquipartPropK_massDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_massDelta

#check TopComb.MassPartition.massEquipartPropK_zero
/-- info: 'TopComb.MassPartition.massEquipartPropK_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_zero

#check TopComb.MassPartition.massDelta_zero
/-- info: 'TopComb.MassPartition.massDelta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_zero

#check TopComb.MassPartition.massEquipartPropK_iff_massDelta_le
/-- info: 'TopComb.MassPartition.massEquipartPropK_iff_massDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_iff_massDelta_le

#check TopComb.MassPartition.MassEquipartPropK.avis_ramos
/-- info: 'TopComb.MassPartition.MassEquipartPropK.avis_ramos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.MassEquipartPropK.avis_ramos

#check TopComb.MassPartition.ramosBound_le_massDelta
/-- info: 'TopComb.MassPartition.ramosBound_le_massDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ramosBound_le_massDelta

#check TopComb.MassPartition.massEquipartPropK_ham_sandwich
/-- info: 'TopComb.MassPartition.massEquipartPropK_ham_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_ham_sandwich

#check TopComb.MassPartition.massDelta_one
/-- info: 'TopComb.MassPartition.massDelta_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_one

#check TopComb.MassPartition.massDelta_two_eq_delta2
/-- info: 'TopComb.MassPartition.massDelta_two_eq_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_eq_delta2

#check TopComb.MassPartition.massDelta_two_pow
/-- info: 'TopComb.MassPartition.massDelta_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_pow

#check TopComb.MassPartition.massDelta_two_pow_add_one
/-- info: 'TopComb.MassPartition.massDelta_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_pow_add_one

#check TopComb.MassPartition.massDelta_two_pow_sub_one
/-- info: 'TopComb.MassPartition.massDelta_two_pow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_pow_sub_one
