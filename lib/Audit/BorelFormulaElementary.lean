module

import TopComb.Cech.BorelFormulaElementary.Spheres

/-! # Axiom audit of the library: Borel's formula for elementary abelian `p`-groups

Prints the main statements of `TopComb/Cech/BorelFormulaElementary/` and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/BorelFormulaElementary.lean`. -/

#check TopComb.CechBorel.isIso_shapiro_factor
/-- info: 'TopComb.CechBorel.isIso_shapiro_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isIso_shapiro_factor

#check TopComb.CechBorel.bijective_orbitFactorMap
/-- info: 'TopComb.CechBorel.bijective_orbitFactorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_orbitFactorMap

#check TopComb.CechBorel.bijective_groupMap_embedding
/-- info: 'TopComb.CechBorel.bijective_groupMap_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_groupMap_embedding

#check TopComb.CechBorel.finrank_HG_union
/-- info: 'TopComb.CechBorel.finrank_HG_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_union

#check TopComb.CechBorel.totallyNonhomologous_orbitFactor
/-- info: 'TopComb.CechBorel.totallyNonhomologous_orbitFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_orbitFactor

#check TopComb.CechBorel.sub_eq_sum_of_factors
/-- info: 'TopComb.CechBorel.sub_eq_sum_of_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sub_eq_sum_of_factors

#check TopComb.Cech.disk_antitone
/-- info: 'TopComb.Cech.disk_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.disk_antitone

#check TopComb.Cech.disk_lattice_step
/-- info: 'TopComb.Cech.disk_lattice_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.disk_lattice_step

#check TopComb.Cech.borel_formula_disk
/-- info: 'TopComb.Cech.borel_formula_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.borel_formula_disk

#check TopComb.Cech.finitistic_mappingCylinder_const
/-- info: 'TopComb.Cech.finitistic_mappingCylinder_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_mappingCylinder_const

#check TopComb.Cech.isModCohomologyDisk_of_contractible
/-- info: 'TopComb.Cech.isModCohomologyDisk_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_of_contractible

#check TopComb.Cech.isModCohomologyDisk_fixedPoints_cone
/-- info: 'TopComb.Cech.isModCohomologyDisk_fixedPoints_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_fixedPoints_cone

#check TopComb.Cech.exists_isFixedSphereDimension
/-- info: 'TopComb.Cech.exists_isFixedSphereDimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isFixedSphereDimension

#check TopComb.Cech.borel_formula_sphere
/-- info: 'TopComb.Cech.borel_formula_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.borel_formula_sphere

#check TopComb.Cech.exists_borel_formula_disk
/-- info: 'TopComb.Cech.exists_borel_formula_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_borel_formula_disk
