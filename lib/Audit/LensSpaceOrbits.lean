module

import TopComb.CechBorel.LensSpaceActions.FreeSphereOrbits

/-!
# Axiom audit: orbit spaces of free actions of `ℤ_p` on spheres of odd dimension

Run with `lake env lean -DwarningAsError=true Audit/LensSpaceOrbits.lean`.
-/

#check TopComb.Cech.modBockstein_one_eq_zero
/-- info: 'TopComb.Cech.modBockstein_one_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modBockstein_one_eq_zero

#check TopComb.Cech.isLensPair_of_generators
/-- info: 'TopComb.Cech.isLensPair_of_generators' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLensPair_of_generators

#check TopComb.Cech.card_nsmul_cohomology_orbits
/-- info: 'TopComb.Cech.card_nsmul_cohomology_orbits' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_nsmul_cohomology_orbits

#check TopComb.CechBorel.eq_zero_of_tTwo_act_sphere
/-- info: 'TopComb.CechBorel.eq_zero_of_tTwo_act_sphere' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_zero_of_tTwo_act_sphere

#check TopComb.CechBorel.exists_smul_eq_borelGroup_sphere
/-- info: 'TopComb.CechBorel.exists_smul_eq_borelGroup_sphere' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_eq_borelGroup_sphere

#check TopComb.CechBorel.exists_ne_zero_borelGroup_one
/-- info: 'TopComb.CechBorel.exists_ne_zero_borelGroup_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_ne_zero_borelGroup_one

#check TopComb.CechBorel.isCohomologyLensSpace_orbits
/-- info: 'TopComb.CechBorel.isCohomologyLensSpace_orbits' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyLensSpace_orbits

#check TopComb.CechBorel.isCohomologyLensSpace_sphere_orbits
/-- info: 'TopComb.CechBorel.isCohomologyLensSpace_sphere_orbits' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyLensSpace_sphere_orbits

#check TopComb.CechBorel.isCohomologyLensSpace_lensSpace
/-- info: 'TopComb.CechBorel.isCohomologyLensSpace_lensSpace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyLensSpace_lensSpace
