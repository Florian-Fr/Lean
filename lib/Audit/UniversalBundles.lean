module

import TopComb.BorelCech.UniversalBundles

/-! # Axiom audit of the library: independence of the universal bundle

Prints the main statements of `TopComb/BorelCech/UniversalBundleComparison.lean` and
`TopComb/BorelCech/UniversalBundles.lean` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/UniversalBundles.lean`. -/

#check TopComb.BorelCech.isBijectiveOver_orbits_of_free
/-- info: 'TopComb.BorelCech.isBijectiveOver_orbits_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isBijectiveOver_orbits_of_free

#check TopComb.BorelCech.isIso_pointCohomologyMap_stage
/-- info: 'TopComb.BorelCech.isIso_pointCohomologyMap_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isIso_pointCohomologyMap_stage

#check TopComb.BorelCech.bijective_fromOrbits_of_free
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_of_free

#check TopComb.BorelCech.universalBundleEquiv
/-- info: 'TopComb.BorelCech.universalBundleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.universalBundleEquiv

#check TopComb.BorelCech.mapOver_universalBundleEquiv
/-- info: 'TopComb.BorelCech.mapOver_universalBundleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_universalBundleEquiv

#check TopComb.BorelCech.universalBundleEquiv_naturality
/-- info: 'TopComb.BorelCech.universalBundleEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.universalBundleEquiv_naturality

#check TopComb.BorelCech.bijective_mapOver_of_free
/-- info: 'TopComb.BorelCech.bijective_mapOver_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_mapOver_of_free
