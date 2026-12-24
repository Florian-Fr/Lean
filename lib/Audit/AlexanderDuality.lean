module

public import TopComb.Cohomology.AlexanderDuality.CompactPairs
public import TopComb.Cohomology.AlexanderDuality.CompactSupport
public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.Cohomology.AlexanderDuality.LocalDuality
public import TopComb.Cohomology.AlexanderDuality.LinkingCircle
public import TopComb.Cohomology.AlexanderDuality.Spheres

/-! # Axiom audit of the library: Alexander duality in Čech cohomology

Prints the public definitions and theorems of `TopComb.Cohomology.AlexanderDuality.*` and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/AlexanderDuality.lean`. -/

#check TopComb.AlexanderDuality.complCompacts

/-- info: 'TopComb.AlexanderDuality.complCompacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complCompacts

#check TopComb.AlexanderDuality.monotone_complCompacts

/-- info: 'TopComb.AlexanderDuality.monotone_complCompacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.monotone_complCompacts

#check TopComb.AlexanderDuality.bij_cRel_complCompacts

/-- info: 'TopComb.AlexanderDuality.bij_cRel_complCompacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bij_cRel_complCompacts

#check TopComb.AlexanderDuality.exists_restrictMap_eq_zero

/-- info: 'TopComb.AlexanderDuality.exists_restrictMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_restrictMap_eq_zero

#check TopComb.AlexanderDuality.exists_cechToSingularRel_eq

/-- info: 'TopComb.AlexanderDuality.exists_cechToSingularRel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_cechToSingularRel_eq

#check TopComb.AlexanderDuality.isIso_cohomologyMap_openEmbedding

/-- info: 'TopComb.AlexanderDuality.isIso_cohomologyMap_openEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.isIso_cohomologyMap_openEmbedding

#check TopComb.AlexanderDuality.pairChainIso

/-- info: 'TopComb.AlexanderDuality.pairChainIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pairChainIso

#check TopComb.AlexanderDuality.apply_apply_of_comp_eq

/-- info: 'TopComb.AlexanderDuality.apply_apply_of_comp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.apply_apply_of_comp_eq

#check TopComb.AlexanderDuality.apply_eq_of_eq_comp

/-- info: 'TopComb.AlexanderDuality.apply_eq_of_eq_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.apply_eq_of_eq_comp

#check TopComb.AlexanderDuality.comp_iso_apply_eq_zero_iff

/-- info: 'TopComb.AlexanderDuality.comp_iso_apply_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.comp_iso_apply_eq_zero_iff

#check TopComb.AlexanderDuality.comp_iso_apply_eq_of_apply_eq

/-- info: 'TopComb.AlexanderDuality.comp_iso_apply_eq_of_apply_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.comp_iso_apply_eq_of_apply_eq

#check TopComb.AlexanderDuality.linearInt_eq

/-- info: 'TopComb.AlexanderDuality.linearInt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linearInt_eq

#check TopComb.AlexanderDuality.linearCohomology

/-- info: 'TopComb.AlexanderDuality.linearCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linearCohomology

#check TopComb.AlexanderDuality.linearCohomologyMap

/-- info: 'TopComb.AlexanderDuality.linearCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linearCohomologyMap

#check TopComb.AlexanderDuality.linearStructureIso

/-- info: 'TopComb.AlexanderDuality.linearStructureIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linearStructureIso

#check TopComb.AlexanderDuality.linearStructureIso_naturality

/-- info: 'TopComb.AlexanderDuality.linearStructureIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linearStructureIso_naturality

#check TopComb.AlexanderDuality.cohomologyMap_singularPairMap

/-- info: 'TopComb.AlexanderDuality.cohomologyMap_singularPairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cohomologyMap_singularPairMap

#check TopComb.AlexanderDuality.chainCoefficientIso

/-- info: 'TopComb.AlexanderDuality.chainCoefficientIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.chainCoefficientIso

#check TopComb.AlexanderDuality.chainCoefficientIso_naturality

/-- info: 'TopComb.AlexanderDuality.chainCoefficientIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.chainCoefficientIso_naturality

#check TopComb.AlexanderDuality.pairCoefficientIso

/-- info: 'TopComb.AlexanderDuality.pairCoefficientIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pairCoefficientIso

#check TopComb.AlexanderDuality.pairCoefficientIso_naturality

/-- info: 'TopComb.AlexanderDuality.pairCoefficientIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pairCoefficientIso_naturality

#check TopComb.AlexanderDuality.cechPair

/-- info: 'TopComb.AlexanderDuality.cechPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cechPair

#check TopComb.AlexanderDuality.cechPair_def

/-- info: 'TopComb.AlexanderDuality.cechPair_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cechPair_def

#check TopComb.AlexanderDuality.cohomologyMap_comp_cechPair

/-- info: 'TopComb.AlexanderDuality.cohomologyMap_comp_cechPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cohomologyMap_comp_cechPair

#check TopComb.AlexanderDuality.restrictMap_comp_cechPair

/-- info: 'TopComb.AlexanderDuality.restrictMap_comp_cechPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.restrictMap_comp_cechPair

#check TopComb.AlexanderDuality.cechPair_apply_eq_zero_iff

/-- info: 'TopComb.AlexanderDuality.cechPair_apply_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cechPair_apply_eq_zero_iff

#check TopComb.AlexanderDuality.restrictMap_restrictMap

/-- info: 'TopComb.AlexanderDuality.restrictMap_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.restrictMap_restrictMap

#check TopComb.AlexanderDuality.singularCohomologyMap_singularCohomologyMap

/-- info: 'TopComb.AlexanderDuality.singularCohomologyMap_singularCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.singularCohomologyMap_singularCohomologyMap

#check TopComb.AlexanderDuality.compactSupportCohomologyι_singularCohomologyMap

/-- info: 'TopComb.AlexanderDuality.compactSupportCohomologyι_singularCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactSupportCohomologyι_singularCohomologyMap

#check TopComb.AlexanderDuality.cechPair_restrictMap

/-- info: 'TopComb.AlexanderDuality.cechPair_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.cechPair_restrictMap

#check TopComb.AlexanderDuality.exists_restrictMap_eq_zero_of_cechPair

/-- info: 'TopComb.AlexanderDuality.exists_restrictMap_eq_zero_of_cechPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_restrictMap_eq_zero_of_cechPair

#check TopComb.AlexanderDuality.exists_cechPair_eq

/-- info: 'TopComb.AlexanderDuality.exists_cechPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_cechPair_eq

#check TopComb.AlexanderDuality.pullbackPair

/-- info: 'TopComb.AlexanderDuality.pullbackPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pullbackPair

#check TopComb.AlexanderDuality.restrictMap_comp_pullbackPair

/-- info: 'TopComb.AlexanderDuality.restrictMap_comp_pullbackPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.restrictMap_comp_pullbackPair

#check TopComb.AlexanderDuality.pullbackPair_restrictMap

/-- info: 'TopComb.AlexanderDuality.pullbackPair_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pullbackPair_restrictMap

#check TopComb.AlexanderDuality.compactLeg

/-- info: 'TopComb.AlexanderDuality.compactLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactLeg

#check TopComb.AlexanderDuality.compactLeg_apply

/-- info: 'TopComb.AlexanderDuality.compactLeg_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactLeg_apply

#check TopComb.AlexanderDuality.compactLeg_apply_of_eq

/-- info: 'TopComb.AlexanderDuality.compactLeg_apply_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactLeg_apply_of_eq

#check TopComb.AlexanderDuality.compactLeg_eq_of_le

/-- info: 'TopComb.AlexanderDuality.compactLeg_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactLeg_eq_of_le

#check TopComb.AlexanderDuality.restrictMap_comp_compactLeg

/-- info: 'TopComb.AlexanderDuality.restrictMap_comp_compactLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.restrictMap_comp_compactLeg

#check TopComb.AlexanderDuality.compactLeg_congr

/-- info: 'TopComb.AlexanderDuality.compactLeg_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compactLeg_congr

#check TopComb.AlexanderDuality.isCompact_preimage_closure_compl

/-- info: 'TopComb.AlexanderDuality.isCompact_preimage_closure_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.isCompact_preimage_closure_compl

#check TopComb.AlexanderDuality.complNbhd

/-- info: 'TopComb.AlexanderDuality.complNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complNbhd

#check TopComb.AlexanderDuality.mapsTo_complNbhd

/-- info: 'TopComb.AlexanderDuality.mapsTo_complNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.mapsTo_complNbhd

#check TopComb.AlexanderDuality.toCompactSupport

/-- info: 'TopComb.AlexanderDuality.toCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.toCompactSupport

#check TopComb.AlexanderDuality.restrictMap_comp_toCompactSupport

/-- info: 'TopComb.AlexanderDuality.restrictMap_comp_toCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.restrictMap_comp_toCompactSupport

#check TopComb.AlexanderDuality.toCompactSupport_restrictMap

/-- info: 'TopComb.AlexanderDuality.toCompactSupport_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.toCompactSupport_restrictMap

#check TopComb.AlexanderDuality.bijective_toCompactSupport

/-- info: 'TopComb.AlexanderDuality.bijective_toCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_toCompactSupport

#check TopComb.AlexanderDuality.toCompactSupport_naturality

/-- info: 'TopComb.AlexanderDuality.toCompactSupport_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.toCompactSupport_naturality

#check TopComb.AlexanderDuality.singularHomology

/-- info: 'TopComb.AlexanderDuality.singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.singularHomology

#check TopComb.AlexanderDuality.singularHomologyMap

/-- info: 'TopComb.AlexanderDuality.singularHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.singularHomologyMap

#check TopComb.AlexanderDuality.isLocallyEuclidean_of_finrank_eq

/-- info: 'TopComb.AlexanderDuality.isLocallyEuclidean_of_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.isLocallyEuclidean_of_finrank_eq

#check TopComb.AlexanderDuality.duality

/-- info: 'TopComb.AlexanderDuality.duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.duality

#check TopComb.AlexanderDuality.bijective_duality

/-- info: 'TopComb.AlexanderDuality.bijective_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_duality

#check TopComb.AlexanderDuality.subsingleton_cohomology_of_lt

/-- info: 'TopComb.AlexanderDuality.subsingleton_cohomology_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.subsingleton_cohomology_of_lt

#check TopComb.AlexanderDuality.duality_naturality

/-- info: 'TopComb.AlexanderDuality.duality_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.duality_naturality

#check TopComb.AlexanderDuality.complOpens

/-- info: 'TopComb.AlexanderDuality.complOpens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complOpens

#check TopComb.AlexanderDuality.complInclusion

/-- info: 'TopComb.AlexanderDuality.complInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complInclusion

#check TopComb.AlexanderDuality.isOpenEmbedding_complInclusion

/-- info: 'TopComb.AlexanderDuality.isOpenEmbedding_complInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.isOpenEmbedding_complInclusion

#check TopComb.AlexanderDuality.complVal

/-- info: 'TopComb.AlexanderDuality.complVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complVal

#check TopComb.AlexanderDuality.compl_range_complVal

/-- info: 'TopComb.AlexanderDuality.compl_range_complVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.compl_range_complVal

#check TopComb.AlexanderDuality.complDuality

/-- info: 'TopComb.AlexanderDuality.complDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complDuality

#check TopComb.AlexanderDuality.bijective_complDuality

/-- info: 'TopComb.AlexanderDuality.bijective_complDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_complDuality

#check TopComb.AlexanderDuality.complDuality_naturality

/-- info: 'TopComb.AlexanderDuality.complDuality_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.complDuality_naturality

#check TopComb.AlexanderDuality.alexanderDuality

/-- info: 'TopComb.AlexanderDuality.alexanderDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.alexanderDuality

#check TopComb.AlexanderDuality.exact_alexanderDuality

/-- info: 'TopComb.AlexanderDuality.exact_alexanderDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exact_alexanderDuality

#check TopComb.AlexanderDuality.surjective_alexanderDuality

/-- info: 'TopComb.AlexanderDuality.surjective_alexanderDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.surjective_alexanderDuality

#check TopComb.AlexanderDuality.bijective_alexanderDuality

/-- info: 'TopComb.AlexanderDuality.bijective_alexanderDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_alexanderDuality

#check TopComb.AlexanderDuality.exact_alexanderDuality_complVal

/-- info: 'TopComb.AlexanderDuality.exact_alexanderDuality_complVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exact_alexanderDuality_complVal

#check TopComb.AlexanderDuality.unionExcisionMap

/-- info: 'TopComb.AlexanderDuality.unionExcisionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.unionExcisionMap

#check TopComb.AlexanderDuality.bijective_unionExcisionMap

/-- info: 'TopComb.AlexanderDuality.bijective_unionExcisionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_unionExcisionMap

#check TopComb.AlexanderDuality.unionConnecting

/-- info: 'TopComb.AlexanderDuality.unionConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.unionConnecting

#check TopComb.AlexanderDuality.unionConnecting_apply

/-- info: 'TopComb.AlexanderDuality.unionConnecting_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.unionConnecting_apply

#check TopComb.AlexanderDuality.closedConnecting_restrictMap

/-- info: 'TopComb.AlexanderDuality.closedConnecting_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.closedConnecting_restrictMap

#check TopComb.AlexanderDuality.surjective_unionConnecting

/-- info: 'TopComb.AlexanderDuality.surjective_unionConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.surjective_unionConnecting

#check TopComb.AlexanderDuality.localDuality

/-- info: 'TopComb.AlexanderDuality.localDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.localDuality

#check TopComb.AlexanderDuality.alexanderDuality_restrictMap

/-- info: 'TopComb.AlexanderDuality.alexanderDuality_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.alexanderDuality_restrictMap

#check TopComb.AlexanderDuality.surjective_localDuality

/-- info: 'TopComb.AlexanderDuality.surjective_localDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.surjective_localDuality

#check TopComb.AlexanderDuality.intModule

/-- info: 'TopComb.AlexanderDuality.intModule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.intModule

#check TopComb.AlexanderDuality.pointClass

/-- info: 'TopComb.AlexanderDuality.pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pointClass

#check TopComb.AlexanderDuality.singularHomologyMap_pointClass

/-- info: 'TopComb.AlexanderDuality.singularHomologyMap_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.singularHomologyMap_pointClass

#check TopComb.AlexanderDuality.pointClass_eq

/-- info: 'TopComb.AlexanderDuality.pointClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.pointClass_eq

#check TopComb.AlexanderDuality.exists_eq_zsmul_pointClass

/-- info: 'TopComb.AlexanderDuality.exists_eq_zsmul_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_eq_zsmul_pointClass

#check TopComb.AlexanderDuality.eq_zero_of_zsmul_pointClass_eq_zero

/-- info: 'TopComb.AlexanderDuality.eq_zero_of_zsmul_pointClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.eq_zero_of_zsmul_pointClass_eq_zero

#check TopComb.AlexanderDuality.topDuality

/-- info: 'TopComb.AlexanderDuality.topDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.topDuality

#check TopComb.AlexanderDuality.bijective_topDuality

/-- info: 'TopComb.AlexanderDuality.bijective_topDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_topDuality

#check TopComb.AlexanderDuality.dualClass

/-- info: 'TopComb.AlexanderDuality.dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.dualClass

#check TopComb.AlexanderDuality.topDuality_dualClass

/-- info: 'TopComb.AlexanderDuality.topDuality_dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.topDuality_dualClass

#check TopComb.AlexanderDuality.exists_restrictMap_eq_dualClass

/-- info: 'TopComb.AlexanderDuality.exists_restrictMap_eq_dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_restrictMap_eq_dualClass

#check TopComb.AlexanderDuality.circleHomotopyEquiv

/-- info: 'TopComb.AlexanderDuality.circleHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.circleHomotopyEquiv

#check TopComb.AlexanderDuality.meridian

/-- info: 'TopComb.AlexanderDuality.meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.meridian

#check TopComb.AlexanderDuality.linkingCircle

/-- info: 'TopComb.AlexanderDuality.linkingCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.linkingCircle

#check TopComb.AlexanderDuality.exists_meridian_eq

/-- info: 'TopComb.AlexanderDuality.exists_meridian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.exists_meridian_eq

#check TopComb.AlexanderDuality.bijective_linkingCircle

/-- info: 'TopComb.AlexanderDuality.bijective_linkingCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_linkingCircle

#check TopComb.Cech.coefficientMap_comp_linear

/-- info: 'TopComb.Cech.coefficientMap_comp_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_comp_linear

#check TopComb.Cech.coefficientMap_id

/-- info: 'TopComb.Cech.coefficientMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_id

#check TopComb.Cech.coefficientIso

/-- info: 'TopComb.Cech.coefficientIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientIso

#check TopComb.Cech.IsIntCohomologySphere.subsingleton_intModule

/-- info: 'TopComb.Cech.IsIntCohomologySphere.subsingleton_intModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.subsingleton_intModule

#check TopComb.AlexanderDuality.bijective_alexanderDuality_sphere

/-- info: 'TopComb.AlexanderDuality.bijective_alexanderDuality_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_alexanderDuality_sphere

#check TopComb.AlexanderDuality.surjective_alexanderDuality_sphere

/-- info: 'TopComb.AlexanderDuality.surjective_alexanderDuality_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.surjective_alexanderDuality_sphere

#check TopComb.AlexanderDuality.injective_alexanderDuality_sphere

/-- info: 'TopComb.AlexanderDuality.injective_alexanderDuality_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.injective_alexanderDuality_sphere

#check TopComb.AlexanderDuality.bijective_linkingCircle_sphere

/-- info: 'TopComb.AlexanderDuality.bijective_linkingCircle_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.bijective_linkingCircle_sphere
