import TopComb.Cohomology.DualityOpenUnion
import TopComb.Cohomology.MayerVietorisDirected

/-! # Axiom audit of duality on open subspaces and directed chart induction -/

#check TopComb.compactSupportCohomologyIsoOfHomeomorph

/--
info: 'TopComb.compactSupportCohomologyIsoOfHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSupportCohomologyIsoOfHomeomorph

#check TopComb.bijective_dualityMap_comap_homeomorph_iff

/--
info: 'TopComb.bijective_dualityMap_comap_homeomorph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_comap_homeomorph_iff

#check TopComb.opensComapSubtype

/--
info: 'TopComb.opensComapSubtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.opensComapSubtype

#check TopComb.opensComapSubtypeHomeomorph

/--
info: 'TopComb.opensComapSubtypeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.opensComapSubtypeHomeomorph

#check TopComb.isZero_compactSupportCohomology_comap_opens_iff

/--
info: 'TopComb.isZero_compactSupportCohomology_comap_opens_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_comap_opens_iff

#check TopComb.bijective_dualityMap_comap_opens_iff

/--
info: 'TopComb.bijective_dualityMap_comap_opens_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_comap_opens_iff

#check TopComb.isZero_compactSupportCohomology_top_iff

/--
info: 'TopComb.isZero_compactSupportCohomology_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_top_iff

#check TopComb.bijective_dualityMap_comap_top_iff

/--
info: 'TopComb.bijective_dualityMap_comap_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_comap_top_iff

#check TopComb.isZero_compactSupportCohomology_iSup_of_monotone

/--
info: 'TopComb.isZero_compactSupportCohomology_iSup_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_iSup_of_monotone

#check TopComb.bijective_dualityMap_iSup_of_monotone

/--
info: 'TopComb.bijective_dualityMap_iSup_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_iSup_of_monotone

#check TopComb.mayerVietoris_induction_le_of_monotone_iSup

/--
info: 'TopComb.mayerVietoris_induction_le_of_monotone_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietoris_induction_le_of_monotone_iSup

#check TopComb.mayerVietoris_induction_subset_source_of_monotone_iSup

/--
info: 'TopComb.mayerVietoris_induction_subset_source_of_monotone_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietoris_induction_subset_source_of_monotone_iSup

#check TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup

/--
info: 'TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup
