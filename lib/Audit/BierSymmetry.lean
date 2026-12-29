import TopComb.BierSymmetry.Overview

/-!
# Audit: polytopal Bier spheres with central symmetries that are not realizable

Results after T. Holleben and Y. Yang, *Polytopal Bier spheres and nonrealizable central
symmetries*, arXiv:2608.07233.
-/

#check @TopComb.BierSymmetry.IsRealization
#check @TopComb.BierSymmetry.IsCsPolytopal
#check @TopComb.BierSymmetry.IsPolarSupport
#check @TopComb.BierSymmetry.IsCentralSymmetry
#check @TopComb.BierSymmetry.IsCsNeighborly
#check @TopComb.BierSymmetry.parityComplex
#check @TopComb.BierSymmetry.RealizationSpace
#check @TopComb.BierSymmetry.relabel
#check @TopComb.BierSymmetry.bekSphere
#check @TopComb.BierSymmetry.bekSymmetry

#check @TopComb.BierSymmetry.exists_bier_not_isCsPolytopal

/-- info: 'TopComb.BierSymmetry.exists_bier_not_isCsPolytopal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.exists_bier_not_isCsPolytopal

#check @TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half

/-- info: 'TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half

#check @TopComb.BierSymmetry.exists_bier_noncontractible

/-- info: 'TopComb.BierSymmetry.exists_bier_noncontractible' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.exists_bier_noncontractible

#check @TopComb.BierSymmetry.exists_sphere_noncontractible

/-- info: 'TopComb.BierSymmetry.exists_sphere_noncontractible' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.exists_sphere_noncontractible

#check @TopComb.BierSymmetry.isPolytopal_parityComplex

/-- info: 'TopComb.BierSymmetry.isPolytopal_parityComplex' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isPolytopal_parityComplex

#check @TopComb.BierSymmetry.not_isCsPolytopal_parityComplex

/-- info: 'TopComb.BierSymmetry.not_isCsPolytopal_parityComplex' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_isCsPolytopal_parityComplex

#check @TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly

/-- info: 'TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly

#check @TopComb.BierSymmetry.not_isCsPolytopal_of_exchange

/-- info: 'TopComb.BierSymmetry.not_isCsPolytopal_of_exchange' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_isCsPolytopal_of_exchange

#check @TopComb.BierSymmetry.isCentralSymmetry_bierPre

/-- info: 'TopComb.BierSymmetry.isCentralSymmetry_bierPre' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCentralSymmetry_bierPre

#check @TopComb.BierSymmetry.isCsNeighborly_bierPre_iff

/-- info: 'TopComb.BierSymmetry.isCsNeighborly_bierPre_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCsNeighborly_bierPre_iff

#check @TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'

/-- info: 'TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'

#check @TopComb.BierSymmetry.not_isCsNeighborly_bierPre_half

/-- info: 'TopComb.BierSymmetry.not_isCsNeighborly_bierPre_half' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_isCsNeighborly_bierPre_half

#check @TopComb.BierSymmetry.isPolytopal_suspension

/-- info: 'TopComb.BierSymmetry.isPolytopal_suspension' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isPolytopal_suspension

#check @TopComb.BierSymmetry.isCsPolytopal_of_suspension

/-- info: 'TopComb.BierSymmetry.isCsPolytopal_of_suspension' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCsPolytopal_of_suspension

#check @TopComb.BierSymmetry.IsCsNeighborly.suspension

/-- info: 'TopComb.BierSymmetry.IsCsNeighborly.suspension' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.IsCsNeighborly.suspension

#check @TopComb.BierSymmetry.not_isCsPolytopal_bekSphere

/-- info: 'TopComb.BierSymmetry.not_isCsPolytopal_bekSphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_isCsPolytopal_bekSphere

#check @TopComb.BierSymmetry.isPolytopal_bekSphere

/-- info: 'TopComb.BierSymmetry.isPolytopal_bekSphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isPolytopal_bekSphere

#check @TopComb.BierSymmetry.isCentralSymmetry_bekSphere

/-- info: 'TopComb.BierSymmetry.isCentralSymmetry_bekSphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCentralSymmetry_bekSphere

#check @TopComb.BierSymmetry.isCombinatorialSphere_bekSphere

/-- info: 'TopComb.BierSymmetry.isCombinatorialSphere_bekSphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCombinatorialSphere_bekSphere

#check @TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere

/-- info: 'TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere

#check @TopComb.BierSymmetry.not_exists_affineMap

/-- info: 'TopComb.BierSymmetry.not_exists_affineMap' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_exists_affineMap

#check @TopComb.BierSymmetry.exists_eq_relabel_of_contractible

/-- info: 'TopComb.BierSymmetry.exists_eq_relabel_of_contractible' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.exists_eq_relabel_of_contractible

#check @TopComb.BierSymmetry.exists_continuous_injective

/-- info: 'TopComb.BierSymmetry.exists_continuous_injective' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.exists_continuous_injective

#check @TopComb.BierSymmetry.not_contractibleSpace_realizationSpace

/-- info: 'TopComb.BierSymmetry.not_contractibleSpace_realizationSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_contractibleSpace_realizationSpace

#check @TopComb.BierSymmetry.nonempty_realizationSpace

/-- info: 'TopComb.BierSymmetry.nonempty_realizationSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.nonempty_realizationSpace

#check @TopComb.BierSymmetry.not_contractibleSpace_of_exchange

/-- info: 'TopComb.BierSymmetry.not_contractibleSpace_of_exchange' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.not_contractibleSpace_of_exchange

#check @TopComb.BierSymmetry.isPolytopal_iff

/-- info: 'TopComb.BierSymmetry.isPolytopal_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isPolytopal_iff

#check @TopComb.BierSymmetry.isCsPolytopal_iff

/-- info: 'TopComb.BierSymmetry.isCsPolytopal_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BierSymmetry.isCsPolytopal_iff
