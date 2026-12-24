module

import TopComb.Smith.InvariantBound.InvariantCohomology
import TopComb.TransformationGroups.OrbitSpaceContractible.CellularIncidence
import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitSimplyConnected

/-!
# Axiom audit for exact orbit systems and for Floyd's inequality with invariants

`TransformationGroups/OrbitSpaceContractible/`: incidence systems, exactness of their orbit systems
for finite groups, simple connectivity of orbit spaces. `Smith/InvariantBound/`: the rank inequality
with the invariants of the cohomology. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.IncidenceSystem.IsExact.orbit_of_card_eq_prime
/--
info: 'TopComb.IncidenceSystem.IsExact.orbit_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.orbit_of_card_eq_prime

#check @TopComb.IncidenceSystem.IsExact.exists_smul_eq
/--
info: 'TopComb.IncidenceSystem.IsExact.exists_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.exists_smul_eq

#check @TopComb.IncidenceSystem.IsExact.orbit_of_isPGroup
/--
info: 'TopComb.IncidenceSystem.IsExact.orbit_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.orbit_of_isPGroup

#check @TopComb.IncidenceSystem.IsExact.orbit_of_isUnit_index
/--
info: 'TopComb.IncidenceSystem.IsExact.orbit_of_isUnit_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.orbit_of_isUnit_index

#check @TopComb.IncidenceSystem.IsExact.orbit_zmod
/--
info: 'TopComb.IncidenceSystem.IsExact.orbit_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.orbit_zmod

#check @TopComb.IncidenceSystem.IsExact.orbit
/--
info: 'TopComb.IncidenceSystem.IsExact.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IncidenceSystem.IsExact.orbit

#check @TopComb.isExact_cellularIncidenceSystem
/--
info: 'TopComb.isExact_cellularIncidenceSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExact_cellularIncidenceSystem

#check @TopComb.isZero_singularHomology_of_isExact
/--
info: 'TopComb.isZero_singularHomology_of_isExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_of_isExact

#check @TopComb.simplyConnectedSpace_orbitRel_quotient_of_subgroups
/--
info: 'TopComb.simplyConnectedSpace_orbitRel_quotient_of_subgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_orbitRel_quotient_of_subgroups

#check @TopComb.simplyConnectedSpace_orbitRel_quotient_of_isExact
/--
info: 'TopComb.simplyConnectedSpace_orbitRel_quotient_of_isExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_orbitRel_quotient_of_isExact

#check @TopComb.rank_add_tsum_le_tsum_ker
/--
info: 'TopComb.rank_add_tsum_le_tsum_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rank_add_tsum_le_tsum_ker

#check @TopComb.Cech.cohomologyIsoCovering_mem_invariants
/--
info: 'TopComb.Cech.cohomologyIsoCovering_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoCovering_mem_invariants

#check @TopComb.Cech.range_id_sub_cohomologySmul_le
/--
info: 'TopComb.Cech.range_id_sub_cohomologySmul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_id_sub_cohomologySmul_le

#check @TopComb.Cech.rank_orbit_add_tsum_fixed_le_invariants
/--
info: 'TopComb.Cech.rank_orbit_add_tsum_fixed_le_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_orbit_add_tsum_fixed_le_invariants
