module

import TopComb.Cech.FloydPGroup
import TopComb.TransformationGroups.PGroupNormalizer
import TopComb.TransformationGroups.NonprincipalConnected

/-! # Axiom audit of the library: the nonprincipal orbits of actions on acyclic manifolds

Prints the results behind Lemma IV.7.1 and Theorem IV.7.2 of Bredon's *Introduction to Compact
Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/NonprincipalConnected.lean`.

The results are Floyd's congruence for finite `p`-groups, for extensions of `p`-groups and for
tori in Čech cohomology, the conjugacy of extensions of `p`-groups by tori into the normalizer of
a maximal torus, the acyclicity of their fixed sets on acyclic manifolds, and the connectedness of
the set of nonprincipal orbits. -/

#check TopComb.Cech.tsum_rankENat_cohomology_homeomorph
/-- info: 'TopComb.Cech.tsum_rankENat_cohomology_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_cohomology_homeomorph

#check TopComb.Cech.gradedEulerChar_cohomology_homeomorph
/-- info: 'TopComb.Cech.gradedEulerChar_cohomology_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_cohomology_homeomorph

#check TopComb.Cech.floyd_pGroup_of_card
/-- info: 'TopComb.Cech.floyd_pGroup_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_pGroup_of_card

#check TopComb.Cech.floyd_pGroup
/-- info: 'TopComb.Cech.floyd_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_pGroup

#check TopComb.Cech.floyd_extension
/-- info: 'TopComb.Cech.floyd_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_extension

#check TopComb.Cech.fixed_isModCohomologyDisk_extension
/-- info: 'TopComb.Cech.fixed_isModCohomologyDisk_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_isModCohomologyDisk_extension

#check TopComb.Cech.tsum_rankENat_lt_top_of_isModCohomologyDisk_zero
/-- info: 'TopComb.Cech.tsum_rankENat_lt_top_of_isModCohomologyDisk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rankENat_lt_top_of_isModCohomologyDisk_zero

#check TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk_zero
/-- info: 'TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk_zero

#check TopComb.Cech.gradedEulerChar_of_isEmpty
/-- info: 'TopComb.Cech.gradedEulerChar_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_of_isEmpty

#check TopComb.Cech.nonempty_of_modEq_one
/-- info: 'TopComb.Cech.nonempty_of_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_modEq_one

#check TopComb.Cech.isModCohomologyDisk_of_subsingleton
/-- info: 'TopComb.Cech.isModCohomologyDisk_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_of_subsingleton

#check TopComb.finite_range_stabilizer_of_finite_orbitType
/-- info: 'TopComb.finite_range_stabilizer_of_finite_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_of_finite_orbitType

#check TopComb.exists_pGroup_fixedPoints_eq
/-- info: 'TopComb.exists_pGroup_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pGroup_fixedPoints_eq

#check TopComb.floyd_torus
/-- info: 'TopComb.floyd_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_torus

#check TopComb.finite_range_stabilizer_quotient
/-- info: 'TopComb.finite_range_stabilizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_quotient

#check TopComb.finitistic_quotient
/-- info: 'TopComb.finitistic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitistic_quotient

#check TopComb.tsum_rankENat_quotient_lt_top
/-- info: 'TopComb.tsum_rankENat_quotient_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsum_rankENat_quotient_lt_top

#check TopComb.subsingleton_fixedPoints_quotient_normalizer
/-- info: 'TopComb.subsingleton_fixedPoints_quotient_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_fixedPoints_quotient_normalizer

#check TopComb.exists_map_conj_le_normalizer
/-- info: 'TopComb.exists_map_conj_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_conj_le_normalizer

#check TopComb.exists_map_conj_le_normalizer_of_isPGroup
/-- info: 'TopComb.exists_map_conj_le_normalizer_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_conj_le_normalizer_of_isPGroup

#check TopComb.exists_relIndex_eq_pow_not_dvd
/-- info: 'TopComb.exists_relIndex_eq_pow_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relIndex_eq_pow_not_dvd

#check TopComb.IsTorusByPGroup.normal
/-- info: 'TopComb.IsTorusByPGroup.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.normal

#check TopComb.IsTorusByPGroup.finite
/-- info: 'TopComb.IsTorusByPGroup.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.finite

#check TopComb.IsTorusByPGroup.isPGroup
/-- info: 'TopComb.IsTorusByPGroup.isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.isPGroup

#check TopComb.isTorusByPGroup_self
/-- info: 'TopComb.isTorusByPGroup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTorusByPGroup_self

#check TopComb.IsTorusByPGroup.map_conj
/-- info: 'TopComb.IsTorusByPGroup.map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.map_conj

#check TopComb.le_of_isTorus_of_le_normalizer
/-- info: 'TopComb.le_of_isTorus_of_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_isTorus_of_le_normalizer

#check TopComb.IsMaximalTorusOf.relIndex_inf_normalizer_ne_zero
/-- info: 'TopComb.IsMaximalTorusOf.relIndex_inf_normalizer_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.relIndex_inf_normalizer_ne_zero

#check TopComb.exists_mem_connectedComponent_map_conj_eq
/-- info: 'TopComb.exists_mem_connectedComponent_map_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_connectedComponent_map_conj_eq

#check TopComb.fixedPoints_subset_nonprincipal
/-- info: 'TopComb.fixedPoints_subset_nonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subset_nonprincipal

#check TopComb.isModCohomologyDisk_fixedPoints_isTorus
/-- info: 'TopComb.isModCohomologyDisk_fixedPoints_isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologyDisk_fixedPoints_isTorus

#check TopComb.IsTorusByPGroup.isModCohomologyDisk
/-- info: 'TopComb.IsTorusByPGroup.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusByPGroup.isModCohomologyDisk

#check TopComb.exists_isTorusByPGroup_of_le_stabilizer
/-- info: 'TopComb.exists_isTorusByPGroup_of_le_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusByPGroup_of_le_stabilizer

#check TopComb.exists_isTorusByPGroup_le_stabilizer
/-- info: 'TopComb.exists_isTorusByPGroup_le_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusByPGroup_le_stabilizer

#check TopComb.isPreconnected_nonprincipal_of_core
/-- info: 'TopComb.isPreconnected_nonprincipal_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_nonprincipal_of_core

#check TopComb.isPreconnected_nonprincipal_of_stationary
/-- info: 'TopComb.isPreconnected_nonprincipal_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_nonprincipal_of_stationary

#check TopComb.isPreconnected_nonprincipal_of_lieRank_lt
/-- info: 'TopComb.isPreconnected_nonprincipal_of_lieRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_nonprincipal_of_lieRank_lt

#check TopComb.isSingularOrbit_or_isExceptionalOrbit_iff
/-- info: 'TopComb.isSingularOrbit_or_isExceptionalOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_or_isExceptionalOrbit_iff

#check TopComb.isPreconnected_singular_union_exceptional
/-- info: 'TopComb.isPreconnected_singular_union_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_singular_union_exceptional
