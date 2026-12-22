import KushkuleyBalanov.Chapter2.BallExtension
import KushkuleyBalanov.Chapter2.Extension
import KushkuleyBalanov.Chapter2.FreePartition
import KushkuleyBalanov.Chapter2.Mixed
import KushkuleyBalanov.Chapter2.MixedApplications
import KushkuleyBalanov.Chapter2.MixedPartition
import KushkuleyBalanov.Chapter2.OrbitModulus
import KushkuleyBalanov.Chapter2.OrbitPieces
import KushkuleyBalanov.Chapter2.Orthogonal
import KushkuleyBalanov.Chapter2.Principal
import KushkuleyBalanov.Chapter2.PrincipalTopological
import KushkuleyBalanov.Chapter2.Reflection
import KushkuleyBalanov.Chapter2.Reverse
import KushkuleyBalanov.Chapter2.Section1
import KushkuleyBalanov.Chapter2.Section2
import KushkuleyBalanov.Chapter2.SubgroupComparison
import KushkuleyBalanov.Chapter2.Subgroups
import KushkuleyBalanov.Chapter2.Topological
import KushkuleyBalanov.Chapter2.Torus
import KushkuleyBalanov.Chapter2.TorusComparison
import KushkuleyBalanov.Chapter2.Translation

/-! # Kushkuley and Balanov, Chapter 2. Statements and transitive axioms -/

-- KushkuleyBalanov.Chapter2.BallExtension

#check KushkuleyBalanov.exists_invariant_closed_neighbourhood
/-- info: 'KushkuleyBalanov.exists_invariant_closed_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_invariant_closed_neighbourhood

#check KushkuleyBalanov.exists_ball_map_of_near
/-- info: 'KushkuleyBalanov.exists_ball_map_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_ball_map_of_near

-- KushkuleyBalanov.Chapter2.Extension

#check KushkuleyBalanov.lemma_2_2
/-- info: 'KushkuleyBalanov.lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_2

-- KushkuleyBalanov.Chapter2.FreePartition

#check KushkuleyBalanov.exists_ball_map_partition
/-- info: 'KushkuleyBalanov.exists_ball_map_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_ball_map_partition

-- KushkuleyBalanov.Chapter2.Mixed

#check KushkuleyBalanov.hasCoveringDimLE_fixed_cylinder
/-- info: 'KushkuleyBalanov.hasCoveringDimLE_fixed_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.hasCoveringDimLE_fixed_cylinder

#check KushkuleyBalanov.isClosed_not_dvd_index
/-- info: 'KushkuleyBalanov.isClosed_not_dvd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_not_dvd_index

#check KushkuleyBalanov.lemma_2_2_mixed
/-- info: 'KushkuleyBalanov.lemma_2_2_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_2_mixed

#check KushkuleyBalanov.theorem_2_1_prime_mixed
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_mixed

#check KushkuleyBalanov.theorem_2_1_mixed
/-- info: 'KushkuleyBalanov.theorem_2_1_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_mixed

#check KushkuleyBalanov.theorem_2_1_mixed_dvd
/-- info: 'KushkuleyBalanov.theorem_2_1_mixed_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_mixed_dvd

#check KushkuleyBalanov.theorem_2_1_mixed_of_dvd_index
/-- info: 'KushkuleyBalanov.theorem_2_1_mixed_of_dvd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_mixed_of_dvd_index

-- KushkuleyBalanov.Chapter2.MixedApplications

#check KushkuleyBalanov.corollary_2_1_mixed
/-- info: 'KushkuleyBalanov.corollary_2_1_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_1_mixed

#check KushkuleyBalanov.corollary_2_2
/-- info: 'KushkuleyBalanov.corollary_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_2

#check KushkuleyBalanov.degree_mul_degree_modEq_one_mixed
/-- info: 'KushkuleyBalanov.degree_mul_degree_modEq_one_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_mul_degree_modEq_one_mixed

#check KushkuleyBalanov.isCoprime_degree_of_fixed
/-- info: 'KushkuleyBalanov.isCoprime_degree_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isCoprime_degree_of_fixed

#check KushkuleyBalanov.corollary_2_8
/-- info: 'KushkuleyBalanov.corollary_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_8

-- KushkuleyBalanov.Chapter2.MixedPartition

#check KushkuleyBalanov.exists_ball_map_mixed_partition
/-- info: 'KushkuleyBalanov.exists_ball_map_mixed_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_ball_map_mixed_partition

-- KushkuleyBalanov.Chapter2.OrbitModulus

#check KushkuleyBalanov.orbitSize

#check KushkuleyBalanov.orbitSize_mk
/-- info: 'KushkuleyBalanov.orbitSize_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitSize_mk

#check KushkuleyBalanov.orbitTypesOff

#check KushkuleyBalanov.orbitModulus

#check KushkuleyBalanov.mem_orbitTypesOff_iff
/-- info: 'KushkuleyBalanov.mem_orbitTypesOff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_orbitTypesOff_iff

#check KushkuleyBalanov.dvd_orbitModulus_iff
/-- info: 'KushkuleyBalanov.dvd_orbitModulus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.dvd_orbitModulus_iff

#check KushkuleyBalanov.orbitModulus_dvd
/-- info: 'KushkuleyBalanov.orbitModulus_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitModulus_dvd

#check KushkuleyBalanov.orbitSize_orbitTypeOf
/-- info: 'KushkuleyBalanov.orbitSize_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitSize_orbitTypeOf

#check KushkuleyBalanov.orbitModulus_eq_zero_iff
/-- info: 'KushkuleyBalanov.orbitModulus_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitModulus_eq_zero_iff

#check KushkuleyBalanov.orbitModulus_eq_card_of_free
/-- info: 'KushkuleyBalanov.orbitModulus_eq_card_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitModulus_eq_card_of_free

#check KushkuleyBalanov.orbitModulus_dvd_of_equivariant
/-- info: 'KushkuleyBalanov.orbitModulus_dvd_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitModulus_dvd_of_equivariant

#check KushkuleyBalanov.exists_sum_orbitTypesOff
/-- info: 'KushkuleyBalanov.exists_sum_orbitTypesOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_sum_orbitTypesOff

-- KushkuleyBalanov.Chapter2.OrbitPieces

#check KushkuleyBalanov.theorem_2_1_prime_of_partition_homeomorph
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_of_partition_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_of_partition_homeomorph

#check KushkuleyBalanov.theorem_2_1_prime_of_partition
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_of_partition

#check KushkuleyBalanov.theorem_2_1_of_partition
/-- info: 'KushkuleyBalanov.theorem_2_1_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_of_partition

-- KushkuleyBalanov.Chapter2.Orthogonal

#check KushkuleyBalanov.representationFixed

#check KushkuleyBalanov.mem_representationFixed
/-- info: 'KushkuleyBalanov.mem_representationFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_representationFixed

#check KushkuleyBalanov.sphereRepresentationFixedHomeomorph

#check KushkuleyBalanov.fixed_sphere_of_lt_finrank
/-- info: 'KushkuleyBalanov.fixed_sphere_of_lt_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.fixed_sphere_of_lt_finrank

#check KushkuleyBalanov.finrank_representationFixed_pos
/-- info: 'KushkuleyBalanov.finrank_representationFixed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.finrank_representationFixed_pos

#check KushkuleyBalanov.hasCoveringDimLE_fixed_sphere
/-- info: 'KushkuleyBalanov.hasCoveringDimLE_fixed_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.hasCoveringDimLE_fixed_sphere

#check KushkuleyBalanov.fixed_sphere_at_stabilizer
/-- info: 'KushkuleyBalanov.fixed_sphere_at_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.fixed_sphere_at_stabilizer

#check KushkuleyBalanov.corollary_2_1_orthogonal
/-- info: 'KushkuleyBalanov.corollary_2_1_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_1_orthogonal

#check KushkuleyBalanov.degree_modEq_one_orthogonal
/-- info: 'KushkuleyBalanov.degree_modEq_one_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_modEq_one_orthogonal

#check KushkuleyBalanov.degree_modEq_one_pGroup
/-- info: 'KushkuleyBalanov.degree_modEq_one_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_modEq_one_pGroup

#check KushkuleyBalanov.theorem_2_1_prime_orthogonal
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_orthogonal

#check KushkuleyBalanov.theorem_2_1_orthogonal
/-- info: 'KushkuleyBalanov.theorem_2_1_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_orthogonal

#check KushkuleyBalanov.corollary_2_2_orthogonal
/-- info: 'KushkuleyBalanov.corollary_2_2_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_2_orthogonal

#check KushkuleyBalanov.isCoprime_degree_orthogonal
/-- info: 'KushkuleyBalanov.isCoprime_degree_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isCoprime_degree_orthogonal

#check KushkuleyBalanov.corollary_2_8_orthogonal
/-- info: 'KushkuleyBalanov.corollary_2_8_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_8_orthogonal

-- KushkuleyBalanov.Chapter2.Principal

#check KushkuleyBalanov.theorem_2_1_mod_actionKernel
/-- info: 'KushkuleyBalanov.theorem_2_1_mod_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_mod_actionKernel

#check KushkuleyBalanov.corollary_2_5_of_dim
/-- info: 'KushkuleyBalanov.corollary_2_5_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5_of_dim

#check KushkuleyBalanov.corollary_2_5
/-- info: 'KushkuleyBalanov.corollary_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5

#check KushkuleyBalanov.corollary_2_6_of_dim
/-- info: 'KushkuleyBalanov.corollary_2_6_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6_of_dim

#check KushkuleyBalanov.corollary_2_6
/-- info: 'KushkuleyBalanov.corollary_2_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6

-- KushkuleyBalanov.Chapter2.PrincipalTopological

#check KushkuleyBalanov.dim_nonprincipal
/-- info: 'KushkuleyBalanov.dim_nonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.dim_nonprincipal

#check KushkuleyBalanov.corollary_2_5_topological_kernel
/-- info: 'KushkuleyBalanov.corollary_2_5_topological_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5_topological_kernel

#check KushkuleyBalanov.corollary_2_5_topological
/-- info: 'KushkuleyBalanov.corollary_2_5_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5_topological

#check KushkuleyBalanov.corollary_2_6_topological_kernel
/-- info: 'KushkuleyBalanov.corollary_2_6_topological_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6_topological_kernel

#check KushkuleyBalanov.corollary_2_6_topological
/-- info: 'KushkuleyBalanov.corollary_2_6_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6_topological

#check KushkuleyBalanov.corollary_2_5_finiteSubgroupModulus
/-- info: 'KushkuleyBalanov.corollary_2_5_finiteSubgroupModulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5_finiteSubgroupModulus

#check KushkuleyBalanov.corollary_2_5_eq_of_unbounded
/-- info: 'KushkuleyBalanov.corollary_2_5_eq_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_5_eq_of_unbounded

#check KushkuleyBalanov.corollary_2_6_finiteSubgroupModulus
/-- info: 'KushkuleyBalanov.corollary_2_6_finiteSubgroupModulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6_finiteSubgroupModulus

#check KushkuleyBalanov.corollary_2_6_eq_zero_of_unbounded
/-- info: 'KushkuleyBalanov.corollary_2_6_eq_zero_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_6_eq_zero_of_unbounded

-- KushkuleyBalanov.Chapter2.Reflection

#check KushkuleyBalanov.ReflectionGroup

#check KushkuleyBalanov.reflectionAction

#check KushkuleyBalanov.reflectionAction_apply
/-- info: 'KushkuleyBalanov.reflectionAction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.reflectionAction_apply

#check KushkuleyBalanov.continuous_reflectionAction
/-- info: 'KushkuleyBalanov.continuous_reflectionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.continuous_reflectionAction

#check KushkuleyBalanov.reflectionFixed

#check KushkuleyBalanov.reflectionFixed_eq
/-- info: 'KushkuleyBalanov.reflectionFixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.reflectionFixed_eq

#check KushkuleyBalanov.reflectionAction_fixed
/-- info: 'KushkuleyBalanov.reflectionAction_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.reflectionAction_fixed

#check KushkuleyBalanov.nonempty_circle_orientation
/-- info: 'KushkuleyBalanov.nonempty_circle_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.nonempty_circle_orientation

#check KushkuleyBalanov.example_2_1
/-- info: 'KushkuleyBalanov.example_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_2_1

#check KushkuleyBalanov.example_2_1_not_congruent
/-- info: 'KushkuleyBalanov.example_2_1_not_congruent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_2_1_not_congruent

-- KushkuleyBalanov.Chapter2.Reverse

#check KushkuleyBalanov.corollary_2_7_dimension
/-- info: 'KushkuleyBalanov.corollary_2_7_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_7_dimension

#check KushkuleyBalanov.corollary_2_1
/-- info: 'KushkuleyBalanov.corollary_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_1

#check KushkuleyBalanov.corollary_2_1_free
/-- info: 'KushkuleyBalanov.corollary_2_1_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_1_free

#check KushkuleyBalanov.degree_mul_degree_modEq_one
/-- info: 'KushkuleyBalanov.degree_mul_degree_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_mul_degree_modEq_one

#check KushkuleyBalanov.corollary_2_7_finite
/-- info: 'KushkuleyBalanov.corollary_2_7_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_7_finite

#check KushkuleyBalanov.isCoprime_degree_of_free_subgroup
/-- info: 'KushkuleyBalanov.isCoprime_degree_of_free_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isCoprime_degree_of_free_subgroup

#check KushkuleyBalanov.corollary_2_7_infinite
/-- info: 'KushkuleyBalanov.corollary_2_7_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_7_infinite

#check KushkuleyBalanov.corollary_2_7
/-- info: 'KushkuleyBalanov.corollary_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_7

#check KushkuleyBalanov.corollary_2_8_of_free_subgroup
/-- info: 'KushkuleyBalanov.corollary_2_8_of_free_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_8_of_free_subgroup

-- KushkuleyBalanov.Chapter2.Section1

#check KushkuleyBalanov.lemma_2_1
/-- info: 'KushkuleyBalanov.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_1

#check KushkuleyBalanov.EquivariantlyHomotopicOn

#check KushkuleyBalanov.nonfreeSet

#check KushkuleyBalanov.isClosed_nonfreeSet
/-- info: 'KushkuleyBalanov.isClosed_nonfreeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_nonfreeSet

#check KushkuleyBalanov.nonfreeSet_invariant
/-- info: 'KushkuleyBalanov.nonfreeSet_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.nonfreeSet_invariant

#check KushkuleyBalanov.EquivariantlyHomotopicOn.mono
/-- info: 'KushkuleyBalanov.EquivariantlyHomotopicOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.EquivariantlyHomotopicOn.mono

#check KushkuleyBalanov.theorem_2_1_prime
/-- info: 'KushkuleyBalanov.theorem_2_1_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime

#check KushkuleyBalanov.theorem_2_1
/-- info: 'KushkuleyBalanov.theorem_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1

#check KushkuleyBalanov.finite_subgroup_card_dvd_degree_sub
/-- info: 'KushkuleyBalanov.finite_subgroup_card_dvd_degree_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.finite_subgroup_card_dvd_degree_sub

-- KushkuleyBalanov.Chapter2.Section2

#check KushkuleyBalanov.corollary_2_4_finite
/-- info: 'KushkuleyBalanov.corollary_2_4_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4_finite

#check KushkuleyBalanov.corollary_2_4_infinite
/-- info: 'KushkuleyBalanov.corollary_2_4_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4_infinite

#check KushkuleyBalanov.corollary_2_4
/-- info: 'KushkuleyBalanov.corollary_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4

#check KushkuleyBalanov.corollary_2_4_free
/-- info: 'KushkuleyBalanov.corollary_2_4_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4_free

#check KushkuleyBalanov.corollary_2_4_of_eq
/-- info: 'KushkuleyBalanov.corollary_2_4_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4_of_eq

-- KushkuleyBalanov.Chapter2.SubgroupComparison

#check KushkuleyBalanov.eq_one_of_principal_of_countable_conjugacy
/-- info: 'KushkuleyBalanov.eq_one_of_principal_of_countable_conjugacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.eq_one_of_principal_of_countable_conjugacy

#check KushkuleyBalanov.corollary_2_9_of_no_torsion
/-- info: 'KushkuleyBalanov.corollary_2_9_of_no_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_of_no_torsion

#check KushkuleyBalanov.corollary_2_9_of_embedding
/-- info: 'KushkuleyBalanov.corollary_2_9_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_of_embedding

#check KushkuleyBalanov.corollary_2_9_abelian
/-- info: 'KushkuleyBalanov.corollary_2_9_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_abelian

#check KushkuleyBalanov.corollary_2_9_abelian_eq
/-- info: 'KushkuleyBalanov.corollary_2_9_abelian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_abelian_eq

#check KushkuleyBalanov.corollary_2_9_countable_conjugacy
/-- info: 'KushkuleyBalanov.corollary_2_9_countable_conjugacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_countable_conjugacy

-- KushkuleyBalanov.Chapter2.Subgroups

#check KushkuleyBalanov.lemma_2_3
/-- info: 'KushkuleyBalanov.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_3

#check KushkuleyBalanov.lemma_2_4
/-- info: 'KushkuleyBalanov.lemma_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_4

-- KushkuleyBalanov.Chapter2.Topological

#check KushkuleyBalanov.lemma_2_2_topological
/-- info: 'KushkuleyBalanov.lemma_2_2_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_2_2_topological

#check KushkuleyBalanov.theorem_2_1_prime_topological
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_topological

#check KushkuleyBalanov.theorem_2_1_topological
/-- info: 'KushkuleyBalanov.theorem_2_1_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_topological

#check KushkuleyBalanov.finite_subgroup_card_dvd_topological
/-- info: 'KushkuleyBalanov.finite_subgroup_card_dvd_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.finite_subgroup_card_dvd_topological

#check KushkuleyBalanov.corollary_2_4_topological
/-- info: 'KushkuleyBalanov.corollary_2_4_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_4_topological

-- KushkuleyBalanov.Chapter2.Torus

#check KushkuleyBalanov.torusPower

#check KushkuleyBalanov.torusPower_free_action
/-- info: 'KushkuleyBalanov.torusPower_free_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.torusPower_free_action

#check KushkuleyBalanov.torusPower_congruence_iff
/-- info: 'KushkuleyBalanov.torusPower_congruence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.torusPower_congruence_iff

#check KushkuleyBalanov.degree_torusPower
/-- info: 'KushkuleyBalanov.degree_torusPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_torusPower

#check KushkuleyBalanov.example_2_3
/-- info: 'KushkuleyBalanov.example_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_2_3

#check KushkuleyBalanov.example_2_3_not_congruent
/-- info: 'KushkuleyBalanov.example_2_3_not_congruent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_2_3_not_congruent

-- KushkuleyBalanov.Chapter2.TorusComparison

#check KushkuleyBalanov.corollary_2_3
/-- info: 'KushkuleyBalanov.corollary_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_3

-- KushkuleyBalanov.Chapter2.Translation

#check KushkuleyBalanov.compactifiedLineCircle

#check KushkuleyBalanov.example_2_2
/-- info: 'KushkuleyBalanov.example_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_2_2
