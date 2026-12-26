module

import TopComb.SubgroupComplexes.Main

/-! Subgroup complexes: posets of `p`-subgroups, Brown's theorem on the Euler characteristic, the
general linear groups, solvable groups, subgroup lattices and coset posets. Each `#print axioms` is
guarded to list at most Lean's three standard axioms. -/

#check @TopComb.exists_equivariantHomotopyEquiv_orderComplexMap
/--
info: 'TopComb.exists_equivariantHomotopyEquiv_orderComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopyEquiv_orderComplexMap

#check @TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_le
/--
info: 'TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_le

#check @TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_ge
/--
info: 'TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_ge

#check @TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.isEquivariantlyContractible_pSubgroupPoset_iff
/--
info: 'TopComb.SubgroupComplexes.isEquivariantlyContractible_pSubgroupPoset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isEquivariantlyContractible_pSubgroupPoset_iff

#check @TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset

#check @TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_radicalPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_radicalPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_radicalPSubgroupPoset

#check @TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex
/--
info: 'TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_pSubgroupPoset_prod
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_pSubgroupPoset_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_pSubgroupPoset_prod

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_elementaryPSubgroupPoset_prod
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_elementaryPSubgroupPoset_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_elementaryPSubgroupPoset_prod

#check @TopComb.natCard_dvd_eulerChar_orderComplex_sub_one
/--
info: 'TopComb.natCard_dvd_eulerChar_orderComplex_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_dvd_eulerChar_orderComplex_sub_one

#check @TopComb.SubgroupComplexes.dvd_eulerChar_pSubgroupPoset_sub_one
/--
info: 'TopComb.SubgroupComplexes.dvd_eulerChar_pSubgroupPoset_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_eulerChar_pSubgroupPoset_sub_one

#check @TopComb.SubgroupComplexes.dvd_eulerChar_elementaryPSubgroupPoset_sub_one
/--
info: 'TopComb.SubgroupComplexes.dvd_eulerChar_elementaryPSubgroupPoset_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.dvd_eulerChar_elementaryPSubgroupPoset_sub_one

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_primeOrderSubgroups
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_primeOrderSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_primeOrderSubgroups

#check @TopComb.SubgroupComplexes.natCard_primeOrderSubgroups_modEq_one
/--
info: 'TopComb.SubgroupComplexes.natCard_primeOrderSubgroups_modEq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.natCard_primeOrderSubgroups_modEq_one

#check @TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_of_stabilizers
/--
info: 'TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_of_stabilizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_of_stabilizers

#check @TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_generalLinear
/--
info: 'TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_generalLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_generalLinear

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereWedge_generalLinear
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereWedge_generalLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereWedge_generalLinear

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_matrix
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_matrix

#check @TopComb.SubgroupComplexes.isConnBelow_elementaryAbove
/--
info: 'TopComb.SubgroupComplexes.isConnBelow_elementaryAbove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isConnBelow_elementaryAbove

#check @TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_properPart_subgroup
/--
info: 'TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_properPart_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_properPart_subgroup

#check @TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset_semidirectProduct
/--
info: 'TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset_semidirectProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset_semidirectProduct

#check @TopComb.SubgroupComplexes.exists_isChiefSeries
/--
info: 'TopComb.SubgroupComplexes.exists_isChiefSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_isChiefSeries

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_subgroupLattice
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_subgroupLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_subgroupLattice

#check @TopComb.SubgroupComplexes.contractibleSpace_subgroupLattice
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_subgroupLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_subgroupLattice

#check @TopComb.SubgroupComplexes.mu_bot_top_subgroup
/--
info: 'TopComb.SubgroupComplexes.mu_bot_top_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.mu_bot_top_subgroup

#check @TopComb.SubgroupComplexes.reducedEulerChar_properCosets
/--
info: 'TopComb.SubgroupComplexes.reducedEulerChar_properCosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.reducedEulerChar_properCosets

#check @TopComb.SubgroupComplexes.natCard_generating
/--
info: 'TopComb.SubgroupComplexes.natCard_generating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.natCard_generating

#check @TopComb.SubgroupComplexes.zetaSum_natCast
/--
info: 'TopComb.SubgroupComplexes.zetaSum_natCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.zetaSum_natCast

#check @TopComb.SubgroupComplexes.reducedEulerChar_properCosets_eq_zetaSum
/--
info: 'TopComb.SubgroupComplexes.reducedEulerChar_properCosets_eq_zetaSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.reducedEulerChar_properCosets_eq_zetaSum

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets_of_prime_card
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets_of_prime_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets_of_prime_card

#check @TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow

#check @TopComb.hasSphereMatching_map_iff
/--
info: 'TopComb.hasSphereMatching_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSphereMatching_map_iff

#check @TopComb.HasSpherePosetMatching.union
/--
info: 'TopComb.HasSpherePosetMatching.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSpherePosetMatching.union

#check @TopComb.HasSpherePosetMatching.of_complements
/--
info: 'TopComb.HasSpherePosetMatching.of_complements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSpherePosetMatching.of_complements

#check @TopComb.HasSpherePosetMatching.of_chain
/--
info: 'TopComb.HasSpherePosetMatching.of_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSpherePosetMatching.of_chain
