module

import TopComb.SubgroupComplexesWebb.Overview

/-! Subgroup complexes, second part: the orbit space of the complex of `p`-subgroups, Webb's theorem
and his formula for group cohomology, Quillen's theorem on solvable groups, and the homotopy
complementation formula for fixed points. Each `#print axioms` is guarded to list at most Lean's
three standard axioms. -/

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_radicalPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_radicalPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_radicalPSubgroupPoset

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_of_partner
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_of_partner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_of_partner

#check @TopComb.SubgroupComplexes.nonempty_homotopyEquiv_orbitSpace_faceOrbits
/--
info: 'TopComb.SubgroupComplexes.nonempty_homotopyEquiv_orbitSpace_faceOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_homotopyEquiv_orbitSpace_faceOrbits

#check @TopComb.SubgroupComplexes.exists_partial_contraction
/--
info: 'TopComb.SubgroupComplexes.exists_partial_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_partial_contraction

#check @TopComb.SubgroupComplexes.exists_contraction_modulo_trace
/--
info: 'TopComb.SubgroupComplexes.exists_contraction_modulo_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_contraction_modulo_trace

#check @TopComb.SubgroupComplexes.isPermComplex_chainBoundary
/--
info: 'TopComb.SubgroupComplexes.isPermComplex_chainBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isPermComplex_chainBoundary

#check @TopComb.SubgroupComplexes.isFixedAcyclic_chainBoundary
/--
info: 'TopComb.SubgroupComplexes.isFixedAcyclic_chainBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isFixedAcyclic_chainBoundary

#check @TopComb.SubgroupComplexes.hasFiniteExchange_of_isArtinianRing
/--
info: 'TopComb.SubgroupComplexes.hasFiniteExchange_of_isArtinianRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.hasFiniteExchange_of_isArtinianRing

#check @TopComb.SubgroupComplexes.hasFiniteExchange_of_isAdicComplete
/--
info: 'TopComb.SubgroupComplexes.hasFiniteExchange_of_isAdicComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.hasFiniteExchange_of_isAdicComplete

#check @TopComb.SubgroupComplexes.exists_iso_biprod_projective_contractible
/--
info: 'TopComb.SubgroupComplexes.exists_iso_biprod_projective_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_iso_biprod_projective_contractible

#check @TopComb.SubgroupComplexes.exists_iso_biprod_projective_permComplex
/--
info: 'TopComb.SubgroupComplexes.exists_iso_biprod_projective_permComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_iso_biprod_projective_permComplex

#check @TopComb.SubgroupComplexes.exists_homotopy_zero_factor_projective_posetChainComplex
/--
info: 'TopComb.SubgroupComplexes.exists_homotopy_zero_factor_projective_posetChainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_homotopy_zero_factor_projective_posetChainComplex

#check @TopComb.SubgroupComplexes.exists_homotopy_map_posetChainComplex_zero
/--
info: 'TopComb.SubgroupComplexes.exists_homotopy_map_posetChainComplex_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_homotopy_map_posetChainComplex_zero

#check @TopComb.SubgroupComplexes.exists_iso_biprod_projective_posetChainComplex
/--
info: 'TopComb.SubgroupComplexes.exists_iso_biprod_projective_posetChainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_iso_biprod_projective_posetChainComplex

#check @TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset

#check @TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset_padicInt
/--
info: 'TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset_padicInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset_padicInt

#check @TopComb.SubgroupComplexes.nonempty_iso_even_odd
/--
info: 'TopComb.SubgroupComplexes.nonempty_iso_even_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.nonempty_iso_even_odd

#check @TopComb.SubgroupComplexes.exists_projective_iso_even_odd
/--
info: 'TopComb.SubgroupComplexes.exists_projective_iso_even_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_projective_iso_even_odd

#check @TopComb.SubgroupComplexes.exists_projective_iso_even_odd_pSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.exists_projective_iso_even_odd_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.exists_projective_iso_even_odd_pSubgroupPoset

#check @TopComb.SubgroupComplexes.natCard_dvd_finrank_of_projective
/--
info: 'TopComb.SubgroupComplexes.natCard_dvd_finrank_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.natCard_dvd_finrank_of_projective

#check @TopComb.SubgroupComplexes.natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints
/--
info: 'TopComb.SubgroupComplexes.natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints

#check @TopComb.SubgroupComplexes.cohomologyInto_projective
/--
info: 'TopComb.SubgroupComplexes.cohomologyInto_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.cohomologyInto_projective

#check @TopComb.SubgroupComplexes.finrank_cohomologyInto_permRep
/--
info: 'TopComb.SubgroupComplexes.finrank_cohomologyInto_permRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.finrank_cohomologyInto_permRep

#check @TopComb.SubgroupComplexes.sum_neg_one_pow_mul_chainStabilizerDim
/--
info: 'TopComb.SubgroupComplexes.sum_neg_one_pow_mul_chainStabilizerDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.sum_neg_one_pow_mul_chainStabilizerDim

#check @TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum
/--
info: 'TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum

#check @TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum_pSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum_pSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum_pSubgroupPoset

#check @TopComb.SubgroupComplexes.hasTopCycle_of_faithful
/--
info: 'TopComb.SubgroupComplexes.hasTopCycle_of_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.hasTopCycle_of_faithful

#check @TopComb.SubgroupComplexes.hasNonzeroHomology_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.hasNonzeroHomology_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.hasNonzeroHomology_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.not_isZero_singularHomology_elementaryPSubgroupPoset
/--
info: 'TopComb.SubgroupComplexes.not_isZero_singularHomology_elementaryPSubgroupPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.not_isZero_singularHomology_elementaryPSubgroupPoset

#check @TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset_iff
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset_iff

#check @TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset_iff
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset_iff

#check @TopComb.SubgroupComplexes.isEquivariantlyContractible_subgroupLattice
/--
info: 'TopComb.SubgroupComplexes.isEquivariantlyContractible_subgroupLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.isEquivariantlyContractible_subgroupLattice

#check @TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_subgroupLattice
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_subgroupLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_subgroupLattice

#check @TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset_perm
/--
info: 'TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset_perm

#check @TopComb.SubgroupComplexes.not_contractibleSpace_pSubgroupPoset_perm_three
/--
info: 'TopComb.SubgroupComplexes.not_contractibleSpace_pSubgroupPoset_perm_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupComplexes.not_contractibleSpace_pSubgroupPoset_perm_three

#check @TopComb.isEquivariantlyContractible_not_isCompl
/--
info: 'TopComb.isEquivariantlyContractible_not_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyContractible_not_isCompl

#check @TopComb.isEquivariantlyContractible_properPart
/--
info: 'TopComb.isEquivariantlyContractible_properPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyContractible_properPart

#check @TopComb.contractibleSpace_fixedPoints_of_forall_not_isCompl
/--
info: 'TopComb.contractibleSpace_fixedPoints_of_forall_not_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fixedPoints_of_forall_not_isCompl

#check @TopComb.nonempty_homotopyEquiv_fixedPoints_wedge_isCompl
/--
info: 'TopComb.nonempty_homotopyEquiv_fixedPoints_wedge_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_fixedPoints_wedge_isCompl
