module

import TopComb.WreathSquare.ElementaryAbelianComplement
import TopComb.WreathSquare.SylowGroupCohomology

/-! # Axiom audit of the library: the iterated wreath products and the epicycles of `ℝ^∞`

Prints the statements on the contractible space `Pe(ℝ^∞, 2^m)` with the free action of the iterated
wreath product `𝒮_m` of `ℤ/2`, on `𝒮_m` as a Sylow 2-subgroup of `Sym(2^m)`, on the injectivity of
the restriction `H*(Sym(2^m); 𝔽₂) → H*(𝒮_m; 𝔽₂)`, on the detection by elementary abelian subgroups,
on the restriction `H*(𝒮_m; 𝔽₂) → H*((ℤ/2)^m; 𝔽₂)`, and on the comparison with the spaces built of
finite dimensional spheres. Checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquareInfinite.lean`. -/

/-! ### The space `ℝ^∞` and its unit sphere -/

#check @TopComb.InfiniteSphere.isQuotientCoveringMap_projection
/-- info: 'TopComb.InfiniteSphere.isQuotientCoveringMap_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteSphere.isQuotientCoveringMap_projection

#check @TopComb.InfiniteConfiguration.isQuotientCoveringMap_quotientMk
/-- info: 'TopComb.InfiniteConfiguration.isQuotientCoveringMap_quotientMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteConfiguration.isQuotientCoveringMap_quotientMk

/-! ### Restriction in mod-2 cohomology -/

#check @TopComb.GroupCohomologyTwo.pull_freeModelEquiv
/-- info: 'TopComb.GroupCohomologyTwo.pull_freeModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.pull_freeModelEquiv

#check @TopComb.GroupCohomologyTwo.groupRes_conj
/-- info: 'TopComb.GroupCohomologyTwo.groupRes_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.groupRes_conj

#check @TopComb.GroupCohomologyTwo.pull_injective_of_odd_index
/-- info: 'TopComb.GroupCohomologyTwo.pull_injective_of_odd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.pull_injective_of_odd_index

#check @TopComb.GroupCohomologyTwo.groupRes_injective_of_odd_index
/-- info: 'TopComb.GroupCohomologyTwo.groupRes_injective_of_odd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.groupRes_injective_of_odd_index

#check @TopComb.GroupCohomologyTwo.groupRes_sylow_injective
/-- info: 'TopComb.GroupCohomologyTwo.groupRes_sylow_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.groupRes_sylow_injective

/-! ### Infinite wreath squares -/

#check @TopComb.InfiniteWreathSquare.isQuotientCoveringMap_wreath
/-- info: 'TopComb.InfiniteWreathSquare.isQuotientCoveringMap_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.isQuotientCoveringMap_wreath

#check @TopComb.InfiniteWreathSquare.bijective_pull_ofFinite
/-- info: 'TopComb.InfiniteWreathSquare.bijective_pull_ofFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.bijective_pull_ofFinite

#check @TopComb.InfiniteWreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal
/-- info: 'TopComb.InfiniteWreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal

/-! ### The Sylow 2-subgroup -/

#check @TopComb.WreathTower.sylowHom_pair_inl
/-- info: 'TopComb.WreathTower.sylowHom_pair_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sylowHom_pair_inl

#check @TopComb.WreathTower.sylowHom_swap_inl
/-- info: 'TopComb.WreathTower.sylowHom_swap_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sylowHom_swap_inl

#check @TopComb.WreathTower.sylowHom_injective
/-- info: 'TopComb.WreathTower.sylowHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sylowHom_injective

#check @TopComb.WreathTower.odd_index_range_sylowHom
/-- info: 'TopComb.WreathTower.odd_index_range_sylowHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_index_range_sylowHom

#check @TopComb.WreathTower.iteratedWreathSylow
/-- info: 'TopComb.WreathTower.iteratedWreathSylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.iteratedWreathSylow

/-! ### The epicycles of `ℝ^∞` -/

#check @TopComb.WreathTower.contractibleSpace_infiniteSphereProduct
/-- info: 'TopComb.WreathTower.contractibleSpace_infiniteSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.contractibleSpace_infiniteSphereProduct

#check @TopComb.WreathTower.isQuotientCoveringMap_infiniteOrbitProj
/-- info: 'TopComb.WreathTower.isQuotientCoveringMap_infiniteOrbitProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isQuotientCoveringMap_infiniteOrbitProj

#check @TopComb.WreathTower.isFreeAction_infiniteSphereProduct
/-- info: 'TopComb.WreathTower.isFreeAction_infiniteSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isFreeAction_infiniteSphereProduct

#check @TopComb.WreathTower.epicycles_smul
/-- info: 'TopComb.WreathTower.epicycles_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.epicycles_smul

#check @TopComb.WreathTower.groupRes_sylowHom_injective
/-- info: 'TopComb.WreathTower.groupRes_sylowHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.groupRes_sylowHom_injective

#check @TopComb.WreathTower.pull_orbitEpicycles_injective
/-- info: 'TopComb.WreathTower.pull_orbitEpicycles_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pull_orbitEpicycles_injective

/-! ### Detection -/

#check @TopComb.GroupCohomologyTwo.eq_zero_of_groupRes_wreath
/-- info: 'TopComb.GroupCohomologyTwo.eq_zero_of_groupRes_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.eq_zero_of_groupRes_wreath

#check @TopComb.GroupCohomologyTwo.DetectedByElementaryAbelian.wreath
/-- info: 'TopComb.GroupCohomologyTwo.DetectedByElementaryAbelian.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.DetectedByElementaryAbelian.wreath

#check @TopComb.GroupCohomologyTwo.detected_iteratedWreath
/-- info: 'TopComb.GroupCohomologyTwo.detected_iteratedWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.detected_iteratedWreath

#check @TopComb.GroupCohomologyTwo.detected_perm
/-- info: 'TopComb.GroupCohomologyTwo.detected_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.detected_perm

#check @TopComb.GroupCohomologyTwo.detected_perm_of_finite
/-- info: 'TopComb.GroupCohomologyTwo.detected_perm_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.detected_perm_of_finite

#check @TopComb.WreathTower.bijective_elementary_apply
/-- info: 'TopComb.WreathTower.bijective_elementary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bijective_elementary_apply

#check @TopComb.WreathTower.eq_zero_of_groupRes_perm_two_pow
/-- info: 'TopComb.WreathTower.eq_zero_of_groupRes_perm_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_zero_of_groupRes_perm_two_pow

#check @TopComb.WreathTower.eq_zero_of_groupRes_iteratedWreath
/-- info: 'TopComb.WreathTower.eq_zero_of_groupRes_iteratedWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_zero_of_groupRes_iteratedWreath

/-! ### Example -/

#check @TopComb.GroupCohomologyTwo.exists_firstClass_mul_power
/-- info: 'TopComb.GroupCohomologyTwo.exists_firstClass_mul_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.exists_firstClass_mul_power

#check @TopComb.WreathTower.eq_zero_of_groupRes_elementaryHom_of_le
/-- info: 'TopComb.WreathTower.eq_zero_of_groupRes_elementaryHom_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_zero_of_groupRes_elementaryHom_of_le

#check @TopComb.WreathTower.exists_ne_zero_of_groupRes_eq_zero
/-- info: 'TopComb.WreathTower.exists_ne_zero_of_groupRes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_ne_zero_of_groupRes_eq_zero

/-! ### Comparison with the finite spheres -/

#check @TopComb.Height.bijective_pull_prodMap
/-- info: 'TopComb.Height.bijective_pull_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.bijective_pull_prodMap

#check @TopComb.WreathTower.bijective_pull_toInfinite
/-- info: 'TopComb.WreathTower.bijective_pull_toInfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bijective_pull_toInfinite

#check @TopComb.WreathTower.wreathCohomologyEquiv
/-- info: 'TopComb.WreathTower.wreathCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.wreathCohomologyEquiv

/-! ### Group cohomology -/

#check @TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylow_injective
/-- info: 'TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylow_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylow_injective

#check @TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylowHom_injective
/-- info: 'TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylowHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.cohomologyTwoRes_sylowHom_injective

#check @TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_iteratedWreath
/-- info: 'TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_iteratedWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_iteratedWreath

#check @TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm
/-- info: 'TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm

#check @TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm_two_pow
/-- info: 'TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.eq_zero_of_cohomologyTwoRes_perm_two_pow

#check @TopComb.GroupCohomologyTwo.groupRes_normalizer
/-- info: 'TopComb.GroupCohomologyTwo.groupRes_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomologyTwo.groupRes_normalizer

/-! ### The restriction to the regular elementary abelian subgroup -/

#check @TopComb.Height.powerHom
/-- info: 'TopComb.Height.powerHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.powerHom

#check @TopComb.Height.powerHom_mul_eq_zero
/-- info: 'TopComb.Height.powerHom_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.powerHom_mul_eq_zero

#check @TopComb.InfiniteWreathSquare.pull_ofFinite_powerOp
/-- info: 'TopComb.InfiniteWreathSquare.pull_ofFinite_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pull_ofFinite_powerOp

#check @TopComb.InfiniteWreathSquare.pullRing_diagonal_powerOp
/-- info: 'TopComb.InfiniteWreathSquare.pullRing_diagonal_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pullRing_diagonal_powerOp

#check @TopComb.InfiniteWreathSquare.pullRing_diagonal_mem_adjoin
/-- info: 'TopComb.InfiniteWreathSquare.pullRing_diagonal_mem_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pullRing_diagonal_mem_adjoin

#check @TopComb.normSubst_flagProduct
/-- info: 'TopComb.normSubst_flagProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSubst_flagProduct

#check @TopComb.WreathTower.isQuotientCoveringMap_elementaryProj
/-- info: 'TopComb.WreathTower.isQuotientCoveringMap_elementaryProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isQuotientCoveringMap_elementaryProj

#check @TopComb.WreathTower.torusEquiv
/-- info: 'TopComb.WreathTower.torusEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.torusEquiv

#check @TopComb.WreathTower.pull_toTower_freeModelEquiv
/-- info: 'TopComb.WreathTower.pull_toTower_freeModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pull_toTower_freeModelEquiv

#check @TopComb.WreathTower.elementaryRestriction_infiniteGen
/-- info: 'TopComb.WreathTower.elementaryRestriction_infiniteGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.elementaryRestriction_infiniteGen

#check @TopComb.WreathTower.range_elementaryRestriction
/-- info: 'TopComb.WreathTower.range_elementaryRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.range_elementaryRestriction

#check @TopComb.WreathTower.infiniteGenEquiv
/-- info: 'TopComb.WreathTower.infiniteGenEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteGenEquiv

#check @TopComb.WreathTower.isCompl_ker_elementaryRestriction
/-- info: 'TopComb.WreathTower.isCompl_ker_elementaryRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isCompl_ker_elementaryRestriction

#check @TopComb.WreathTower.exists_infiniteGen_zero_mul_ne_zero
/-- info: 'TopComb.WreathTower.exists_infiniteGen_zero_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_infiniteGen_zero_mul_ne_zero

#check @TopComb.WreathTower.prod_infiniteGen_mul_eq_zero
/-- info: 'TopComb.WreathTower.prod_infiniteGen_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.prod_infiniteGen_mul_eq_zero

#check @TopComb.WreathTower.prod_infiniteGen_mul_mem_adjoin
/-- info: 'TopComb.WreathTower.prod_infiniteGen_mul_mem_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.prod_infiniteGen_mul_mem_adjoin

#check @TopComb.WreathTower.elementaryRestriction_eq_zero_of_mem_complement
/-- info: 'TopComb.WreathTower.elementaryRestriction_eq_zero_of_mem_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.elementaryRestriction_eq_zero_of_mem_complement
