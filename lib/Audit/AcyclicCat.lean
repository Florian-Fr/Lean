import TopComb.AcyclicCat.Examples
import TopComb.AcyclicCat.Intervals
import TopComb.AcyclicCat.Link

/-! # Axiom audit of acyclic categories

Prints the main results of `AcyclicCat/Defs.lean`, `Nerve.lean`, `Stack.lean`, `Link.lean`,
`Intervals.lean` and `Examples.lean` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean -DwarningAsError=true
Audit/AcyclicCat.lean`. -/

#check TopComb.IsAcyclicCat
/--
info: 'TopComb.IsAcyclicCat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicCat

#check TopComb.AcyclicCat.eq_eqToHom
/--
info: 'TopComb.AcyclicCat.eq_eqToHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.eq_eqToHom

#check TopComb.AcyclicCat.identities_iff
/--
info: 'TopComb.AcyclicCat.identities_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.identities_iff

#check TopComb.AcyclicCat.identities_iff_eqToHom
/--
info: 'TopComb.AcyclicCat.identities_iff_eqToHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.identities_iff_eqToHom

#check TopComb.AcyclicCat.skeletal
/--
info: 'TopComb.AcyclicCat.skeletal' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.skeletal

#check TopComb.AcyclicCat.isAcyclicCat_iff_skeletal
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_iff_skeletal' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_iff_skeletal

#check TopComb.AcyclicCat.isAcyclicCat_iff_identities
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_iff_identities' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_iff_identities

#check TopComb.AcyclicCat.isAcyclicCat_iff_ne
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_iff_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_iff_ne

#check TopComb.AcyclicCat.isAcyclicCat_of_faithful
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_of_faithful' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_of_faithful

#check TopComb.AcyclicCat.instOfPartialOrder
/--
info: 'TopComb.AcyclicCat.instOfPartialOrder' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.instOfPartialOrder

#check TopComb.AcyclicCat.functor_eq_of_iso
/--
info: 'TopComb.AcyclicCat.functor_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.functor_eq_of_iso

#check TopComb.AcyclicCat.isIso_of_isEquivalence
/--
info: 'TopComb.AcyclicCat.isIso_of_isEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_of_isEquivalence

#check TopComb.AcyclicCat.functor_comp_inverse
/--
info: 'TopComb.AcyclicCat.functor_comp_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.functor_comp_inverse

#check TopComb.AcyclicCat.inverse_comp_functor
/--
info: 'TopComb.AcyclicCat.inverse_comp_functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.inverse_comp_functor

#check TopComb.AcyclicCat.Objects.le_iff
/--
info: 'TopComb.AcyclicCat.Objects.le_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Objects.le_iff

#check TopComb.AcyclicCat.Objects.of_le_of
/--
info: 'TopComb.AcyclicCat.Objects.of_le_of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Objects.of_le_of

#check TopComb.AcyclicCat.Objects.of_lt_of
/--
info: 'TopComb.AcyclicCat.Objects.of_lt_of' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Objects.of_lt_of

#check TopComb.AcyclicCat.existsUnique_partialOrder
/--
info: 'TopComb.AcyclicCat.existsUnique_partialOrder' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_partialOrder

#check TopComb.AcyclicCat.Objects.le_of_of_le_of
/--
info: 'TopComb.AcyclicCat.Objects.le_of_of_le_of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Objects.le_of_of_le_of

#check TopComb.AcyclicCat.toObjects
/--
info: 'TopComb.AcyclicCat.toObjects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.toObjects

#check TopComb.AcyclicCat.toObjects_obj
/--
info: 'TopComb.AcyclicCat.toObjects_obj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.toObjects_obj

#check TopComb.AcyclicCat.existsUnique_toObjects_comp
/--
info: 'TopComb.AcyclicCat.existsUnique_toObjects_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_toObjects_comp

#check TopComb.AcyclicCat.isIso_toObjects_iff
/--
info: 'TopComb.AcyclicCat.isIso_toObjects_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_toObjects_iff

#check TopComb.AcyclicCat.objectsOrderIso
/--
info: 'TopComb.AcyclicCat.objectsOrderIso' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.objectsOrderIso

#check TopComb.AcyclicCat.functorEquivOrderHom
/--
info: 'TopComb.AcyclicCat.functorEquivOrderHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.functorEquivOrderHom

#check TopComb.AcyclicCat.isLinearExtension_iff
/--
info: 'TopComb.AcyclicCat.isLinearExtension_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isLinearExtension_iff

#check TopComb.AcyclicCat.exists_isLinearExtension
/--
info: 'TopComb.AcyclicCat.exists_isLinearExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_isLinearExtension

#check TopComb.AcyclicCat.IsLinearExtension.isAcyclicCat
/--
info: 'TopComb.AcyclicCat.IsLinearExtension.isAcyclicCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsLinearExtension.isAcyclicCat

#check TopComb.AcyclicCat.Indecomposable
/--
info: 'TopComb.AcyclicCat.Indecomposable' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Indecomposable

#check TopComb.AcyclicCat.IsGradedBy
/--
info: 'TopComb.AcyclicCat.IsGradedBy' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsGradedBy

#check TopComb.AcyclicCat.indecomposable_homOfLE_iff
/--
info: 'TopComb.AcyclicCat.indecomposable_homOfLE_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.indecomposable_homOfLE_iff

#check TopComb.AcyclicCat.isThin_of_hasBinaryProducts
/--
info: 'TopComb.AcyclicCat.isThin_of_hasBinaryProducts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isThin_of_hasBinaryProducts

#check TopComb.AcyclicCat.isThin_of_hasBinaryCoproducts
/--
info: 'TopComb.AcyclicCat.isThin_of_hasBinaryCoproducts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isThin_of_hasBinaryCoproducts

#check TopComb.AcyclicCat.mem_nonDegenerate_iff
/--
info: 'TopComb.AcyclicCat.mem_nonDegenerate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nonDegenerate_iff

#check TopComb.AcyclicCat.mem_nonDegenerate_iff_ne
/--
info: 'TopComb.AcyclicCat.mem_nonDegenerate_iff_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nonDegenerate_iff_ne

#check TopComb.AcyclicCat.mem_nonDegenerate_iff_strictMono
/--
info: 'TopComb.AcyclicCat.mem_nonDegenerate_iff_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nonDegenerate_iff_strictMono

#check TopComb.AcyclicCat.mem_nonDegenerate_iff_injective
/--
info: 'TopComb.AcyclicCat.mem_nonDegenerate_iff_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nonDegenerate_iff_injective

#check TopComb.AcyclicCat.instNonsingularNerve
/--
info: 'TopComb.AcyclicCat.instNonsingularNerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.instNonsingularNerve

#check TopComb.AcyclicCat.isAcyclicCat_of_nonsingular
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_of_nonsingular

#check TopComb.AcyclicCat.nonsingular_nerve_iff
/--
info: 'TopComb.AcyclicCat.nonsingular_nerve_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonsingular_nerve_iff

#check TopComb.AcyclicCat.nonDegenerateEquivChain
/--
info: 'TopComb.AcyclicCat.nonDegenerateEquivChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonDegenerateEquivChain

#check TopComb.AcyclicCat.δ_zero_map
/--
info: 'TopComb.AcyclicCat.δ_zero_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.δ_zero_map

#check TopComb.AcyclicCat.δ_last_map
/--
info: 'TopComb.AcyclicCat.δ_last_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.δ_last_map

#check TopComb.AcyclicCat.δ_succ_map_castSucc_succ
/--
info: 'TopComb.AcyclicCat.δ_succ_map_castSucc_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.δ_succ_map_castSucc_succ

#check TopComb.AcyclicCat.isThin_iff_range_injective
/--
info: 'TopComb.AcyclicCat.isThin_iff_range_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isThin_iff_range_injective

#check TopComb.AcyclicCat.AC.ofPartOrd
/--
info: 'TopComb.AcyclicCat.AC.ofPartOrd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.AC.ofPartOrd

#check TopComb.AcyclicCat.AC.nerveFunctor
/--
info: 'TopComb.AcyclicCat.AC.nerveFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.AC.nerveFunctor

#check TopComb.AcyclicCat.AC.nerveFunctor_obj
/--
info: 'TopComb.AcyclicCat.AC.nerveFunctor_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.AC.nerveFunctor_obj

#check TopComb.AcyclicCat.AC.nerveFunctor_map
/--
info: 'TopComb.AcyclicCat.AC.nerveFunctor_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.AC.nerveFunctor_map

#check TopComb.AcyclicCat.exists_le_facet_of_lt
/--
info: 'TopComb.AcyclicCat.exists_le_facet_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_le_facet_of_lt

#check TopComb.AcyclicCat.N_covBy_iff
/--
info: 'TopComb.AcyclicCat.N_covBy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.N_covBy_iff

#check TopComb.AcyclicCat.N_le_iff_reflTransGen
/--
info: 'TopComb.AcyclicCat.N_le_iff_reflTransGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.N_le_iff_reflTransGen

#check TopComb.AcyclicCat.N_isMin_iff
/--
info: 'TopComb.AcyclicCat.N_isMin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.N_isMin_iff

#check TopComb.AcyclicCat.bdEquiv
/--
info: 'TopComb.AcyclicCat.bdEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdEquiv

#check TopComb.AcyclicCat.bdOfObj
/--
info: 'TopComb.AcyclicCat.bdOfObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdOfObj

#check TopComb.AcyclicCat.bdOfObj_injective
/--
info: 'TopComb.AcyclicCat.bdOfObj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdOfObj_injective

#check TopComb.AcyclicCat.bd_isMin_iff
/--
info: 'TopComb.AcyclicCat.bd_isMin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bd_isMin_iff

#check TopComb.AcyclicCat.nerveNOrderIsoChains
/--
info: 'TopComb.AcyclicCat.nerveNOrderIsoChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveNOrderIsoChains

#check TopComb.AcyclicCat.exists_comp_eq_of_fullyFaithful
/--
info: 'TopComb.AcyclicCat.exists_comp_eq_of_fullyFaithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_comp_eq_of_fullyFaithful

#check TopComb.AcyclicCat.existsUnique_sum_functor
/--
info: 'TopComb.AcyclicCat.existsUnique_sum_functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_sum_functor

#check TopComb.AcyclicCat.fullyFaithfulInl
/--
info: 'TopComb.AcyclicCat.fullyFaithfulInl' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fullyFaithfulInl

#check TopComb.AcyclicCat.fullyFaithfulInr
/--
info: 'TopComb.AcyclicCat.fullyFaithfulInr' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fullyFaithfulInr

#check TopComb.AcyclicCat.comp_injective_of_faithful
/--
info: 'TopComb.AcyclicCat.comp_injective_of_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.comp_injective_of_faithful

#check TopComb.AcyclicCat.bijective_nerve_sum
/--
info: 'TopComb.AcyclicCat.bijective_nerve_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bijective_nerve_sum

#check TopComb.AcyclicCat.isAcyclicCat_join_iff
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_join_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_join_iff

#check TopComb.AcyclicCat.isTerminalRight
/--
info: 'TopComb.AcyclicCat.isTerminalRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isTerminalRight

#check TopComb.AcyclicCat.isInitialLeft
/--
info: 'TopComb.AcyclicCat.isInitialLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isInitialLeft

#check TopComb.AcyclicCat.joinToSumLex
/--
info: 'TopComb.AcyclicCat.joinToSumLex' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.joinToSumLex

#check TopComb.AcyclicCat.isIso_joinToSumLex
/--
info: 'TopComb.AcyclicCat.isIso_joinToSumLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_joinToSumLex

#check TopComb.AcyclicCat.over_ne_iff
/--
info: 'TopComb.AcyclicCat.over_ne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.over_ne_iff

#check TopComb.AcyclicCat.under_ne_iff
/--
info: 'TopComb.AcyclicCat.under_ne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.under_ne_iff

#check TopComb.AcyclicCat.overEquivIic
/--
info: 'TopComb.AcyclicCat.overEquivIic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.overEquivIic

#check TopComb.AcyclicCat.underEquivIci
/--
info: 'TopComb.AcyclicCat.underEquivIci' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underEquivIci

#check TopComb.AcyclicCat.belowEquivIio
/--
info: 'TopComb.AcyclicCat.belowEquivIio' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.belowEquivIio

#check TopComb.AcyclicCat.aboveEquivIoi
/--
info: 'TopComb.AcyclicCat.aboveEquivIoi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.aboveEquivIoi

#check TopComb.AcyclicCat.nerveDeletion
/--
info: 'TopComb.AcyclicCat.nerveDeletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveDeletion

#check TopComb.AcyclicCat.mem_nerveDeletion_iff
/--
info: 'TopComb.AcyclicCat.mem_nerveDeletion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nerveDeletion_iff

#check TopComb.AcyclicCat.nerveDeletionIso
/--
info: 'TopComb.AcyclicCat.nerveDeletionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveDeletionIso

#check TopComb.AcyclicCat.nerveDeletionIso_hom_ι
/--
info: 'TopComb.AcyclicCat.nerveDeletionIso_hom_ι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveDeletionIso_hom_ι

#check TopComb.AcyclicCat.heq_of_arrow_mk_eq
/--
info: 'TopComb.AcyclicCat.heq_of_arrow_mk_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.heq_of_arrow_mk_eq

#check TopComb.AcyclicCat.arrows
/--
info: 'TopComb.AcyclicCat.arrows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows

#check TopComb.AcyclicCat.vertices
/--
info: 'TopComb.AcyclicCat.vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.vertices

#check TopComb.AcyclicCat.id_mem_arrows_iff
/--
info: 'TopComb.AcyclicCat.id_mem_arrows_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.id_mem_arrows_iff

#check TopComb.AcyclicCat.id_mem_arrows
/--
info: 'TopComb.AcyclicCat.id_mem_arrows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.id_mem_arrows

#check TopComb.AcyclicCat.left_mem_vertices
/--
info: 'TopComb.AcyclicCat.left_mem_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.left_mem_vertices

#check TopComb.AcyclicCat.right_mem_vertices
/--
info: 'TopComb.AcyclicCat.right_mem_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.right_mem_vertices

#check TopComb.AcyclicCat.injective_simplex_obj
/--
info: 'TopComb.AcyclicCat.injective_simplex_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.injective_simplex_obj

#check TopComb.AcyclicCat.ncard_vertices
/--
info: 'TopComb.AcyclicCat.ncard_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ncard_vertices

#check TopComb.AcyclicCat.exists_mem_arrows
/--
info: 'TopComb.AcyclicCat.exists_mem_arrows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_mem_arrows

#check TopComb.AcyclicCat.eq_of_mem_arrows
/--
info: 'TopComb.AcyclicCat.eq_of_mem_arrows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.eq_of_mem_arrows

#check TopComb.AcyclicCat.bd_le_iff_arrows_subset
/--
info: 'TopComb.AcyclicCat.bd_le_iff_arrows_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bd_le_iff_arrows_subset

#check TopComb.AcyclicCat.arrows_injective
/--
info: 'TopComb.AcyclicCat.arrows_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows_injective

#check TopComb.AcyclicCat.exists_arrows_eq
/--
info: 'TopComb.AcyclicCat.exists_arrows_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_arrows_eq

#check TopComb.AcyclicCat.bdMap
/--
info: 'TopComb.AcyclicCat.bdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdMap

#check TopComb.AcyclicCat.dim_bdMap
/--
info: 'TopComb.AcyclicCat.dim_bdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.dim_bdMap

#check TopComb.AcyclicCat.arrows_bdMap
/--
info: 'TopComb.AcyclicCat.arrows_bdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows_bdMap

#check TopComb.AcyclicCat.vertices_bdMap
/--
info: 'TopComb.AcyclicCat.vertices_bdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.vertices_bdMap

#check TopComb.AcyclicCat.bdMap_mono
/--
info: 'TopComb.AcyclicCat.bdMap_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdMap_mono

#check TopComb.AcyclicCat.starFunctor
/--
info: 'TopComb.AcyclicCat.starFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starFunctor

#check TopComb.AcyclicCat.starFunctor_obj_eq_iff
/--
info: 'TopComb.AcyclicCat.starFunctor_obj_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starFunctor_obj_eq_iff

#check TopComb.AcyclicCat.starFunctor_reflects
/--
info: 'TopComb.AcyclicCat.starFunctor_reflects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starFunctor_reflects

#check TopComb.AcyclicCat.starMap
/--
info: 'TopComb.AcyclicCat.starMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starMap

#check TopComb.AcyclicCat.pt_mem_vertices_iff
/--
info: 'TopComb.AcyclicCat.pt_mem_vertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.pt_mem_vertices_iff

#check TopComb.AcyclicCat.below_mem_vertices_iff
/--
info: 'TopComb.AcyclicCat.below_mem_vertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.below_mem_vertices_iff

#check TopComb.AcyclicCat.above_mem_vertices_iff
/--
info: 'TopComb.AcyclicCat.above_mem_vertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.above_mem_vertices_iff

#check TopComb.AcyclicCat.starMap_le_iff
/--
info: 'TopComb.AcyclicCat.starMap_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starMap_le_iff

#check TopComb.AcyclicCat.IsStarLift.exists
/--
info: 'TopComb.AcyclicCat.IsStarLift.exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStarLift.exists

#check TopComb.AcyclicCat.IsStarLift.obj_eq
/--
info: 'TopComb.AcyclicCat.IsStarLift.obj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStarLift.obj_eq

#check TopComb.AcyclicCat.IsStarLift.exists_map
/--
info: 'TopComb.AcyclicCat.IsStarLift.exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStarLift.exists_map

#check TopComb.AcyclicCat.exists_starMap_eq
/--
info: 'TopComb.AcyclicCat.exists_starMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_starMap_eq

#check TopComb.AcyclicCat.starOrderIso
/--
info: 'TopComb.AcyclicCat.starOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starOrderIso

#check TopComb.AcyclicCat.coe_starOrderIso
/--
info: 'TopComb.AcyclicCat.coe_starOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.coe_starOrderIso

#check TopComb.AcyclicCat.linkInclusion
/--
info: 'TopComb.AcyclicCat.linkInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusion

#check TopComb.AcyclicCat.linkInclusion_obj_injective
/--
info: 'TopComb.AcyclicCat.linkInclusion_obj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusion_obj_injective

#check TopComb.AcyclicCat.linkInclusion_obj_ne_pt
/--
info: 'TopComb.AcyclicCat.linkInclusion_obj_ne_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusion_obj_ne_pt

#check TopComb.AcyclicCat.exists_linkInclusion_obj_eq
/--
info: 'TopComb.AcyclicCat.exists_linkInclusion_obj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_linkInclusion_obj_eq

#check TopComb.AcyclicCat.linkInclusionFullyFaithful
/--
info: 'TopComb.AcyclicCat.linkInclusionFullyFaithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusionFullyFaithful

#check TopComb.AcyclicCat.linkFunctor
/--
info: 'TopComb.AcyclicCat.linkFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkFunctor

#check TopComb.AcyclicCat.linkInclusion_reflects
/--
info: 'TopComb.AcyclicCat.linkInclusion_reflects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusion_reflects

#check TopComb.AcyclicCat.linkFunctor_reflects
/--
info: 'TopComb.AcyclicCat.linkFunctor_reflects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkFunctor_reflects

#check TopComb.AcyclicCat.linkMap
/--
info: 'TopComb.AcyclicCat.linkMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkMap

#check TopComb.AcyclicCat.linkIncl
/--
info: 'TopComb.AcyclicCat.linkIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkIncl

#check TopComb.AcyclicCat.starMap_linkIncl
/--
info: 'TopComb.AcyclicCat.starMap_linkIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starMap_linkIncl

#check TopComb.AcyclicCat.linkIncl_le_iff
/--
info: 'TopComb.AcyclicCat.linkIncl_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkIncl_le_iff

#check TopComb.AcyclicCat.IsPuncture
/--
info: 'TopComb.AcyclicCat.IsPuncture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsPuncture

#check TopComb.AcyclicCat.IsPuncture.vertices_eq
/--
info: 'TopComb.AcyclicCat.IsPuncture.vertices_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsPuncture.vertices_eq

#check TopComb.AcyclicCat.exists_isPuncture
/--
info: 'TopComb.AcyclicCat.exists_isPuncture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_isPuncture

#check TopComb.AcyclicCat.LinkCat.side
/--
info: 'TopComb.AcyclicCat.LinkCat.side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.side

#check TopComb.AcyclicCat.LinkCat.toPt
/--
info: 'TopComb.AcyclicCat.LinkCat.toPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.toPt

#check TopComb.AcyclicCat.LinkCat.fromPt
/--
info: 'TopComb.AcyclicCat.LinkCat.fromPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.fromPt

#check TopComb.AcyclicCat.LinkCat.side_le
/--
info: 'TopComb.AcyclicCat.LinkCat.side_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.side_le

#check TopComb.AcyclicCat.LinkCat.side_ne_one
/--
info: 'TopComb.AcyclicCat.LinkCat.side_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.side_ne_one

#check TopComb.AcyclicCat.LinkCat.subsingleton_hom
/--
info: 'TopComb.AcyclicCat.LinkCat.subsingleton_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinkCat.subsingleton_hom

#check TopComb.AcyclicCat.Places
/--
info: 'TopComb.AcyclicCat.Places' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places

#check TopComb.AcyclicCat.Places.key
/--
info: 'TopComb.AcyclicCat.Places.key' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places.key

#check TopComb.AcyclicCat.Places.key_injective
/--
info: 'TopComb.AcyclicCat.Places.key_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places.key_injective

#check TopComb.AcyclicCat.Places.some_le_some
/--
info: 'TopComb.AcyclicCat.Places.some_le_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places.some_le_some

#check TopComb.AcyclicCat.Places.some_le_none
/--
info: 'TopComb.AcyclicCat.Places.some_le_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places.some_le_none

#check TopComb.AcyclicCat.Places.none_le_some
/--
info: 'TopComb.AcyclicCat.Places.none_le_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Places.none_le_some

#check TopComb.AcyclicCat.placesFunctor
/--
info: 'TopComb.AcyclicCat.placesFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.placesFunctor

#check TopComb.AcyclicCat.placesFunctor_injective
/--
info: 'TopComb.AcyclicCat.placesFunctor_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.placesFunctor_injective

#check TopComb.AcyclicCat.exists_isPuncture'
/--
info: 'TopComb.AcyclicCat.exists_isPuncture'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_isPuncture'

#check TopComb.AcyclicCat.IsPuncture.le_iff
/--
info: 'TopComb.AcyclicCat.IsPuncture.le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsPuncture.le_iff

#check TopComb.AcyclicCat.exists_mem_vertices_ne
/--
info: 'TopComb.AcyclicCat.exists_mem_vertices_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_mem_vertices_ne

#check TopComb.AcyclicCat.IsPuncture.dim_eq
/--
info: 'TopComb.AcyclicCat.IsPuncture.dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsPuncture.dim_eq

#check TopComb.AcyclicCat.existsUnique_isPuncture
/--
info: 'TopComb.AcyclicCat.existsUnique_isPuncture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_isPuncture

#check TopComb.AcyclicCat.addPt
/--
info: 'TopComb.AcyclicCat.addPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.addPt

#check TopComb.AcyclicCat.pt_mem_addPt
/--
info: 'TopComb.AcyclicCat.pt_mem_addPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.pt_mem_addPt

#check TopComb.AcyclicCat.isPuncture_addPt
/--
info: 'TopComb.AcyclicCat.isPuncture_addPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isPuncture_addPt

#check TopComb.AcyclicCat.dim_addPt
/--
info: 'TopComb.AcyclicCat.dim_addPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.dim_addPt

#check TopComb.AcyclicCat.linkOrderIso
/--
info: 'TopComb.AcyclicCat.linkOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkOrderIso

#check TopComb.AcyclicCat.coe_linkOrderIso
/--
info: 'TopComb.AcyclicCat.coe_linkOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.coe_linkOrderIso

#check TopComb.AcyclicCat.dim_linkOrderIso
/--
info: 'TopComb.AcyclicCat.dim_linkOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.dim_linkOrderIso

#check TopComb.AcyclicCat.arrows_linkOrderIso
/--
info: 'TopComb.AcyclicCat.arrows_linkOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows_linkOrderIso

#check TopComb.AcyclicCat.factorisationEquivPairs
/--
info: 'TopComb.AcyclicCat.factorisationEquivPairs' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationEquivPairs

#check TopComb.AcyclicCat.factorisationHomEquiv
/--
info: 'TopComb.AcyclicCat.factorisationHomEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationHomEquiv

#check TopComb.AcyclicCat.factorisationIsoMk
/--
info: 'TopComb.AcyclicCat.factorisationIsoMk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationIsoMk

#check TopComb.AcyclicCat.factorisationOpEquiv
/--
info: 'TopComb.AcyclicCat.factorisationOpEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationOpEquiv

#check TopComb.AcyclicCat.factorisationEquivUnder
/--
info: 'TopComb.AcyclicCat.factorisationEquivUnder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationEquivUnder

#check TopComb.AcyclicCat.factorisationEquivOver
/--
info: 'TopComb.AcyclicCat.factorisationEquivOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationEquivOver

#check TopComb.AcyclicCat.factorisationEquivIcc
/--
info: 'TopComb.AcyclicCat.factorisationEquivIcc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.factorisationEquivIcc

#check TopComb.AcyclicCat.IntervalCat.homEquiv
/--
info: 'TopComb.AcyclicCat.IntervalCat.homEquiv' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IntervalCat.homEquiv

#check TopComb.AcyclicCat.intervalCatEquiv
/--
info: 'TopComb.AcyclicCat.intervalCatEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intervalCatEquiv

#check TopComb.AcyclicCat.intMap
/--
info: 'TopComb.AcyclicCat.intMap' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intMap

#check TopComb.AcyclicCat.intMapId
/--
info: 'TopComb.AcyclicCat.intMapId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intMapId

#check TopComb.AcyclicCat.intMapComp
/--
info: 'TopComb.AcyclicCat.intMapComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intMapComp

#check TopComb.AcyclicCat.intFunctor
/--
info: 'TopComb.AcyclicCat.intFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intFunctor

#check TopComb.AcyclicCat.objectsProdOrderIso
/--
info: 'TopComb.AcyclicCat.objectsProdOrderIso' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.objectsProdOrderIso

#check TopComb.AcyclicCat.exists_edges_of_ne
/--
info: 'TopComb.AcyclicCat.exists_edges_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_edges_of_ne

#check TopComb.AcyclicCat.Labelling.homMk
/--
info: 'TopComb.AcyclicCat.Labelling.homMk' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Labelling.homMk

#check TopComb.AcyclicCat.Labelling.homMk_comp
/--
info: 'TopComb.AcyclicCat.Labelling.homMk_comp' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Labelling.homMk_comp

#check TopComb.AcyclicCat.Labelling.homMk_inj
/--
info: 'TopComb.AcyclicCat.Labelling.homMk_inj' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Labelling.homMk_inj

#check TopComb.AcyclicCat.triangleLabelling
/--
info: 'TopComb.AcyclicCat.triangleLabelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.triangleLabelling

#check TopComb.AcyclicCat.squareLabelling
/--
info: 'TopComb.AcyclicCat.squareLabelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.squareLabelling

#check TopComb.AcyclicCat.triangleLabelling_ne
/--
info: 'TopComb.AcyclicCat.triangleLabelling_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.triangleLabelling_ne

#check TopComb.AcyclicCat.squareLabelling_ne
/--
info: 'TopComb.AcyclicCat.squareLabelling_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.squareLabelling_ne
