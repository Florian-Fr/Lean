module

import TopComb.Smith.Naturality
import TopComb.Smith.FreeActions
import TopComb.Smith.SingularFree

/-!
# Axiom audit for the naturality of the Smith sequences and free actions on homology spheres

Naturality of the Smith sequences (`Smith/Naturality.lean`), Theorems III.8.1 and III.8.2 of
Bredon's *Introduction to Compact Transformation Groups* for regular complexes
(`Smith/FreeActions.lean`) and their singular forms (`Smith/SingularFree.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'TopComb.Smith.prodChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplexMap

/--
info: 'TopComb.Smith.prodChainComplexMap_f' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplexMap_f

/--
info: 'TopComb.Smith.prodChainComplexMap_fst' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplexMap_fst

/--
info: 'TopComb.Smith.prodChainComplexMap_snd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplexMap_snd

/--
info: 'TopComb.Smith.homologyProdEquiv_apply_fst' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyProdEquiv_apply_fst

/--
info: 'TopComb.Smith.homologyProdEquiv_apply_snd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyProdEquiv_apply_snd

/--
info: 'TopComb.Smith.RelChain.map_congr' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.map_congr

/--
info: 'TopComb.Smith.relChainComplexMap_congr' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_congr

/--
info: 'TopComb.Smith.map_comp_chainRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_comp_chainRep

/--
info: 'TopComb.Smith.map_comp_tauChain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_comp_tauChain

/--
info: 'TopComb.Smith.map_comp_tauChain_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_comp_tauChain_pow

/--
info: 'TopComb.Smith.map_tauChain_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_tauChain_pow

/--
info: 'TopComb.Smith.map_mem_smithChains' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_mem_smithChains

/--
info: 'TopComb.Smith.smithChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainMap

/--
info: 'TopComb.Smith.smithChainMap_f_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainMap_f_apply

/--
info: 'TopComb.Smith.smithProjection_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithProjection_naturality

/--
info: 'TopComb.Smith.smithInclusion_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithInclusion_naturality

/--
info: 'TopComb.Smith.homologyMap_smithInclusion_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_smithInclusion_naturality

/--
info: 'TopComb.Smith.homologyMap_smithProjection_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_smithProjection_naturality

/--
info: 'TopComb.Smith.fixedSimplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSimplicialMap

/--
info: 'TopComb.Smith.fixedSimplicialMap_apply_coe' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSimplicialMap_apply_coe

/--
info: 'TopComb.Smith.fixedSimplicialMap_mapsTo' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSimplicialMap_mapsTo

/--
info: 'TopComb.Smith.fixedRelChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedRelChainComplexMap

/--
info: 'TopComb.Smith.fixedChainComplexMap_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedChainComplexMap_naturality

/--
info: 'TopComb.Smith.fixedChainMap_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedChainMap_naturality

/--
info: 'TopComb.Smith.smithShortComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithShortComplexMap

/--
info: 'TopComb.Smith.smithConnecting_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithConnecting_naturality

/--
info: 'TopComb.Smith.surjective_homologyMap_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_homologyMap_zero

/--
info: 'TopComb.Smith.surjective_fst_smithConnecting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_fst_smithConnecting

/--
info: 'TopComb.Smith.injective_homologyMap_smithInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_homologyMap_smithInclusion

/--
info: 'TopComb.Smith.tauChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tauChainComplexMap

/--
info: 'TopComb.Smith.smithProjection_comp_smithInclusion_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithProjection_comp_smithInclusion_succ

/--
info: 'TopComb.Smith.homologyMap_smithProjection_smithInclusion_eq_zero' depends on axioms:
  [propext,  Classical.choice,  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_smithProjection_smithInclusion_eq_zero

/--
info: 'TopComb.Smith.homologyMap_smithInclusion_eq_zero_of_surjective' depends on axioms:
  [propext,  Classical.choice,  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_smithInclusion_eq_zero_of_surjective

/--
info: 'TopComb.Smith.surjective_homologyMap_smithProjection_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_homologyMap_smithProjection_zero

/--
info: 'TopComb.Smith.homologyMap_smithProjection_eq_zero_of_injective' depends on axioms:
  [propext,  Classical.choice,  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_smithProjection_eq_zero_of_injective

/--
info: 'TopComb.Smith.eq_one_of_pow_eq_one_of_rank_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.eq_one_of_pow_eq_one_of_rank_eq_one

/--
info: 'TopComb.Smith.homologyMap_relChainComplexSmul_eq_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_relChainComplexSmul_eq_id

/--
info: 'TopComb.Smith.liftLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.liftLinearOrder

/--
info: 'TopComb.Smith.monotone_liftLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.monotone_liftLinearOrder

/--
info: 'TopComb.Smith.towerQuotientMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.towerQuotientMap

/--
info: 'TopComb.Smith.towerQuotientMap_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.towerQuotientMap_mk

/--
info: 'TopComb.Smith.towerQuotientLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.towerQuotientLinearOrder

/--
info: 'TopComb.Smith.towerLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.towerLinearOrder

/--
info: 'TopComb.Smith.monotone_towerQuotientMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.monotone_towerQuotientMap

/--
info: 'TopComb.Smith.isOrbitOrder_towerLinearOrder_subgroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isOrbitOrder_towerLinearOrder_subgroup

/--
info: 'TopComb.Smith.isOrbitOrder_towerLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isOrbitOrder_towerLinearOrder

/--
info: 'TopComb.Smith.fixedSupSubcomplex_bot_eq_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSupSubcomplex_bot_eq_bot

/--
info: 'TopComb.Smith.exists_smul_ne_of_free' depends on axioms:
  [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_smul_ne_of_free

/--
info: 'TopComb.Smith.isEmpty_fixedPoints_of_free' depends on axioms:
  [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isEmpty_fixedPoints_of_free

/--
info: 'TopComb.Smith.free_subgroup' depends on axioms:
  [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.free_subgroup

/--
info: 'TopComb.Smith.free_quotient' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.free_quotient

/--
info: 'TopComb.Smith.isModHomologySphere_of_order' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModHomologySphere_of_order

/--
info: 'TopComb.Smith.finrank_of_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.finrank_of_isModHomologySphere

/--
info: 'TopComb.Smith.subsingleton_of_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_of_isModHomologySphere

/--
info: 'TopComb.Smith.tsum_rank_eq_zero_of_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rank_eq_zero_of_isModHomologySphere

/--
info: 'TopComb.Smith.tsum_rank_lt_top_of_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_rank_lt_top_of_isModHomologySphere

/--
info: 'TopComb.Smith.homologyEulerChar_of_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_of_isModHomologySphere

/--
info: 'TopComb.Smith.homologyEulerChar_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_of_isEmpty

/--
info: 'TopComb.Smith.exists_generator_of_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_generator_of_card_eq_prime

/--
info: 'TopComb.Smith.ne_one_of_generator' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ne_one_of_generator

/--
info: 'TopComb.Smith.mem_zpowers_of_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_zpowers_of_card_eq_prime

/--
info: 'TopComb.Smith.mem_zpowers_self_zpowers' depends on axioms:
  [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_zpowers_self_zpowers

/--
info: 'TopComb.Smith.homologyEulerChar_eq_mul_of_free' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_eq_mul_of_free

/--
info: 'TopComb.Smith.smithProjection_comp_sigmaChainIso_inv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithProjection_comp_sigmaChainIso_inv

/--
info: 'TopComb.Smith.false_of_free_of_even_of_isOrbitOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.false_of_free_of_even_of_isOrbitOrder

/--
info: 'TopComb.Smith.quotientProj_mapsTo_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientProj_mapsTo_bot

/--
info: 'TopComb.Smith.smulStrictMonoOnFaces_of_tower' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smulStrictMonoOnFaces_of_tower

/--
info: 'TopComb.Smith.subsingleton_homology_quotient' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_homology_quotient

/--
info: 'TopComb.Smith.homologyMap_quotient_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_quotient_eq_zero

/--
info: 'TopComb.Smith.false_of_free_of_one_le_of_isOrbitOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.false_of_free_of_one_le_of_isOrbitOrder

/--
info: 'TopComb.Smith.false_of_free_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.false_of_free_of_even

/--
info: 'TopComb.Smith.false_of_free_of_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.false_of_free_of_one_le

/--
info: 'TopComb.Smith.exists_smul_eq_of_smul_realization_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_smul_eq_of_smul_realization_eq

/--
info: 'TopComb.Smith.free_realization_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.free_realization_iff

/--
info: 'TopComb.Smith.exists_tower_of_card_eq_prime_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_tower_of_card_eq_prime_sq

/--
info: 'TopComb.Smith.not_free_of_card_eq_prime_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.not_free_of_card_eq_prime_sq

/--
info: 'TopComb.Smith.not_free_realization_of_card_eq_prime_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.not_free_realization_of_card_eq_prime_sq

/--
info: 'TopComb.Smith.card_zmod_prod' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.card_zmod_prod

/--
info: 'TopComb.Smith.not_isCyclic_zmod_prod' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.not_isCyclic_zmod_prod

/--
info: 'TopComb.Smith.exists_independent_of_not_isCyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_independent_of_not_isCyclic

/--
info: 'TopComb.Smith.exists_tower_of_not_isCyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_tower_of_not_isCyclic

/--
info: 'TopComb.Smith.isCyclic_of_free' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isCyclic_of_free

/--
info: 'TopComb.Smith.IsIntHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsIntHomologySphere

/--
info: 'TopComb.Smith.nonempty_addEquiv_of_free' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.nonempty_addEquiv_of_free

/--
info: 'TopComb.Smith.IsIntHomologySphere.isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsIntHomologySphere.isModHomologySphere

/--
info: 'TopComb.Smith.isCyclic_of_free_of_isIntHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isCyclic_of_free_of_isIntHomologySphere

/--
info: 'TopComb.Smith.isCyclic_of_free_realization_of_isIntHomologySphere' depends on axioms:
  [propext,  Classical.choice,  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isCyclic_of_free_realization_of_isIntHomologySphere

/--
info: 'TopComb.Smith.eq_two_of_free_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.eq_two_of_free_of_even

/--
info: 'TopComb.Smith.card_le_two_of_free_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.card_le_two_of_free_of_even

/--
info: 'TopComb.Smith.card_le_two_of_free_of_isIntHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.card_le_two_of_free_of_isIntHomologySphere

/--
info: 'TopComb.Smith.IsSingularIntHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsSingularIntHomologySphere

/--
info: 'TopComb.Smith.isIntHomologySphere_iff_of_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isIntHomologySphere_iff_of_equiv

/--
info: 'TopComb.Smith.free_of_model' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.free_of_model

/--
info: 'TopComb.Smith.singular_not_free_of_card_eq_prime_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_not_free_of_card_eq_prime_sq

/--
info: 'TopComb.Smith.singular_isCyclic_of_free' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_isCyclic_of_free

/--
info: 'TopComb.Smith.singular_card_le_two_of_free_of_even' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_card_le_two_of_free_of_even
