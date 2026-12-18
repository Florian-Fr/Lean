module

import TopComb.Cech.FreeActions

/-! # Axiom audit of the library: free actions on Čech cohomology spheres

Prints the statements on the action of a group on the Čech cohomology of the nerves, the
naturality of the Smith sequences (7.5) and of the comparison with open coverings, free actions of
prime order, and Section III.8 of Bredon's *Introduction to Compact Transformation Groups* in
Čech cohomology (Theorems III.8.1 and III.8.2 and the remark on spheres of even dimension,
p. 148), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechFreeActions.lean`. -/

#check TopComb.Cech.exists_toCohomology_eq
/-- info: 'TopComb.Cech.exists_toCohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_toCohomology_eq

#check TopComb.Cech.exists_toSmithCohomology_eq
/-- info: 'TopComb.Cech.exists_toSmithCohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_toSmithCohomology_eq

#check TopComb.Cech.smulNatTrans
/-- info: 'TopComb.Cech.smulNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulNatTrans

#check TopComb.Cech.cohomologySmul
/-- info: 'TopComb.Cech.cohomologySmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySmul

#check TopComb.Cech.toCohomology_cohomologySmul
/-- info: 'TopComb.Cech.toCohomology_cohomologySmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologySmul

#check TopComb.Cech.cohomologySmul_one
/-- info: 'TopComb.Cech.cohomologySmul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySmul_one

#check TopComb.Cech.cohomologySmul_mul
/-- info: 'TopComb.Cech.cohomologySmul_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySmul_mul

#check TopComb.Cech.cohomologySmul_pow
/-- info: 'TopComb.Cech.cohomologySmul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySmul_pow

#check TopComb.Cech.cohomologySmul_eq_id_of_rank_eq_one
/-- info: 'TopComb.Cech.cohomologySmul_eq_id_of_rank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySmul_eq_id_of_rank_eq_one

#check TopComb.Smith.cohomologyMap_id_sub_apply
/-- info: 'TopComb.Smith.cohomologyMap_id_sub_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_id_sub_apply

#check TopComb.Cech.smithCohomologyProjection_inclusion_eq_zero
/-- info: 'TopComb.Cech.smithCohomologyProjection_inclusion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyProjection_inclusion_eq_zero

#check TopComb.Cech.smithCohomologyProjection_naturality
/-- info: 'TopComb.Cech.smithCohomologyProjection_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyProjection_naturality

#check TopComb.Cech.smithCohomologyInclusion_fst_naturality
/-- info: 'TopComb.Cech.smithCohomologyInclusion_fst_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyInclusion_fst_naturality

#check TopComb.Cech.smithCohomologyConnecting_naturality
/-- info: 'TopComb.Cech.smithCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyConnecting_naturality

#check TopComb.Cech.cohomologyIsoCovering_naturality
/-- info: 'TopComb.Cech.cohomologyIsoCovering_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoCovering_naturality

#check TopComb.Cech.orbitProjectionCohomology_comp_cohomologyIsoCovering_hom
/-- info: 'TopComb.Cech.orbitProjectionCohomology_comp_cohomologyIsoCovering_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitProjectionCohomology_comp_cohomologyIsoCovering_hom

#check TopComb.Cech.image_union_fixedPoints_of_isEmpty
/-- info: 'TopComb.Cech.image_union_fixedPoints_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_union_fixedPoints_of_isEmpty

#check TopComb.Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty
/-- info: 'TopComb.Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty

#check TopComb.Cech.surjective_orbitTripleProjection_of_isEmpty
/-- info: 'TopComb.Cech.surjective_orbitTripleProjection_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_orbitTripleProjection_of_isEmpty

#check TopComb.Cech.injective_orbitProjectionCohomology_zero_of_isEmpty
/-- info: 'TopComb.Cech.injective_orbitProjectionCohomology_zero_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_orbitProjectionCohomology_zero_of_isEmpty

#check TopComb.Cech.orbitProjectionCohomology_eq_zero_of_isEmpty
/-- info: 'TopComb.Cech.orbitProjectionCohomology_eq_zero_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitProjectionCohomology_eq_zero_of_isEmpty

#check TopComb.Cech.false_of_smith_chain
/-- info: 'TopComb.Cech.false_of_smith_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_smith_chain

#check TopComb.Cech.subsingleton_of_isModCohomologySphere
/-- info: 'TopComb.Cech.subsingleton_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_isModCohomologySphere

#check TopComb.Cech.nonempty_of_isModCohomologySphere
/-- info: 'TopComb.Cech.nonempty_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_isModCohomologySphere

#check TopComb.Cech.rank_cohomology_of_isModCohomologySphere
/-- info: 'TopComb.Cech.rank_cohomology_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_cohomology_of_isModCohomologySphere

#check TopComb.Cech.tsum_rank_lt_top_of_isModCohomologySphere
/-- info: 'TopComb.Cech.tsum_rank_lt_top_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rank_lt_top_of_isModCohomologySphere

#check TopComb.Cech.gradedEulerChar_of_isModCohomologySphere
/-- info: 'TopComb.Cech.gradedEulerChar_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_of_isModCohomologySphere

#check TopComb.Cech.gradedEulerChar_eq_mul_of_isEmpty
/-- info: 'TopComb.Cech.gradedEulerChar_eq_mul_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_mul_of_isEmpty

#check TopComb.Cech.eq_two_of_free_of_even
/-- info: 'TopComb.Cech.eq_two_of_free_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_two_of_free_of_even

#check TopComb.Cech.false_of_free_of_even
/-- info: 'TopComb.Cech.false_of_free_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_free_of_even

#check TopComb.Cech.false_of_free_of_one_le
/-- info: 'TopComb.Cech.false_of_free_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_free_of_one_le

#check TopComb.Cech.not_free_of_card_eq_prime_sq
/-- info: 'TopComb.Cech.not_free_of_card_eq_prime_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_free_of_card_eq_prime_sq

#check TopComb.Cech.isCyclic_of_free
/-- info: 'TopComb.Cech.isCyclic_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCyclic_of_free

#check TopComb.Cech.card_le_two_of_free_of_even
/-- info: 'TopComb.Cech.card_le_two_of_free_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_le_two_of_free_of_even

#check TopComb.Cech.not_free_zmod_prod
/-- info: 'TopComb.Cech.not_free_zmod_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_free_zmod_prod

#check TopComb.Cech.IsIntCohomologySphere
/-- info: 'TopComb.Cech.IsIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere

#check TopComb.Cech.IsIntCohomologySphere.isModCohomologySphere
/-- info: 'TopComb.Cech.IsIntCohomologySphere.isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.isModCohomologySphere

#check TopComb.Cech.isCyclic_of_free_of_isIntCohomologySphere
/-- info: 'TopComb.Cech.isCyclic_of_free_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCyclic_of_free_of_isIntCohomologySphere

#check TopComb.Cech.card_le_two_of_free_of_isIntCohomologySphere
/-- info: 'TopComb.Cech.card_le_two_of_free_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_le_two_of_free_of_isIntCohomologySphere
