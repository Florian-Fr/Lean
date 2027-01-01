import TopComb.TverbergGraphs.ClosedStrata

/-! Separation of finitely many convex sets by affine functions, signs of tuples of affine functions
with sum zero, and closed strata of the fixed sphere, for arXiv:2611.41670: Lemmas 2.4 and 2.5 and
Theorem 2.6. Public statements and their transitive axioms. -/

#check TopComb.TverbergGraphs.exists_ne_zero_forall_nonpos_of_zero_notMem
/--
info: 'TopComb.TverbergGraphs.exists_ne_zero_forall_nonpos_of_zero_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_ne_zero_forall_nonpos_of_zero_notMem

#check TopComb.TverbergGraphs.convex_intrinsicInterior
/--
info: 'TopComb.TverbergGraphs.convex_intrinsicInterior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.convex_intrinsicInterior

#check TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty
/--
info: 'TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty

#check TopComb.TverbergGraphs.iInter_intrinsicInterior_presentHull_eq_empty
/--
info: 'TopComb.TverbergGraphs.iInter_intrinsicInterior_presentHull_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.iInter_intrinsicInterior_presentHull_eq_empty

#check TopComb.TverbergGraphs.IsStrict.card_missingIndices_le
/--
info: 'TopComb.TverbergGraphs.IsStrict.card_missingIndices_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsStrict.card_missingIndices_le

#check TopComb.TverbergGraphs.IsStrict.exists_mem_missingIndices
/--
info: 'TopComb.TverbergGraphs.IsStrict.exists_mem_missingIndices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsStrict.exists_mem_missingIndices

#check TopComb.TverbergGraphs.IsStrict.card_sub_finrank_le_card
/--
info: 'TopComb.TverbergGraphs.IsStrict.card_sub_finrank_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsStrict.card_sub_finrank_le_card

#check TopComb.TverbergGraphs.isBox_of_stratum_nonempty
/--
info: 'TopComb.TverbergGraphs.isBox_of_stratum_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBox_of_stratum_nonempty

#check TopComb.TverbergGraphs.isClosed_stratum_iff
/--
info: 'TopComb.TverbergGraphs.isClosed_stratum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isClosed_stratum_iff

#check TopComb.TverbergGraphs.affineFunctionEquiv_apply
/--
info: 'TopComb.TverbergGraphs.affineFunctionEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.affineFunctionEquiv_apply

#check TopComb.TverbergGraphs.inner_testVertex_eq_affineFunctionEquiv
/--
info: 'TopComb.TverbergGraphs.inner_testVertex_eq_affineFunctionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.inner_testVertex_eq_affineFunctionEquiv

#check TopComb.TverbergGraphs.forall_testRep_eq_iff
/--
info: 'TopComb.TverbergGraphs.forall_testRep_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.forall_testRep_eq_iff

#check TopComb.TverbergGraphs.exists_affineMap_of_isClosed_stratum
/--
info: 'TopComb.TverbergGraphs.exists_affineMap_of_isClosed_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_affineMap_of_isClosed_stratum

#check TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard
/--
info: 'TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard

#check TopComb.TverbergGraphs.card_sub_mul_le_ncard_of_isClosed_stratum
/--
info: 'TopComb.TverbergGraphs.card_sub_mul_le_ncard_of_isClosed_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.card_sub_mul_le_ncard_of_isClosed_stratum

#check TopComb.TverbergGraphs.mul_sub_le_ncard_of_isClosed_stratum
/--
info: 'TopComb.TverbergGraphs.mul_sub_le_ncard_of_isClosed_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.mul_sub_le_ncard_of_isClosed_stratum

#check TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum
/--
info: 'TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum
