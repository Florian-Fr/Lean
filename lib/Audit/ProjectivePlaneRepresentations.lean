import TopComb.Convex.ProjectivePlaneRepresentations

/-! # Axiom audit of the library: projective planes are not representable by convex sets

The theorems of M. Tancer, *Non-representability of finite projective planes by convex sets*
(arXiv:0908.4038). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ProjectivePlaneRepresentations.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Theorem 1.1
#check TopComb.exists_forall_not_isRepresentableByConvexSets

/-- info: 'TopComb.exists_forall_not_isRepresentableByConvexSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_not_isRepresentableByConvexSets

-- Corollary 1.2, 2-collapsible
#check TopComb.isCollapsible_two_collinearComplex

/-- info: 'TopComb.isCollapsible_two_collinearComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapsible_two_collinearComplex

-- Corollary 1.2, not d-representable
#check TopComb.exists_forall_not_isRepresentable_collinearComplex

/-- info: 'TopComb.exists_forall_not_isRepresentable_collinearComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_not_isRepresentable_collinearComplex

-- 2-collapsible complexes that are not d-representable
#check TopComb.exists_isCollapsible_two_not_isRepresentable

/-- info: 'TopComb.exists_isCollapsible_two_not_isRepresentable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCollapsible_two_not_isRepresentable

-- The question of Alon, Kalai, Matoušek and Meshulam
#check TopComb.not_exists_forall_isCollapsible_isRepresentable

/-- info: 'TopComb.not_exists_forall_isCollapsible_isRepresentable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_forall_isCollapsible_isRepresentable

-- Theorem 2.2, expansion
#check TopComb.card_filter_forall_notMem_le_div

/-- info: 'TopComb.card_filter_forall_notMem_le_div' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_filter_forall_notMem_le_div

-- Theorem 2.2, the bound of its proof
#check TopComb.card_filter_forall_notMem_mul_le

/-- info: 'TopComb.card_filter_forall_notMem_mul_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_filter_forall_notMem_mul_le

-- Representability in ℝ^n of families of subsets of n elements
#check TopComb.isRepresentableByConvexSets_card

/-- info: 'TopComb.isRepresentableByConvexSets_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRepresentableByConvexSets_card

-- Complexes whose faces with k common vertices have a common coface
#check TopComb.Leray.isCollapsible_of_union_mem

/-- info: 'TopComb.Leray.isCollapsible_of_union_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_of_union_mem
