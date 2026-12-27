import TopComb.InjectiveWords.DecompositionHomology
import TopComb.InjectiveWords.ProjectivePlaneExample
import TopComb.InjectiveWords.TwoPermutations

/-! # Axiom audit of the library: On the topology of complexes of injective words

Source: W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
arXiv:1908.03394. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/InjectiveWords.lean`. The file imports only the modules of the results
it checks, not the root `TopComb`. -/

-- Theorem 1.2 (Björner, Wachs).
#check TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord

/-- info: 'TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord

-- Theorem 1.5.
#check TopComb.InjectiveWords.exists_permutationComplex

/-- info: 'TopComb.InjectiveWords.exists_permutationComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_permutationComplex

-- Theorem 1.6 (a).
#check TopComb.InjectiveWords.contractibleSpace_or_exists_sphereWedge

/-- info: 'TopComb.InjectiveWords.contractibleSpace_or_exists_sphereWedge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.contractibleSpace_or_exists_sphereWedge

-- Theorem 1.6 (b).
#check TopComb.InjectiveWords.exists_permutationComplex_two_sphereWedge

/-- info: 'TopComb.InjectiveWords.exists_permutationComplex_two_sphereWedge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_permutationComplex_two_sphereWedge

-- Theorem 1.8.
#check TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link

/-- info: 'TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link

-- Lemma 2.2.
#check TopComb.InjectiveWords.nonempty_homeomorph_iInf_permutationComplex

/-- info: 'TopComb.InjectiveWords.nonempty_homeomorph_iInf_permutationComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.nonempty_homeomorph_iInf_permutationComplex

-- Lemma 2.3.
#check TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension

-- Theorem 2.5.
#check TopComb.InjectiveWords.exists_permutationComplex_orderDimension

/-- info: 'TopComb.InjectiveWords.exists_permutationComplex_orderDimension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_permutationComplex_orderDimension

-- Example 2.6.
#check TopComb.InjectiveWords.exists_permutationComplex_projectivePlane

/-- info: 'TopComb.InjectiveWords.exists_permutationComplex_projectivePlane' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_permutationComplex_projectivePlane

-- Theorem 3.4 (b).
#check TopComb.InjectiveWords.exists_perm_increasingComplex_sphereWedge

/-- info: 'TopComb.InjectiveWords.exists_perm_increasingComplex_sphereWedge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_perm_increasingComplex_sphereWedge

-- Theorem 3.4 (c).
#check TopComb.InjectiveWords.succ_le_alternationNumber

/-- info: 'TopComb.InjectiveWords.succ_le_alternationNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.succ_le_alternationNumber

-- Corollary 4.2.
#check TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv

/-- info: 'TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv

-- Corollary 4.3.
#check TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex

/-- info: 'TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex

-- Proposition 4.5.
#check TopComb.InjectiveWords.connGE_injectiveWordComplex

/-- info: 'TopComb.InjectiveWords.connGE_injectiveWordComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.connGE_injectiveWordComplex

-- Theorem 3.4 (a) after one suspension.
#check TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex

/-- info: 'TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex
