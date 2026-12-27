import TopComb.ProductTverberg.Main
import TopComb.ProductTverberg.Optimality
import TopComb.ProductTverberg.CommonPoint
import TopComb.ProductTverberg.Transversal

/-! # Axiom audit of the library: The topological product Tverberg theorem

Source: A. F. Holmsen, G. McCourt, D. McGinnis, S. Zerbib, *A topological product Tverberg
Theorem*, arXiv:2412.16055. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ProductTverberg.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Coincidences of join test maps for prime powers.
#check TopComb.exists_imagesMeet_of_isPrimePow

/-- info: 'TopComb.exists_imagesMeet_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_imagesMeet_of_isPrimePow

-- The same with disjoint supports.
#check TopComb.exists_pairwise_disjoint_imagesMeet_of_isPrimePow

/-- info: 'TopComb.exists_pairwise_disjoint_imagesMeet_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairwise_disjoint_imagesMeet_of_isPrimePow

-- The same for maps on a closed subset of the simplex.
#check TopComb.exists_pairwise_disjoint_imagesMeet_of_isClosed

/-- info: 'TopComb.exists_pairwise_disjoint_imagesMeet_of_isClosed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairwise_disjoint_imagesMeet_of_isClosed

-- Theorem 1.
#check TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow

/-- info: 'TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow

-- Theorem 1 with the printed bound.
#check TopComb.ProductTverberg.hasLayerPartition_of_ceil_le

/-- info: 'TopComb.ProductTverberg.hasLayerPartition_of_ceil_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.hasLayerPartition_of_ceil_le

-- The case of a `3 × 3` array and maps to `ℝ³`.
#check TopComb.ProductTverberg.hasLayerPartition_three_three

/-- info: 'TopComb.ProductTverberg.hasLayerPartition_three_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.hasLayerPartition_three_three

-- The bound is optimal if `m` divides `d`.
#check TopComb.ProductTverberg.exists_linearMap_not_hasLayerPartition

/-- info: 'TopComb.ProductTverberg.exists_linearMap_not_hasLayerPartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.exists_linearMap_not_hasLayerPartition

-- Both directions if `m` divides `d`.
#check TopComb.ProductTverberg.forall_hasLayerPartition_iff_of_dvd

/-- info: 'TopComb.ProductTverberg.forall_hasLayerPartition_iff_of_dvd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.forall_hasLayerPartition_iff_of_dvd

-- Corollary 2, finite form.
#check TopComb.ProductTverberg.exists_finset_card_ge_of_isPrimePow

/-- info: 'TopComb.ProductTverberg.exists_finset_card_ge_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.exists_finset_card_ge_of_isPrimePow

-- Corollary 2.
#check TopComb.ProductTverberg.exists_finset_card_ge

/-- info: 'TopComb.ProductTverberg.exists_finset_card_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.exists_finset_card_ge

-- Montejano's theorem on three red and three blue convex sets.
#check TopComb.ProductTverberg.exists_line_transversal

/-- info: 'TopComb.ProductTverberg.exists_line_transversal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.exists_line_transversal

-- Maps to the real line.
#check TopComb.ProductTverberg.exists_forall_layer_of_dim_one

/-- info: 'TopComb.ProductTverberg.exists_forall_layer_of_dim_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductTverberg.exists_forall_layer_of_dim_one
