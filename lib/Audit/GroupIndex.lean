import TopComb.Index.GIndexBounds
import TopComb.Prime.DeletedProductIndex
import TopComb.Index.PFoldDeletedJoin

/-! # Axiom audit of the finite-group index: equivariant extension, index bounds, deleted products
and pairwise deleted joins

Prints the main results of `Index/GIndexExtension.lean`, `Index/GIndexBounds.lean`,
`Prime/DeletedProductIndex.lean` and `Index/PFoldDeletedJoin.lean` (Sections 6.2–6.4 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/GroupIndex.lean`. -/

-- Group form of the carrier extension: a G-map from a free finite simplicial G-complex with
-- connected carriers (Index/GIndexExtension.lean).
#check @TopComb.GIndex.exists_equivariant_carrier

/--
info: 'TopComb.GIndex.exists_equivariant_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.exists_equivariant_carrier

-- Lemma 6.2.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*: a free finite simplicial G-complex
-- of dimension ≤ n maps to every (n-1)-connected G-space (Index/GIndexExtension.lean).
#check @TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow

/--
info: 'TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow

-- G^{*(n+1)} is a simplicial E_n G space (Index/GIndexBounds.lean).
#check @TopComb.GIndex.isSimplicialEnG_E

/--
info: 'TopComb.GIndex.isSimplicialEnG_E' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.isSimplicialEnG_E

-- Two simplicial E_n G spaces map to each other (Index/GIndexBounds.lean).
#check @TopComb.GIndex.IsSimplicialEnG.nonempty_equivariantMap

/--
info: 'TopComb.GIndex.IsSimplicialEnG.nonempty_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.IsSimplicialEnG.nonempty_equivariantMap

-- Theorem 6.2.5: no G-map from an E_{n+1} G space to an E_n G space (Index/GIndexBounds.lean).
#check @TopComb.GIndex.IsSimplicialEnG.isEmpty_equivariantMap_succ

/--
info: 'TopComb.GIndex.IsSimplicialEnG.isEmpty_equivariantMap_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.IsSimplicialEnG.isEmpty_equivariantMap_succ

-- Proposition 6.2.4(iv): (n-1)-connected gives ind_G ≥ n (Index/GIndexBounds.lean).
#check @TopComb.GIndex.natCast_le_gIndex_of_isConnBelow

/--
info: 'TopComb.GIndex.natCast_le_gIndex_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.natCast_le_gIndex_of_isConnBelow

-- Proposition 6.2.4(v): free of dimension ≤ n gives ind_G ≤ n (Index/GIndexBounds.lean).
#check @TopComb.GIndex.gIndex_le_of_dimension_le

/--
info: 'TopComb.GIndex.gIndex_le_of_dimension_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_le_of_dimension_le

-- Proposition 6.2.4(ii): ind_G E = n for a simplicial E_n G space (Index/GIndexBounds.lean).
#check @TopComb.GIndex.IsSimplicialEnG.gIndex_eq

/--
info: 'TopComb.GIndex.IsSimplicialEnG.gIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.IsSimplicialEnG.gIndex_eq

-- The join of d simplex boundaries on ℤ/p is a free ℤ/p-complex of index ≤ d(p-1)-1
-- (Prime/DeletedProductIndex.lean).
#check @TopComb.CyclicIndex.gIndex_targetComplex_le

/--
info: 'TopComb.CyclicIndex.gIndex_targetComplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicIndex.gIndex_targetComplex_le

-- Proposition 6.3.2, first inequality: ind_{ℤ/p} (ℝ^d)^p_Δ ≤ d(p-1)-1
-- (Prime/DeletedProductIndex.lean).
#check @TopComb.CyclicIndex.gIndex_deletedProduct_le

/--
info: 'TopComb.CyclicIndex.gIndex_deletedProduct_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicIndex.gIndex_deletedProduct_le

-- ind_{ℤ/p} (ℝ^d)^p_Δ < d(p-1), also for d = 0 (Prime/DeletedProductIndex.lean).
#check @TopComb.CyclicIndex.gIndex_deletedProduct_lt

/--
info: 'TopComb.CyclicIndex.gIndex_deletedProduct_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicIndex.gIndex_deletedProduct_lt

-- Theorem 6.3.3: ind_{ℤ/p} X ≥ d(p-1) gives an orbit with one image under any map X → ℝ^d
-- (Prime/DeletedProductIndex.lean).
#check @TopComb.CyclicIndex.exists_forall_smul_eq

/--
info: 'TopComb.CyclicIndex.exists_forall_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicIndex.exists_forall_smul_eq

-- Lemma 6.4.3 (and 5.5.2): (K * L)^{*ι}_{Δ(2)} ≅ K^{*ι}_{Δ(2)} * L^{*ι}_{Δ(2)}, equivariantly
-- (Index/PFoldDeletedJoin.lean).
#check @TopComb.PFoldDeletedJoin.deletedJoinTwo_join

/--
info: 'TopComb.PFoldDeletedJoin.deletedJoinTwo_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldDeletedJoin.deletedJoinTwo_join

-- (σ^n)^{*G}_{Δ(2)} = G^{*(n+1)} (Index/PFoldDeletedJoin.lean).
#check @TopComb.PFoldDeletedJoin.deletedJoinTwo_top_eq_E

/--
info: 'TopComb.PFoldDeletedJoin.deletedJoinTwo_top_eq_E' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldDeletedJoin.deletedJoinTwo_top_eq_E

-- Corollary 6.4.4: ind_G (σ^n)^{*G}_{Δ(2)} = n (Index/PFoldDeletedJoin.lean).
#check @TopComb.PFoldDeletedJoin.gIndex_deletedJoinTwo_top

/--
info: 'TopComb.PFoldDeletedJoin.gIndex_deletedJoinTwo_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PFoldDeletedJoin.gIndex_deletedJoinTwo_top
